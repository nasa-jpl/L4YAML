module

public import Tests.Guards.Proofs.StartBehindScan

/-!
# Item 1051 — the saved key's `:` behind a finished node (toward `StartBehindNode`)

Behind a finished node outside flow the head still reads the saved key, and `rewind` drops it, so the key's
`ColonVal` has to be refuted at every content step.  Item 1041 did it where the step's character is no `:`.  At
`:` it is a refusal of the scanner: a key saved on the line means no key is allowed (`key_line`), the grammar
reading that `:` from the cursor means preprocessing crossed no break (`colon_stay`) and so pushed nothing
(`pre_stay`), and the adjacent-value check of the scanner refuses a `:` glued to a finished node there.

`last_real_key` is `last_real` restated: item 1042 priced it with no premise, which is false
(`P1051.not_lastRealPriced` in `Tests/AdversarialInstantiation/StartBehindColonRows.lean`).

`behind_closer_all` closes S1 outside flow for all seven arms.  `StartBehindNode` stays open: nothing is paid.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.StartBehindColon
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.OwedAliasRest (lastIs)
open L4YAML.Tests.Guards.StartRestSplit L4YAML.Tests.Guards.StartBehindNode L4YAML.Tests.Guards.StartBehindScan
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)
open L4YAML.Tests.Guards.CursorReplayAgreement (cursorOf_of_prefix)
open L4YAML.Proofs.DirectiveRuns (vals toks)

/-- The characters behind the leading blanks. -/
def lead : List Char → List Char
  | c :: r => if c = ' ' ∨ c = '\t' then lead r else c :: r
  | [] => []

lemma lead_white {a m : SurfPos} (h : GStar SSWhite a m) : lead a.chars = lead m.chars := by
  induction h with
  | nil => rfl
  | cons _ _ _ h₁ _ ih => cases h₁ <;> simpa [lead] using ih

/-- Where the grammar reads a key's `:` from, the first character behind the blanks is that `:`. -/
lemma lead_colon {k : Nat} {a b : SurfPos} {e : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (h : ColonVal k a b e) : ∃ r, lead a.chars = ':' :: r := by
  cases h; rename_i hl _
  obtain ⟨⟨m, ho, hcv⟩, -⟩ := hl
  cases hcv; rename_i rest _ _
  refine ⟨rest, ?_⟩
  cases ho with
  | none => simp [lead]
  | some _ hs =>
    cases hs with
    | whites _ _ hp => cases hp with | mk _ _ h1 h2 => rw [lead_white (.cons _ _ _ h1 h2)]; simp [lead]
    | startOfLine => simp [lead]

/-- **no break crossed**: where the grammar reads the key's `:` from the cursor, the skip kept both flags. -/
lemma colon_stay {i : String} {s kk : ScannerState} (path : ScanPrefix i s) (hsk : skipToContent s = .ok kk)
    {k : Nat} {b : SurfPos} {e : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (h : ColonVal k (surf i s) b e) :
    kk.simpleKeyAllowed = s.simpleKeyAllowed ∧ kk.needIndentCheck = s.needIndentCheck := by
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  rw [L4YAML.Tests.Guards.OwedHere.surf_of_corr (L4YAML.Tests.Guards.OwedHere.input_of_prefix path) hcorr] at h
  obtain ⟨r, hr⟩ := lead_colon h
  unfold skipToContent skipToContentLoop at hsk
  dsimp only [] at hsk
  split at hsk
  · simp at hsk
  · rename_i s1 hws
    obtain ⟨sp1, hw, hc1⟩ := L4YAML.Proofs.ScannerCoupling.skipToContentWs_ok_corr s sp s1 hcorr hws
    obtain ⟨sp2, hc, hc2, -⟩ := L4YAML.Proofs.ScannerCoupling.skipToContentComment_corr s1 sp1 hc1
    rw [lead_white hw] at hr
    have keep : (skipToContentComment s1).simpleKeyAllowed = s.simpleKeyAllowed ∧
        (skipToContentComment s1).needIndentCheck = s.needIndentCheck :=
      ⟨(L4YAML.Proofs.EntryBoundaryLayout.skipToContentComment_preserves_simpleKeyAllowed s1).trans
          (L4YAML.Proofs.EntryBoundaryLayout.skipToContentWs_preserves_simpleKeyAllowed s s1 hws),
        (L4YAML.Scanner.skipToContentComment_preserves_needIndentCheck s1).trans
          (L4YAML.Scanner.skipToContentWs_preserves_needIndentCheck s s1 hws)⟩
    split at hsk
    · rename_i c hpk
      split at hsk
      · rename_i hlb
        exfalso
        obtain ⟨r2, hr2⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars _ sp2 c hc2 hpk
        cases hc with
        | none =>
          have hb : c = '\n' ∨ c = '\r' := by
            simpa [L4YAML.CharPredicates.isLineBreakBool, L4YAML.CharPredicates.isLineFeedBool,
              L4YAML.CharPredicates.isCarriageReturnBool] using hlb
          rw [hr2] at hr
          rcases hb with rfl | rfl <;> simp [lead] at hr
        | some _ hcm => cases hcm; simp [lead] at hr
      · cases hsk; exact keep
    · cases hsk; exact keep

/-- With no key allowed and no indent check owed outside flow, preprocessing pushes nothing. -/
lemma pre_stay {s kk p : ScannerState} {c : Char} (hsk : skipToContent s = .ok kk)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : kk.simpleKeyAllowed = false) (hn : kk.needIndentCheck = false) :
    p.tokens = s.tokens ∧ p.simpleKeyAllowed = false := by
  have hs := L4YAML.Proofs.StreamAccum.saveSimpleKey_stale ha
  have hsa := L4YAML.Proofs.StreamAccum.saveSimpleKey_allowed kk
  have ht := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s kk hsk
  unfold scanNextToken_preprocess at hpre
  simp only [bind, Except.bind, pure, Except.pure, hsk, hn, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hpre
  split at hpre
  · cases hpre
  split at hpre
  · cases hpre
  split at hpre
  · cases hpre
  · simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hpre
    obtain ⟨rfl, -⟩ := hpre
    rcases L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_cases (saveSimpleKey kk) with e | ⟨_, -, e⟩
    · rw [e]; exact ⟨hs.2.1.trans ht, hsa.trans ha⟩
    · rw [e]; exact ⟨hs.2.1.trans ht, hsa.trans ha⟩

/-- A scalar or an alias leaves no key allowed and no indent check owed. -/
lemma content_flags {q s' : ScannerState} {c : Char} (hok : scanNextToken_dispatchContent q c = .ok s')
    (hc : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>') (hn : q.needIndentCheck = false) :
    s'.simpleKeyAllowed = false ∧ s'.needIndentCheck = false := by
  refine ⟨?_, L4YAML.Proofs.StreamAccum.dispatchContent_needIndentCheck_false hok hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hn⟩
  by_cases h1 : c = '*'
  · subst h1; exact (L4YAML.Proofs.StreamAccum.dispatchContent_alias_simpleKey hok).2
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure, beq_iff_eq, hc.1, hc.2.1, h1, ↓reduceIte] at hok
  split at hok
  · rename_i hb; simp [hc.2.2.1, hc.2.2.2] at hb
  split at hok
  · cases hd : scanDoubleQuoted q with
    | error _ => rw [hd] at hok; cases hok
    | ok u =>
      rw [hd] at hok; simp only [Except.ok.injEq] at hok; subst hok
      split <;> exact (show u.simpleKeyAllowed = false from L4YAML.Proofs.StreamAccum.scanDoubleQuoted_simpleKeyAllowed_false hd)
  · split at hok
    · cases hd : scanSingleQuoted q with
      | error _ => rw [hd] at hok; cases hok
      | ok u =>
        rw [hd] at hok; simp only [Except.ok.injEq] at hok; subst hok
        split <;> exact (show u.simpleKeyAllowed = false from L4YAML.Proofs.StreamAccum.scanSingleQuoted_simpleKeyAllowed_false hd)
    · split at hok
      · cases hd : scanPlainScalar q with
        | error _ => rw [hd] at hok; cases hok
        | ok u =>
          rw [hd] at hok; simp only [Except.ok.injEq] at hok; subst hok
          exact L4YAML.Proofs.StreamAccum.scanPlainScalar_simpleKeyAllowed_false hd
      · cases hok

/-- What a step that ends on a finished node outside flow leaves: no key saved, or no key allowed and no
indent check owed. -/
lemma key_step {s s' : ScannerState} (h : scanNextToken s = .ok (some s')) {l : List YamlToken} {t : YamlToken}
    (hl : vals s' = l ++ [t]) (ht : finished t = true) (hf : s'.flowLevel = 0) :
    s'.directivesPresent = true ∨ s'.simpleKey.possible = false ∨
      (s'.simpleKeyAllowed = false ∧ s'.needIndentCheck = false) := by
  obtain ⟨p, c, a, hpre, ha⟩ := step_arm h
  have last : ∀ {v : YamlToken}, a.last = some v → finished v = false → False := fun {v} hv hfin => by
    obtain ⟨l', hl'⟩ := arm_last ha hv
    have : t = v := by simpa using (List.append_inj' (hl.symm.trans hl') rfl).2
    rw [this, hfin] at ht; cases ht
  have body : a ∈ OwedStart.content → c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' →
      s'.simpleKeyAllowed = false ∧ s'.needIndentCheck = false := fun hm hc => by
    obtain ⟨_, _, _, _, _, hfl, -⟩ := OwedStart.content_step hm hpre ha
    have hin : s.inFlow = false := by simp [ScannerState.inFlow, ← hfl, hf]
    have hn : (adOf p).needIndentCheck = false := by
      have := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false hin hpre
      unfold adOf; split <;> exact this
    exact content_flags (content_ok hm ha) hc hn
  have prop : scanNextToken_dispatchContent (adOf p) c = .ok s' → c = '&' ∨ c = '!' → False := fun hc hp => by
    obtain ⟨u, hu, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hc hp
    have : t = u := by
      have h2 : vals s' = vals (adOf p) ++ [u] := by simp [vals, toks, hpush]
      simpa using (List.append_inj' (hl.symm.trans h2) rfl).2
    subst this; cases t <;> simp [finished] at ht <;> simp [YamlToken.isNodeProperty] at hu
  cases a
  case directive => exact .inl (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' ha).2.1
  case seqEnd => exact .inr (.inr (by subst ha; exact ⟨rfl, rfl⟩))
  case mapEnd => exact .inr (.inr (by subst ha; exact ⟨rfl, rfl⟩))
  case anchor => exact (prop ha.2 (.inl ha.1)).elim
  case tag => exact (prop ha.2 (.inr ha.1)).elim
  case blockScalar => exact .inr (.inl (L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_simpleKey_false ha.1 ha.2))
  case alias => exact .inr (.inr (body (by decide) (by rw [ha.1]; decide)))
  case doubleQuoted => exact .inr (.inr (body (by decide) (by rw [ha.1]; decide)))
  case singleQuoted => exact .inr (.inr (body (by decide) (by rw [ha.1]; decide)))
  case plain => exact .inr (.inr (body (by decide) ⟨ha.2.1.1, ha.2.1.2.2.1, ha.2.1.2.2.2.1, ha.2.1.2.2.2.2.1⟩))
  all_goals exact (last rfl (by decide)).elim

/-- **`key_line`**: behind a finished node outside flow, a key saved on the line means no key is allowed and
no indent check is owed. -/
lemma key_line {i : String} {s : ScannerState} (path : ScanPrefix i s) {L₀ : List PT} {v : PT}
    (hl : s.tokens.toList = L₀ ++ [v]) (hv : finished v.val = true) (hf : s.flowLevel = 0)
    (hd : s.directivesPresent = false) (hk : keyOk s = true) :
    s.simpleKeyAllowed = false ∧ s.needIndentCheck = false := by
  cases path with
  | seed =>
    have h1 : (scanSeed i).tokens.toList = [⟨(ScannerState.mk' i).currentPos, .streamStart, (ScannerState.mk' i).currentPos⟩] := by
      unfold scanSeed; split
      · rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]; rfl
      · rfl
    rw [h1] at hl
    rcases L₀ with _ | ⟨_, _ | _⟩ <;> simp at hl
    rw [← hl] at hv; cases hv
  | step _ h0 =>
    rcases key_step h0 (l := L₀.map (·.val)) (t := v.val) (by simp [vals, toks, hl]) hv hf with h | h | h
    · rw [hd] at h; cases h
    · simp [keyOk, h] at hk
    · exact h

/-- **the restated `last_real`**: where a key is saved on the line behind a finished node outside flow and the
grammar reads its `:` from the cursor, preprocessing pushed nothing: the node is still the last real token, and
no key is allowed. -/
lemma last_real_key {i : String} {s p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) {L₀ : List PT} {v : PT}
    (hl : s.tokens.toList = L₀ ++ [v]) (hv : finished v.val = true) (hf : s.flowLevel = 0)
    (hd : s.directivesPresent = false) (hk : keyOk s = true)
    {k : Nat} {b : SurfPos} {e : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (h : ColonVal k (surf i s) b e) :
    lastRealTokenVal? (adOf p).tokens = some v.val ∧ (adOf p).simpleKeyAllowed = false := by
  obtain ⟨_, kk, hsk, -, -⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  obtain ⟨h1, h2⟩ := key_line path hl hv hf hd hk
  obtain ⟨h3, h4⟩ := colon_stay path hsk h
  obtain ⟨ht, ha⟩ := pre_stay hsk hpre (h3.trans h1) (h4.trans h2)
  have had : (adOf p).tokens = p.tokens ∧ (adOf p).simpleKeyAllowed = p.simpleKeyAllowed := by
    unfold adOf; split <;> exact ⟨rfl, rfl⟩
  have hs : s.tokens = (L₀ ++ [v]).toArray := by rw [← hl]
  have hph : (v.val == YamlToken.placeholder) = false := by cases h : v.val <;> simp [h, finished] at hv ⊢
  refine ⟨?_, had.2.trans ha⟩
  rw [had.1, ht, hs]; simp [lastRealTokenVal?, hph]

/-- A content arm's character, where it is no `:`, is no blank, no break and no `#`. -/
lemma content_char {q s' : ScannerState} {c : Char} (hok : scanNextToken_dispatchContent q c = .ok s')
    (hc : c ≠ ':') : ¬(c = ' ' ∨ c = '\t') ∧ ¬(c = '\n' ∨ c = '\r') ∧ c ≠ '#' := by
  obtain ⟨h1, h2⟩ := L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_charFacts hok
  refine ⟨h1, fun h => hc (h2 (.inl (.inl (.inl ?_)))), fun h => hc (h2 (.inl (.inl (.inr h))))⟩
  rcases h with rfl | rfl <;> rfl

/-- **no `:` of the saved key at a content step behind a finished node outside flow**, a plain scalar at `:`
included: the scanner refuses a `:` glued to a finished node where no key is allowed. -/
lemma no_colon_fin {a : Arm} (hm : a ∈ OwedStart.content) {i : String} {s p s' : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hstep : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s')
    {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v]) (hv : finished v.val = true) (hf : s.flowLevel = 0)
    (k : Nat) (b : SurfPos) (e : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event) :
    ¬ (keyOk s = true ∧ ColonVal k (surf i s) b e) := by
  rintro ⟨hk, h⟩
  obtain ⟨-, -, hadj, hdp⟩ := content_path hm hstep hpre ha
  by_cases hc : c = ':'
  · subst hc
    have hd : s.directivesPresent = false :=
      (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hpre).symm.trans hdp
    obtain ⟨hlast, hall⟩ := last_real_key path hpre hl hv hf hd hk h
    have hin : (adOf p).inFlow = false := by
      have h1 := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre
      have h2 : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
      simp [ScannerState.inFlow, h2, h1, hf]
    have hcomp : v.val.completesFlowValue = true := by
      cases h : v.val <;> simp [h, finished] at hv <;> rfl
    simp [scanNextToken_checkAdjacentValue, hin, hall, hlast, hcomp] at hadj
  · exact no_colon path hpre (content_char (content_ok hm ha) hc) hc k b e h

/-- **S1 outside flow, all seven arms**: behind a closed flow collection the start is the state in front. -/
lemma behind_closer_all {a : Arm} (hm : a ∈ OwedStart.content) {i : String}
    {s p s' : ScannerState} {c : Char} (path : ScanPrefix i s) (hO : Owed i s)
    (hstep : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') {L₀ : List PT} {v : PT}
    (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val = .flowSequenceEnd ∨ v.val = .flowMappingEnd)
    (hf : s.flowLevel = 0) : Field.start.Holds i s' :=
  behind_closer hm path hO hpre ha hl hv hf (behindCloser_of_prefix path _ _ hl hv) fun b e =>
    no_colon_fin hm path hstep hpre ha hl (by rcases hv with h | h <;> rw [h] <;> rfl) hf _ b e

/-- info: 'L4YAML.Tests.Guards.StartBehindColon.behind_closer_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms behind_closer_all

end L4YAML.Tests.Guards.StartBehindColon
