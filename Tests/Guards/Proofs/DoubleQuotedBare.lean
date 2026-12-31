import Tests.Guards.Proofs.NodeWalkPrice
import Tests.Guards.Proofs.FlowWalkProof

/-!
# Item 956 — `BareFacts .doubleQuoted` and `BareRead .doubleQuoted`

The two inputs of item 953's bare walk (`walk_bare_of`) for the double-quoted arm: outside flow, with no property in
front, a `"` step keeps the scanner's facts and stops where the grammar's node and key stop.  Neither spends
membership.  The scanner's reading is the library's `dispatchContent_doubleQuoted_prod`; the grammar's stop is
`dq_end` (`UniqueFlow`), one function of the text for every indentation and context.
-/

namespace L4YAML.Tests.Guards.DoubleQuotedBare
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix adOf corr_of_prefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedStepFacts L4YAML.Tests.Guards.NodeWalkPrice
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.DirectiveRuns (vals toks)

/-- The token a step at a `"` pushes is a double-quoted scalar. -/
lemma dq_token {s s' : ScannerState} (hok : scanNextToken_dispatchContent s '"' = .ok s') :
    ∃ n, s'.tokens = s.tokens.push ⟨s.currentPos, .scalar n .doubleQuoted, s.currentPos⟩ := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i h_eq; exact absurd h_eq (by decide)
  · split at hok
    · rename_i h_eq; exact absurd h_eq (by decide)
    · split at hok
      · rename_i h_eq; exact absurd h_eq (by decide)
      · split at hok
        · rename_i h_eq; exact absurd h_eq (by decide)
        · split at hok
          · split at hok
            · simp at hok
            · rename_i s_dq hdq
              have h := Except.ok.inj hok; subst h
              obtain ⟨n, hn⟩ := L4YAML.Proofs.EmitterScannability.scanDoubleQuoted_tokens_push hdq
              exact ⟨n, by split <;> simpa using hn⟩
          · rename_i h_neq; exact absurd rfl h_neq

/-- The scanner's reading: the preprocessed state stands at a `"` where the separations in front end, and the
step stops where a double-quoted scalar read from there stops. -/
lemma dq_read {i : String} {s p s' : ScannerState} (path : ScanPrefix i s)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, '"')))
    (hc : scanNextToken_dispatchContent (adOf p) '"' = .ok s') :
    ScannerSurfCorr p (skipSep (surf i s)) ∧ ScannerSurfCorr s' (surf i s') ∧
      ∃ r, skipSep (surf i s) = ⟨'"' :: r, p.col⟩ ∧ SCDoubleQuoted 0 .blockIn (skipSep (surf i s)) (surf i s') := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨q, hq, -⟩ := land_skip hcorr hpre
  obtain ⟨rfl, -⟩ := L4YAML.Tests.Guards.QuoteReadingAt.landing path hpre hq (.inl rfl)
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre
  obtain ⟨r, hr⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hq hpk
  obtain ⟨sp', hd, -, hc'⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_doubleQuoted_prod (adOf p) _
    (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq) (by unfold adOf; split <;> exact hpk) hc
  obtain rfl := surf_of_corr (input_of_prefix (path.step h)) hc'
  exact ⟨hq, hc', r, hr, hd⟩

/-- A flow node at a `"` is that double-quoted scalar, at the node's indentation and context. -/
lemma dq_of_node {n : Nat} {c : YamlContext} {r : List Char} {col : Nat} {m : SurfPos} {e : List Event}
    (h : TFlowNode n c ⟨'"' :: r, col⟩ m e) : SCDoubleQuoted n c ⟨'"' :: r, col⟩ m := by
  cases h with
  | alias _ _ _ _ _ h => cases h.1
  | propsContent _ _ _ _ _ _ _ _ h => rcases props_head h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | propsEmpty _ _ _ _ _ h => rcases props_head h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | content _ _ _ _ _ h =>
    cases h with
    | plain _ _ _ _ h => exact (plain_not_lit h (.mk _ _) (by decide) (by decide)).elim
    | flowSeq _ _ _ _ _ h => cases h <;> cases ‹GLit '[' _ _›
    | flowMap _ _ _ _ _ h => cases h <;> cases ‹GLit '{' _ _›
    | singleQ _ _ _ _ h => cases h; rename_i h _ _; cases h
    | doubleQ _ _ _ _ h => exact h

/-- An implicit key at a `"` is that double-quoted scalar on one line, and the blanks behind it. -/
lemma dq_of_key {r : List Char} {col : Nat} {u : SurfPos} {e : List Event}
    (h : TImplicitKey ⟨'"' :: r, col⟩ u e) :
    ∃ m, SCDoubleQuoted 0 .blockKey ⟨'"' :: r, col⟩ m ∧ GOpt SSeparateInLine m u := by
  cases h with
  | jsonKey _ s₁ _ _ hn ho => exact ⟨s₁, dq_of_node hn, ho⟩
  | yamlKey _ s₁ _ hp ho => exact (plain_not_lit hp (.mk _ _) (by decide) (by decide)).elim

/-- **`BareRead .doubleQuoted`**: the step stops where the grammar's flow node stops, and the blanks of a key
are read from there. -/
lemma bareRead_doubleQuoted : BareRead .doubleQuoted := by
  rintro i s s' p c path - - - hs hpre ⟨rfl, hc⟩
  obtain ⟨-, -, r, hr, hd⟩ := dq_read path hs hpre hc
  unfold ReadStop; rw [hr] at hd ⊢
  refine ⟨fun n m₀ m e hn _ => (dq_end (dq_of_node hn)).trans (dq_end hd).symm, fun u e r' col' hk _ => ?_⟩
  obtain ⟨m, hm, ho⟩ := dq_of_key hk
  rw [(dq_end hd).trans (dq_end hm).symm]; exact ho

/-- A double-quoted character spans no line break. -/
lemma char_span {a m : SurfPos} (h : SNbDoubleChar a m) :
    ∃ mid, a.chars = mid ++ m.chars ∧ ∀ ch ∈ mid, ¬ isLineBreakProp ch := by
  have hb : ¬ isLineBreakProp '\\' := by decide
  have hx := fun {c} (h : isNsHexDigit c) => not_break_iff.mpr (hex_facts h).2.2.2
  cases h with
  | plain c rest col hj _ _ =>
    refine ⟨[c], rfl, fun ch hc => ?_⟩
    obtain rfl : ch = c := by simpa using hc
    rintro (h | h) <;> simp only [isLineFeedProp, isCarriageReturnProp, beq_iff_eq] at h <;> subst h <;> revert hj <;> decide
  | escape ec rest col hv =>
    exact ⟨['\\', ec], rfl, by simp [hb, not_break_iff.mpr (namedEscape_not_break hv)]⟩
  | hexEscape2 rest col h1 h2 hh1 hh2 =>
    exact ⟨['\\', 'x', h1, h2], rfl, by simp [hb, hx hh1, hx hh2, show ¬ isLineBreakProp 'x' by decide]⟩
  | hexEscape4 rest col h1 h2 h3 h4 hh1 hh2 hh3 hh4 _ =>
    exact ⟨['\\', 'u', h1, h2, h3, h4], rfl,
      by simp [hb, hx hh1, hx hh2, hx hh3, hx hh4, show ¬ isLineBreakProp 'u' by decide]⟩
  | hexEscape8 rest col h1 h2 h3 h4 h5 h6 h7 h8 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8 _ =>
    exact ⟨['\\', 'U', h1, h2, h3, h4, h5, h6, h7, h8], rfl, by
      simp [hb, hx hh1, hx hh2, hx hh3, hx hh4, hx hh5, hx hh6, hx hh7, hx hh8, show ¬ isLineBreakProp 'U' by decide]⟩

/-- A double-quoted scalar read as a key spans no line break. -/
lemma key_span {n : Nat} {a m : SurfPos} (h : SCDoubleQuoted n .blockKey a m) :
    ∃ mid, a.chars = mid ++ m.chars ∧ ∀ ch ∈ mid, ¬ isLineBreakProp ch := by
  cases h with
  | mk =>
    rename_i s₁ s₂ h1 ht h2
    simp only [SNbDoubleText] at ht
    have : ∃ mid, s₁.chars = mid ++ s₂.chars ∧ ∀ ch ∈ mid, ¬ isLineBreakProp ch := by
      clear h1 h2
      induction ht with
      | nil => exact ⟨[], rfl, nofun⟩
      | cons =>
        rename_i h₁ _ ih
        obtain ⟨a, ha, ha'⟩ := char_span h₁
        obtain ⟨b, hb, hb'⟩ := ih
        exact ⟨a ++ b, by rw [ha, hb, List.append_assoc], fun ch hc => by
          rcases List.mem_append.mp hc with hc | hc
          · exact ha' ch hc
          · exact hb' ch hc⟩
    obtain ⟨mid, hm, hm'⟩ := this
    cases h1; cases h2
    simp only at hm
    refine ⟨'"' :: mid ++ ['"'], by simp [hm], fun ch hc => ?_⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc | rfl
    · decide
    · exact hm' ch hc
    · decide

/-- A span with no line break adds none to the count. -/
lemma lineBreaks_span (pre : List Char) : ∀ mid : List Char, (∀ ch ∈ mid, ¬ isLineBreakProp ch) →
    lineBreaks (pre ++ mid) = lineBreaks pre := by
  intro mid
  induction mid using chars_snoc_induction with
  | h0 => simp
  | hs l a ih =>
    intro h
    have ha := not_break_iff.mp (h a (by simp))
    rw [← List.append_assoc, lineBreaks_snoc, ih fun ch hc => h ch (by simp [hc])]
    simp only [not_or] at ha
    simp [ha.1, ha.2]

/-- **`BareFacts .doubleQuoted`**: the step's own facts outside flow with no property in front. -/
lemma bareFacts_doubleQuoted : BareFacts .doubleQuoted := by
  rintro i s s' p c path hf hp hC hs hpre ⟨rfl, hc⟩
  obtain ⟨hq, hq', r, hr, hd⟩ := dq_read path hs hpre hc
  obtain ⟨n, hn⟩ := dq_token hc
  obtain ⟨N, v, hl, hv, hvo, hN⟩ := content_added hpre hn
  obtain ⟨hp', hpk'⟩ := park_finished (L := s.tokens.toList ++ N) hl (by rw [hv]; rfl)
  have hfa : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  have hpf := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre
  refine ⟨hr ▸ ⟨_, _, _, rfl, L4YAML.Tests.Guards.QuoteReadingAt.q_cp (.inl rfl)⟩,
    by rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc, hfa, hpf, hf],
    hp', hpk', fun w => ?_, ?_, fun u e r' col' hk _ => ?_⟩
  · refine explicitOpen_append i w (M := v :: N.reverse) (by simp [hl]) (by simp) ?_ ?_
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [hv]; exact ⟨nofun, nofun⟩
      · rcases (hN t (List.mem_reverse.mp ht)).1 with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · intro k hk hkk t ht
      obtain ⟨L, hL⟩ : ∃ L, s.tokens.toList = L ++ [k] := by
        rw [List.head?_reverse] at hk; exact List.getLast?_eq_some_iff.mp hk
      have ho := (L4YAML.Proofs.StepFacts.offset_behind_indicator path hL (wd := 1) (by rw [hkk]; rfl)).1
      rcases List.mem_cons.mp ht with rfl | ht
      · omega
      · have := (hN t (List.mem_reverse.mp ht)).2; omega
  · rw [hr, L4YAML.Proofs.StepFacts.levels_content_of_prefix path hpre hc, ite_eq_left hf]
  · rw [hr] at hk hd hq ⊢
    obtain ⟨m, hm, -⟩ := dq_of_key hk
    obtain rfl : m = surf i s' := (dq_end hm).trans (dq_end hd).symm
    obtain ⟨mid, hmid, hnb⟩ := key_span hm
    obtain ⟨pre, hpre', -⟩ := hq.input_prefix
    have hin : s'.input = p.input := (input_of_prefix (path.step hs)).trans
      ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)).symm
    have hline : s'.line = p.line := by
      rw [(hq.line_col pre hpre').2.2.2.1, (hq'.line_col (pre ++ mid) (by
        rw [hin, hpre', List.append_assoc]; exact congrArg _ hmid)).2.2.2.1, lineBreaks_span pre mid hnb]
    have ha := content_allowed path hf hp hC hpre (content_no_directive hs hpre (by decide) fun t ht => by
      obtain rfl : YamlToken.scalar n .doubleQuoted = t := by simpa [vals, toks, hn] using ht
      exact ⟨nofun, nofun⟩) (surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans
        (input_of_prefix path)) (hr ▸ hq)) fun _ => (L4YAML.Tests.Guards.QuoteReadingAt.q_cp (.inl rfl)).plain
    obtain ⟨u₀, w, -, hsave, -⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
    have hfu : u₀.inFlow = false := by
      rw [← L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_inFlow u₀,
        ← L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow, ← hsave]
      simp [ScannerState.inFlow, hpf, hf]
    have hau : u₀.simpleKeyAllowed = true := by
      cases h_s : u₀.simpleKeyAllowed with
      | true => rfl
      | false =>
        rw [hsave, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
          L4YAML.Proofs.EntryBoundaryLayout.saveSimpleKey_id_of_not_allowed h_s, h_s] at ha
        exact absurd ha (by simp)
    have hkey : p.simpleKey.possible = true ∧ p.simpleKey.pos = p.currentPos := by
      rw [hsave, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
        L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_currentPos]
      unfold saveSimpleKey
      rw [ite_eq_right (by simp [hfu]), ite_eq_left hau]
      exact ⟨rfl, rfl⟩
    have he : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
    have hpos := (L4YAML.Proofs.StreamAccum.dispatchContent_doubleQuoted_key_prod (adOf p) _
      (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq)
      (by unfold adOf; split <;> exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre) hc).1
    have hposs := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.dispatchContent_quoted_possible (.inl rfl) hc
    rw [he] at hpos hposs
    refine ⟨?_, by rw [hpos, hkey.2]; rfl⟩
    simp only [keyOk, hposs, hkey.1, hpos, hkey.2, hline, Bool.true_and, beq_iff_eq]; rfl

/-- **The double-quoted bare walk**, with no premise left. -/
lemma walk_bare_doubleQuoted : Walk .bare .doubleQuoted := walk_bare_of bareFacts_doubleQuoted bareRead_doubleQuoted

#print axioms bareRead_doubleQuoted
#print axioms bareFacts_doubleQuoted
#print axioms walk_bare_doubleQuoted

end L4YAML.Tests.Guards.DoubleQuotedBare
