import Tests.Guards.Proofs.DoubleQuotedBare
import Tests.Guards.Proofs.LeadingChar

/-!
# Item 959 — `BareFacts .singleQuoted` and `BareRead .singleQuoted`

The two inputs of item 953's bare walk (`walk_bare_of`) for the single-quoted arm, on item 958's three facts over
the leading character.  Unlike a double-quoted scalar, a single-quoted scalar's stop is not a function of its
text: at a `''` the grammar also reads the scalar that stops at the first quote of the pair.  The readings
`ReadStop` asks of are not that one: the scanner stops in front of no `'` (`validateTrailingContent`), and
neither comments nor a key's blanks-then-`:` start at a `'`; `sq_end` then gives one stop.
-/

namespace L4YAML.Tests.Guards.SingleQuotedBare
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
open L4YAML.Tests.Guards.DoubleQuotedBare (lineBreaks_span)

/-- A step at a `'` outside flow pushes a single-quoted scalar and stops in front of no `'`. -/
lemma sq_step {s s' : ScannerState} (hf : s.inFlow = false)
    (hok : scanNextToken_dispatchContent s '\'' = .ok s') :
    (∃ n, s'.tokens = s.tokens.push ⟨s.currentPos, .scalar n .singleQuoted, s.currentPos⟩) ∧
      s'.peek? ≠ some '\'' := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i h_eq; exact absurd h_eq (by decide)
  split at hok
  · rename_i h_eq; exact absurd h_eq (by decide)
  split at hok
  · rename_i h_eq; exact absurd h_eq (by decide)
  split at hok
  · rename_i h_eq; exact absurd h_eq (by decide)
  split at hok
  · rename_i h_eq; exact absurd h_eq (by decide)
  split at hok
  · generalize h_sq : scanSingleQuoted s = r at hok
    cases r with
    | error => exact absurd hok (by simp)
    | ok v =>
      obtain rfl := Except.ok.inj hok
      obtain ⟨n, hn⟩ := L4YAML.Proofs.StreamAccum.scanSingleQuoted_tokens h_sq
      refine ⟨⟨n, by split <;> simpa using hn⟩, fun hq => ?_⟩
      have hv : v.peek? = some '\'' := by rw [← hq]; split <;> rfl
      have hfo := L4YAML.Proofs.ScalarWalkColFloor.scanSingleQuoted_follower h_sq hf
      unfold L4YAML.Proofs.ScalarWalkColFloor.TrailingFollower at hfo
      rw [skipTrailingSpaces, hv] at hfo
      simp only [show ('\'' == ' ' || '\'' == '\t') = false by decide, Bool.false_eq_true, ↓reduceIte] at hfo
      rcases hfo with h | ⟨c, h, h'⟩ <;> rw [hv] at h <;> cases h
      revert h'; decide
  · rename_i h_neq; exact absurd rfl h_neq

/-- The scanner's reading: the preprocessed state stands at a `'` where the separations in front end, and the
step stops, in front of no `'`, where a single-quoted scalar read from there stops. -/
lemma sq_read {i : String} {s p s' : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, '\'')))
    (hc : scanNextToken_dispatchContent (adOf p) '\'' = .ok s') :
    ScannerSurfCorr p (skipSep (surf i s)) ∧ ScannerSurfCorr s' (surf i s') ∧ NotQuote (surf i s') ∧
      ∃ r, skipSep (surf i s) = ⟨'\'' :: r, p.col⟩ ∧ SCSingleQuoted 0 .blockIn (skipSep (surf i s)) (surf i s') := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨q, hq, -⟩ := land_skip hcorr hpre
  obtain ⟨rfl, -⟩ := L4YAML.Tests.Guards.QuoteReadingAt.landing path hpre hq (.inr rfl)
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre
  obtain ⟨r, hr⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hq hpk
  obtain ⟨sp', hd, -, hc'⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_singleQuoted_prod (adOf p) _
    (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq) (by unfold adOf; split <;> exact hpk) hc
  obtain rfl := surf_of_corr (input_of_prefix (path.step h)) hc'
  have hfa : (adOf p).inFlow = false := by
    have : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
    simp [ScannerState.inFlow, this, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre, hf]
  refine ⟨hq, hc', fun rest col e => (sq_step hfa hc).2 ?_, r, hr, hd⟩
  rw [peek_eq_head_of_corr hc', e]; rfl

/-- A flow node at a `'` is that single-quoted scalar, at the node's indentation and context. -/
lemma sq_of_node {n : Nat} {c : YamlContext} {r : List Char} {col : Nat} {m : SurfPos} {e : List Event}
    (h : TFlowNode n c ⟨'\'' :: r, col⟩ m e) : SCSingleQuoted n c ⟨'\'' :: r, col⟩ m := by
  cases h with
  | alias _ _ _ _ _ h => cases h.1
  | propsContent _ _ _ _ _ _ _ _ h => rcases props_head h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | propsEmpty _ _ _ _ _ h => rcases props_head h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
  | content _ _ _ _ _ h =>
    cases h with
    | plain _ _ _ _ h => exact (plain_not_lit h (.mk _ _) (by decide) (by decide)).elim
    | flowSeq _ _ _ _ _ h => cases h <;> cases ‹GLit '[' _ _›
    | flowMap _ _ _ _ _ h => cases h <;> cases ‹GLit '{' _ _›
    | singleQ _ _ _ _ h => exact h
    | doubleQ _ _ _ _ h => cases h; rename_i h _ _; cases h

/-- An implicit key at a `'` is that single-quoted scalar on one line, and the blanks behind it. -/
lemma sq_of_key {r : List Char} {col : Nat} {u : SurfPos} {e : List Event}
    (h : TImplicitKey ⟨'\'' :: r, col⟩ u e) :
    ∃ m, SCSingleQuoted 0 .blockKey ⟨'\'' :: r, col⟩ m ∧ GOpt SSeparateInLine m u := by
  cases h with
  | jsonKey _ s₁ _ _ hn ho => exact ⟨s₁, sq_of_node hn, ho⟩
  | yamlKey _ s₁ _ hp ho => exact (plain_not_lit hp (.mk _ _) (by decide) (by decide)).elim

/-- **The `''` reading, node side**: a single-quoted scalar with comments behind it stops in front of no `'`. -/
lemma sq_comments_notQuote {n : Nat} {c : YamlContext} {a m₀ m : SurfPos} (h : SCSingleQuoted n c a m₀)
    (hm : SSLComments m₀ m) : NotQuote m₀ := by
  intro rest col e
  rcases sslComments_shape' hm with ⟨-, h0⟩ | hh
  · have := sq_col h; omega
  · rw [e] at hh; simp [SepHead] at hh

/-- **The `''` reading, key side**: a single-quoted scalar with blanks then a `:` behind it stops in front of
no `'`. -/
lemma sq_colon_notQuote {n : Nat} {c : YamlContext} {a m u : SurfPos} {r : List Char} {col : Nat}
    (h : SCSingleQuoted n c a m) (ho : GOpt SSeparateInLine m u) (hu : u = ⟨':' :: r, col⟩) : NotQuote m := by
  intro rest col' e
  cases ho with
  | none => rw [e] at hu; cases hu
  | some =>
    rename_i hs
    rcases sepInLine_shape' hs with ⟨-, h0⟩ | hh
    · have := sq_col h; omega
    · rw [e] at hh; simp [SepHead] at hh

/-- **`BareRead .singleQuoted`**: the step stops where the grammar's flow node with comments behind stops, and the
blanks of a key a `:` follows are read from there. -/
lemma bareRead_singleQuoted : BareRead .singleQuoted := by
  rintro i s s' p c path hf - - hs hpre ⟨rfl, hc⟩
  obtain ⟨-, -, hnq, r, hr, hd⟩ := sq_read path hf hs hpre hc
  unfold ReadStop; rw [hr] at hd ⊢
  refine ⟨fun n m₀ m e hn hm => ?_, fun u e r' col' hk hu => ?_⟩
  · have hn := sq_of_node hn
    exact (sq_end hn (sq_comments_notQuote hn hm)).trans (sq_end hd hnq).symm
  · obtain ⟨m, hm, ho⟩ := sq_of_key hk
    rw [(sq_end hd hnq).trans (sq_end hm (sq_colon_notQuote hm ho hu)).symm]; exact ho

/-- A single-quoted scalar read as a key spans no line break. -/
lemma key_span {n : Nat} {a m : SurfPos} (h : SCSingleQuoted n .blockKey a m) :
    ∃ mid, a.chars = mid ++ m.chars ∧ ∀ ch ∈ mid, ¬ isLineBreakProp ch := by
  cases h with
  | mk =>
    rename_i s₁ s₂ h1 ht h2
    simp only [SNbSingleText] at ht
    have : ∃ mid, s₁.chars = mid ++ s₂.chars ∧ ∀ ch ∈ mid, ¬ isLineBreakProp ch := by
      clear h1 h2
      induction ht with
      | nil => exact ⟨[], rfl, nofun⟩
      | cons =>
        rename_i h₁ _ ih
        obtain ⟨b, hb, hb'⟩ := ih
        cases h₁ with
        | plain c rest col hj _ =>
          refine ⟨c :: b, by simpa using hb, fun ch hc => ?_⟩
          rcases List.mem_cons.mp hc with rfl | hc
          · rintro (h | h) <;> simp only [isLineFeedProp, isCarriageReturnProp, beq_iff_eq] at h <;> subst h <;>
              revert hj <;> decide
          · exact hb' ch hc
        | escapedQuote rest col =>
          refine ⟨'\'' :: '\'' :: b, by simpa using hb, fun ch hc => ?_⟩
          simp only [List.mem_cons] at hc
          rcases hc with rfl | rfl | hc
          · decide
          · decide
          · exact hb' ch hc
    obtain ⟨mid, hm, hm'⟩ := this
    cases h1; cases h2
    simp only at hm
    refine ⟨'\'' :: mid ++ ['\''], by simp [hm], fun ch hc => ?_⟩
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc | rfl
    · decide
    · exact hm' ch hc
    · decide

/-- **`BareFacts .singleQuoted`**: the step's own facts outside flow with no property in front. -/
lemma bareFacts_singleQuoted : BareFacts .singleQuoted := by
  rintro i s s' p c path hf hp hC hs hpre ⟨rfl, hc⟩
  obtain ⟨hq, hq', hnq, r, hr, hd⟩ := sq_read path hf hs hpre hc
  have hfa : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  have hpf := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre
  obtain ⟨n, hn⟩ := (sq_step (by simp [ScannerState.inFlow, hfa, hpf, hf]) hc).1
  obtain ⟨N, v, hl, hv, hvo, hN⟩ := content_added hpre hn
  obtain ⟨hp', hpk'⟩ := park_finished (L := s.tokens.toList ++ N) hl (by rw [hv]; rfl)
  refine ⟨hr ▸ ⟨_, _, _, rfl, L4YAML.Tests.Guards.QuoteReadingAt.q_cp (.inr rfl)⟩,
    by rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc, hfa, hpf, hf],
    hp', hpk', fun w => ?_, ?_, fun u e r' col' hk hu => ?_⟩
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
  · have hland : surf i p = skipSep (surf i s) := surf_of_corr
      ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)) hq
    rw [hr] at hk hd hq ⊢
    obtain ⟨m, hm, ho⟩ := sq_of_key hk
    obtain rfl : m = surf i s' := (sq_end hm (sq_colon_notQuote hm ho hu)).trans (sq_end hd hnq).symm
    obtain ⟨mid, hmid, hnb⟩ := key_span hm
    obtain ⟨pre, hpre', -⟩ := hq.input_prefix
    have hin : s'.input = p.input := (input_of_prefix (path.step hs)).trans
      ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)).symm
    have hline : s'.line = p.line := by
      rw [(hq.line_col pre hpre').2.2.2.1, (hq'.line_col (pre ++ mid) (by
        rw [hin, hpre', List.append_assoc]; exact congrArg _ hmid)).2.2.2.1, lineBreaks_span pre mid hnb]
    have ha := content_allowed path hf hp hC hpre (content_no_directive hs hpre (by decide) fun t ht => by
      obtain rfl : YamlToken.scalar n .singleQuoted = t := by simpa [vals, toks, hn] using ht
      exact ⟨nofun, nofun⟩) hland fun _ => (L4YAML.Tests.Guards.QuoteReadingAt.q_cp (.inr rfl)).plain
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
    have hpos := (L4YAML.Proofs.StreamAccum.dispatchContent_singleQuoted_key_prod (adOf p) _
      (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq)
      (by unfold adOf; split <;> exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre) hc).1
    have hposs := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.dispatchContent_quoted_possible (.inr rfl) hc
    rw [he] at hpos hposs
    refine ⟨?_, by rw [hpos, hkey.2]; rfl⟩
    simp only [keyOk, hposs, hkey.1, hpos, hkey.2, hline, Bool.true_and, beq_iff_eq]; rfl

/-- **The single-quoted bare walk**, with no premise left. -/
lemma walk_bare_singleQuoted : Walk .bare .singleQuoted := walk_bare_of bareFacts_singleQuoted bareRead_singleQuoted

#print axioms sq_step
#print axioms sq_read
#print axioms sq_of_node
#print axioms sq_of_key
#print axioms sq_comments_notQuote
#print axioms sq_colon_notQuote
#print axioms key_span
#print axioms bareRead_singleQuoted
#print axioms bareFacts_singleQuoted
#print axioms walk_bare_singleQuoted

end L4YAML.Tests.Guards.SingleQuotedBare
