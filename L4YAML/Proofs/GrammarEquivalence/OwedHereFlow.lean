/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.OwedHere

/-!
# The cursor behind a `,` (item 895)

The `here` leaf of the arm `flowEntry`.  A flow node or entry is never empty and starts neither at a blank
nor at `,` `]` `}`, so in front of a `,` the open entry is at its end, and the collection's tail reads on.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedHere
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge (ScannerSurfCorr)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.PositionalStepFacts (PT)

/-! ## Landing: the scanner's walk and the grammar's separations stop at one place -/

/-- The scanner lands where every separation from its state ends. -/
lemma land_skip {s p : ScannerState} {sp : SurfPos} {c : Char} (hc : ScannerSurfCorr s sp)
    (h : scanNextToken_preprocess s = .ok (some (p, c))) :
    ∃ sq, ScannerSurfCorr p sq ∧ skipSep sp = skipSep sq := by
  obtain ⟨m, w, q, hd, hw, ht, hcq, hp, -⟩ := L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p c hc h
  obtain rfl : q = w := hp.resolve_right fun hn => by
    rw [L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ h] at hn; cases hn
  refine ⟨q, hcq, ?_⟩
  rw [← gstar_sswhite_skip hw]
  rcases hd with ⟨h | ⟨-, x, y, hx, hy, hz⟩, -⟩ | ⟨rfl, -⟩
  · exact sslComments_skip h
  · rw [optText_comment_skip (.some _ _ hx) hy, gstar_slComment_skip hz]
  · rfl

/-- What starts off a blank and off `,` `]` `}` does not start where the separations end at one of these. -/
lemma not_start {n : Nat} {c : YamlContext} {P : TRel} {a b q : SurfPos} {e : List Event} (hq : skipSep a = q) (he : EStop q)
    (hP : ∀ {x y e}, P x y e → SepStop x ∧ ¬ EStop x) : ¬ TSeq (OSep n c) P a b e := by
  intro h
  cases h; rename_i h h'
  obtain ⟨h1, h2⟩ := hP h'
  exact h2 (gopt_sep_det h.1 h1 ▸ hq ▸ he)

lemma node_start {n : Nat} {c : YamlContext} {x y : SurfPos} {e : List Event} (h : TFlowNode n c x y e) :
    SepStop x ∧ ¬ EStop x := ⟨node_sepStop h, node_not_estop h⟩

lemma colon_start {P : TRel} {x y : SurfPos} {e : List Event} (h : TSeq (Lift (GLit ':')) P x y e) :
    SepStop x ∧ ¬ EStop x := by
  cases h; rename_i h _; exact ⟨colon_sepStop h.1, colon_not_estop h.1⟩

/-- **In front of `,` `]` `}` the open entry ends within the separations**: at most a comment is read. -/
lemma flowEntry_here {n : Nat} {c : YamlContext} {i : String} {s : ScannerState} {top : Bool} {a b q : SurfPos}
    {e : List Event} (hq : skipSep a = q) (he : EStop q) (h : (FlowEntry n c i s top).1 a b e) : skipSep b = q := by
  have hcv : ∀ {b e}, ¬ FlowColonVal n c a b e := fun h => not_start hq he colon_start h
  have hnd : ∀ {P : TRel} {b e}, ¬ TSeq (OSep n c) (TSeq (TFlowNode n c) P) a b e := fun h =>
    not_start hq he (fun h => by cases h; rename_i h _; exact node_start h) h
  have hin : ∀ {a : SurfPos}, skipSep a = q → ∀ {p : Prop} {P : TRel} {b e},
      ¬ Guard p (TSeq (Lift (RSeq (GOpt SSeparateInLine) (GLit ':'))) P) a b e := by
    rintro a hq p P b e ⟨-, h⟩
    cases h; rename_i h _
    obtain ⟨⟨m, h1, h2⟩, -⟩ := h
    have : skipSep a = m := by
      rw [← skipSep_stop (colon_sepStop h2)]
      cases h1 with
      | none => rfl
      | some _ h => exact sepInLine_skip h
    exact colon_not_estop h2 (this ▸ hq ▸ he)
  unfold FlowEntry at h
  simp only at h
  split at h
  iterate 3
    · refine absurd h (not_start hq he fun h => ?_)
      cases top
      · exact ⟨eshape_sepStop (mapEntry_shape h), eshape_not_estop (mapEntry_shape h)⟩
      · exact ⟨eshape_sepStop (seqEntry_shape h), eshape_not_estop (seqEntry_shape h)⟩
  · cases h with
    | left _ _ _ h => exact (congrArg skipSep h.1).trans hq
    | right _ _ _ h => exact absurd h (not_start hq he node_start)
  · split at h
    · cases h; rename_i m _ _ hl h
      have hm : skipSep m = q := by
        split at hl
        · cases hl with
          | left _ _ _ hl => exact (congrArg skipSep hl.1).trans hq
          | right _ _ _ hl =>
            obtain ⟨⟨x, hx, y, hy, hz⟩, -⟩ := hl
            rw [← hq, optText_comment_skip (.some _ _ hx) hy, gstar_slComment_skip hz]
        · exact (congrArg skipSep hl.1).trans hq
      cases h with
      | left _ _ _ h => exact (congrArg skipSep h.1).trans hm
      | right _ _ _ h =>
        split at h
        · exact absurd h (hin hm)
        · exact absurd h (not_start hm he colon_start)
    · cases h with
      | left _ _ _ h => exact (congrArg skipSep h.1).trans hq
      | right _ _ _ h => cases h with
        | left _ _ _ h => exact absurd h hnd
        | right _ _ _ h => exact absurd h hcv
  · cases h with
    | left _ _ _ h => exact (congrArg skipSep h.1).trans hq
    | right _ _ _ h => cases h with
      | left _ _ _ h => exact absurd h hnd
      | right _ _ _ h => exact absurd h hcv

/-- The collection closed with no entry: a separation and its bracket. -/
lemma flowEntry_close {n : Nat} {c : YamlContext} {i : String} {s : ScannerState} {top : Bool} {a b : SurfPos}
    {e : List Event} (h : (FlowEntry n c i s top).2 a b e) : TSeq (OSep n c) (Close top) a b e := by
  unfold FlowEntry at h
  simp only at h
  split at h
  iterate 3 · exact h
  · exact h.elim
  · split at h <;> exact h.elim
  · exact h.elim

lemma close_start {top : Bool} {x y : SurfPos} {e : List Event} (h : Close top x y e) : EStop x ∧ x.chars.head? ≠ some ',' := by
  cases top <;> cases h.1 <;> simp [EStop]

/-- Behind a `,` the open entry is a whole one, or the collection closes. -/
lemma flowEntry_comma {n : Nat} {c : YamlContext} {i : String} {s : ScannerState} {top : Bool}
    (h : (realToks s).head?.map (·.val) = some .flowEntry) : FlowEntry n c i s top =
      (TSeq (OSep n c) (if top then TFlowSeqEntry n c else TFlowMapEntry n c), TSeq (OSep n c) (Close top)) := by
  simp only [FlowEntry, h]

/-- **The open collections across a `,`.** -/
lemma flowInner_comma {n : Nat} {c : YamlContext} {i : String} {s s' : ScannerState} {st : List Bool} {a b : SurfPos}
    {r : List Char} {k : Nat} {e : List Event} (hq : skipSep a = ⟨',' :: r, k⟩)
    (hl : (realToks s').head?.map (·.val) = some .flowEntry) (h : FlowInner n c i s st a b e) :
    ∃ e', FlowInner n c i s' st ⟨r, k + 1⟩ b e' := by
  have he : EStop ⟨',' :: r, k⟩ := by simp [EStop]
  have ncl : ∀ {a : SurfPos}, skipSep a = ⟨',' :: r, k⟩ → ∀ {top x}, OSep n c a x [] → ∀ {y e}, ¬ Close top x y e := by
    intro a hq top x hx y e h
    obtain ⟨h1, h2⟩ := close_start h
    rw [gopt_sep_det hx.1 (estop_sepStop h1), hq] at h2; simp at h2
  cases st with
  | nil => exact h.elim
  | cons top rest =>
    cases h; rename_i m e₁ e₂ h ho
    suffices H : ∃ e', TAlt (TSeq (FlowEntry n c i s' top).1 (FlowTail n c top)) (FlowEntry n c i s' top).2
        ⟨r, k + 1⟩ m e' from ⟨_, .mk _ m _ _ _ H.choose_spec ho⟩
    rw [flowEntry_comma hl]
    cases h with
    | right _ _ _ h =>
      generalize hx : e₁ ++ e₂ = e' at *
      cases flowEntry_close h with
      | mk _ _ _ _ _ h1 h2 => obtain ⟨h1, rfl⟩ := h1; exact absurd h2 (ncl hq ⟨h1, rfl⟩)
    | left _ _ _ h =>
      cases h; rename_i h h'
      have hq := flowEntry_here hq he h
      cases h'; rename_i h h'
      obtain ⟨h, rfl⟩ := h
      cases h' with
      | left _ _ _ h' => exact absurd h' (ncl hq ⟨h, rfl⟩)
      | right _ _ _ h' =>
        cases h'; rename_i hc h'
        have := gopt_sep_det h (lit_sepStop hc.1 (by decide) (by decide) (by decide))
        rw [hq] at this; subst this
        obtain ⟨hc, rfl⟩ := hc
        cases hc
        cases h'; rename_i z _ _ ho' h'
        cases h' with
        | left _ _ _ h' => exact ⟨_, .right _ _ _ (.mk _ _ _ _ _ ho' h')⟩
        | right _ _ _ h' =>
          cases h'; rename_i y _ _ hE hC
          cases top
          · cases hE with
            | single _ _ _ _ _ _ h1 h2 => exact ⟨_, .left _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ _ ho' h1) (.mk _ _ _ _ _ ⟨h2, rfl⟩ (.left _ _ _ hC)))⟩
            | consMore _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 =>
              exact ⟨_, .left _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ _ ho' h1) (.mk _ _ _ _ _ ⟨h2, rfl⟩ (.right _ _ _
                (.mk _ _ _ _ _ ⟨h3, rfl⟩ (.mk _ _ _ _ _ ⟨h4, rfl⟩ (.right _ _ _ (.mk _ _ _ _ _ h5 hC)))))))⟩
            | consEnd _ _ _ _ _ _ _ _ h1 h2 h3 h4 =>
              exact ⟨_, .left _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ _ ho' h1) (.mk _ _ _ _ _ ⟨h2, rfl⟩ (.right _ _ _
                (.mk _ _ _ _ _ ⟨h3, rfl⟩ (.mk _ _ _ _ _ ⟨h4, rfl⟩ (.left _ _ _ hC))))))⟩
          · cases hE with
            | single _ _ _ _ _ _ h1 h2 => exact ⟨_, .left _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ _ ho' h1) (.mk _ _ _ _ _ ⟨h2, rfl⟩ (.left _ _ _ hC)))⟩
            | consMore _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 =>
              exact ⟨_, .left _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ _ ho' h1) (.mk _ _ _ _ _ ⟨h2, rfl⟩ (.right _ _ _
                (.mk _ _ _ _ _ ⟨h3, rfl⟩ (.mk _ _ _ _ _ ⟨h4, rfl⟩ (.right _ _ _ (.mk _ _ _ _ _ h5 hC)))))))⟩
            | consEnd _ _ _ _ _ _ _ _ h1 h2 h3 h4 =>
              exact ⟨_, .left _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ _ ho' h1) (.mk _ _ _ _ _ ⟨h2, rfl⟩ (.right _ _ _
                (.mk _ _ _ _ _ ⟨h3, rfl⟩ (.mk _ _ _ _ _ ⟨h4, rfl⟩ (.left _ _ _ hC))))))⟩

/-! ## What a step inside flow that appends a plain mark leaves as it is -/

/-- The input does not hold a `?` where these tokens stand, and none is a key or a value. -/
def Marks (i : String) (l : List PT) : Prop :=
  ∀ t ∈ l, t.val ≠ .key ∧ t.val ≠ .value ∧ t.val ≠ .blockEntry ∧ charAt i t.pos.offset ≠ some '?'

lemma explicit_append {i : String} {s s' : ScannerState} {l : List PT} (h : s'.tokens.toList = s.tokens.toList ++ l)
    (hl : Marks i l) (w : Nat) : explicitKey i s' w = explicitKey i s w ∧ explicitOpen i s' w = explicitOpen i s w := by
  have hw : s'.tokens.toList.reverse.takeWhile (fun t => !(t.val == .key && t.pos.col == w)) =
      l.reverse ++ s.tokens.toList.reverse.takeWhile (fun t => !(t.val == .key && t.pos.col == w)) := by
    rw [h, List.reverse_append, List.takeWhile_append_of_pos]
    intro t ht
    have := (hl t (by simpa using ht)).1
    simp [this]
  have hk : explicitKey i s' w = explicitKey i s w := by
    simp only [explicitKey, hw]
    have hd : s'.tokens.toList.reverse = l.reverse ++ s.tokens.toList.reverse := by rw [h, List.reverse_append]
    rw [hd]
    generalize s.tokens.toList.reverse.takeWhile (fun t => !(t.val == .key && t.pos.col == w)) = T
    generalize s.tokens.toList.reverse = B
    rw [List.length_append, List.drop_append, List.drop_of_length_le (by omega), Nat.add_sub_cancel_left, List.nil_append]
    cases (B.drop T.length).head? with
    | none => rfl
    | some k =>
      simp only [Option.map_some, Option.getD_some, List.getLast?_append]
      cases T.getLast? with
      | some t => rfl
      | none =>
        cases hA : l.reverse.getLast? with
        | none => rfl
        | some t =>
          have ht := (hl t (by simpa using List.mem_of_getLast? hA)).2.2.2
          by_cases hc : charAt i k.pos.offset = some '?'
          · have : t.pos.offset ≠ k.pos.offset := fun h => ht (h ▸ hc)
            simp [hc, this]
          · simp [hc]
  refine ⟨hk, ?_⟩
  simp only [explicitOpen, hk, hw, List.any_append]
  have : (l.reverse.any fun t => t.val == .value && t.pos.col == w) = false := by
    rw [List.any_eq_false]; intro t ht; simp [(hl t (by simpa using ht)).2.1]
  rw [this, Bool.false_or]

lemma levels_append {i : String} {s s' : ScannerState} {l : List PT} (h : s'.tokens.toList = s.tokens.toList ++ l)
    (hi : s'.indents = s.indents) (hl : Marks i l) : levelsOf s' = levelsOf s := by
  have h' : s'.tokens = s.tokens ++ l.toArray := by apply Array.toList_inj.1; simp [h]
  refine StreamBridge.levelsOf_of_frames hi fun e _ => ?_
  rw [h']; clear h h'
  generalize s.tokens = ts
  induction l generalizing ts with
  | nil => simp
  | cons t l ih =>
    rw [List.toArray_cons, ← Array.append_assoc, ← Array.push_eq_append, ih (fun u hu => hl u (by simp [hu]))]
    have ht := hl t (by simp)
    exact StreamBridge.frameOf_push_plain e ⟨ht.2.2.1, ht.1, ht.2.1⟩

/-- A token that opens and closes no flow collection. -/
def noBracket (t : PT) : Bool := !L4YAML.Proofs.FlowReplay.isBracket t.val

lemma outer_snoc {t : PT} (ht : noBracket t = true) : ∀ (l : List PT) (d : Nat) (acc : List PT),
    flowStart.outer (l ++ [t]) d (if acc = [] then [] else acc ++ [t]) =
      if flowStart.outer l d acc = [] then [] else flowStart.outer l d acc ++ [t]
  | [], d, acc => by
    cases hv : t.val <;> simp [noBracket, L4YAML.Proofs.FlowReplay.isBracket, hv] at ht <;>
      by_cases ha : acc = [] <;> simp [flowStart.outer, hv, ha]
  | u :: l, d, acc => by
    have ih := outer_snoc ht l
    cases hv : u.val <;> simp only [List.cons_append, flowStart.outer, hv]
    case flowSequenceStart | flowMappingStart =>
      cases d with
      | zero => simpa using ih 1 (u :: l)
      | succ d => simpa using ih (d + 2) acc
    all_goals exact ih _ acc

lemma outer_ne : ∀ (l : List PT) (d : Nat) (acc : List PT), acc ≠ [] → flowStart.outer l d acc ≠ []
  | [], _, _, h => by simpa [flowStart.outer] using h
  | u :: l, d, acc, h => by
    cases hv : u.val <;> simp only [flowStart.outer, hv]
    case flowSequenceStart | flowMappingStart => exact outer_ne l _ _ (by split <;> simp_all)
    all_goals exact outer_ne l _ _ h

/-- Inside flow an opener stands among the real tokens. -/
lemma outer_of_stack : ∀ l : List PT, flowStart.outer (l.filter isReal) 0 [] = [] →
    l.foldl (fun st t => L4YAML.Proofs.FlowReplay.flowStep st t.val) [] = []
  | [], _ => rfl
  | u :: l, h => by
    have ih := outer_of_stack l
    cases hv : u.val <;>
      simp only [List.filter_cons, isReal, hv, List.foldl_cons, L4YAML.Proofs.FlowReplay.flowStep] at h ⊢
    case placeholder | blockEnd => exact ih (by simpa [isReal] using h)
    case flowSequenceStart | flowMappingStart =>
      refine absurd ?_ (outer_ne (l.filter isReal) 1 (u :: l.filter isReal) (by simp))
      simpa [flowStart.outer, hv, isReal] using h
    all_goals exact ih (by simpa [flowStart.outer, hv, isReal] using h)

lemma flowStart_append {s s' : ScannerState} {t : PT} (h : realToks s' = t :: realToks s) (ht : noBracket t = true)
    (hs : flowStart.outer (realToks s).reverse 0 [] ≠ []) : flowStart s' = flowStart s := by
  have ho := outer_snoc ht (realToks s).reverse 0 []
  rw [ite_eq_left rfl, ite_eq_right hs] at ho
  unfold flowStart
  simp only [h, List.reverse_cons, ho]
  generalize hF : flowStart.outer (realToks s).reverse 0 [] = F at hs ⊢
  obtain ⟨x, F, rfl⟩ := List.exists_cons_of_ne_nil hs
  have hn : ((realToks s).reverse ++ [t]).length - (x :: F ++ [t]).length = (realToks s).reverse.length - (x :: F).length := by
    simp
  rw [hn, List.take_append_of_le_length (by omega)]
  rfl

/-! ## The step -/

/-- A step whose arm is the flow entry's stands at a `,` inside flow. -/
lemma flowEntry_at {s p s' : ScannerState} {c : Char} (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : scanFlowEntry (adOf p) = .ok s') :
    c = ',' ∧ p.inFlow = true := by
  have hl : ∀ {l : List YamlToken} {v}, L4YAML.Proofs.DirectiveRuns.vals s' = l ++ [v] → v = .flowEntry := by
    intro l v hv
    rw [L4YAML.Proofs.BlockBalance.scanFlowEntry_vals _ _ ha] at hv
    exact (List.append_inj' hv rfl).2 |> fun h => by simpa using h.symm
  have em : ∀ (t : ScannerState) v, s'.tokens = (t.emit v).tokens → v = .flowEntry := fun t v h =>
    hl (l := L4YAML.Proofs.DirectiveRuns.vals t) (by rw [L4YAML.Proofs.DirectiveRuns.vals, h]; exact L4YAML.Proofs.DirectiveRuns.vals_emit _ _)
  obtain ⟨p', c', hpre', harm⟩ := L4YAML.Tests.Guards.PositionalStepProofs.step_arms h
  rw [hpre] at hpre'; cases hpre'
  rcases harm with hs | hf | hb | ⟨-, hc⟩
  · rcases L4YAML.Tests.Guards.PositionalStepProofs.structural_elim hs with h1 | h1 | h1
    · have := em (unwindIndents p (-1)) .documentStart (by
        rw [h1.2.2]; simp [scanDocumentStart, L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_tokens, ScannerState.emit]; rfl)
      cases this
    · have := hl (l := (unwindIndents p (-1)).tokens.toList.map (·.val)) (v := .documentEnd)
        (by simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, L4YAML.Proofs.IndentReplay.scanDocumentEnd_tokens p s' h1])
      cases this
    · have hv := L4YAML.Proofs.BlockBalance.scanFlowEntry_vals _ _ ha
      have hv' : L4YAML.Proofs.DirectiveRuns.vals s' = L4YAML.Proofs.DirectiveRuns.vals p ++ [.flowEntry] := by
        rw [hv]; unfold adOf; split <;> rfl
      rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' h1).1 with hd | ⟨d, hd, hd'⟩
      · rw [hd] at hv'; simpa using congrArg List.length hv'
      · rw [hl hd] at hd'; cases hd'
  · have hq : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
    have h5 : s' = scanFlowSequenceStart (adOf p) ∨ s' = scanFlowSequenceEnd (adOf p) ∨ s' = scanFlowMappingStart (adOf p) ∨
        s' = scanFlowMappingEnd (adOf p) ∨ (c = ',' ∧ (adOf p).flowLevel ≠ 0) := by
      unfold scanNextToken_dispatchFlowIndicators at hf
      replace hf := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hf
      simp only [bind, Except.bind, pure, Except.pure] at hf
      repeat' split at hf
      all_goals first
        | (simp at hf; done)
        | (simp only [Except.ok.injEq, Option.some.injEq] at hf; subst hf; simp; done)
        | (rename_i hc hz _ _ _; exact .inr (.inr (.inr (.inr ⟨by simpa using hc, by simpa using hz⟩))))
    rcases h5 with h1 | h1 | h1 | h1 | ⟨h1, h2⟩
    · cases hl (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceStart_vals (adOf p))
    · cases hl (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals (adOf p))
    · cases hl (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingStart_vals (adOf p))
    · cases hl (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals (adOf p))
    · exact ⟨h1, by rw [← hq]; simpa [ScannerState.inFlow, Nat.pos_iff_ne_zero] using h2⟩
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
    · cases em _ _ (L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ h1.2)
    · cases em _ _ (L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ h1.2)
    · cases hl (L4YAML.Proofs.DirectiveRuns.scanValue_vals _ _ h1.2)
  · obtain ⟨t, ht, h⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hc
    cases em (adOf p) t h
    simp [YamlToken.isNodeBody, YamlToken.isNodeProperty] at ht

lemma scanFlowEntry_shape {q s' : ScannerState} (h : scanFlowEntry q = .ok s') :
    s' = { (q.emit .flowEntry).advance with
      simpleKeyAllowed := true, explicitKeyLine := none, simpleKey := { possible := false } } := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  split at h
  · split at h
    · exact absurd h (by simp)
    · exact (Except.ok.inj h).symm
  · exact (Except.ok.inj h).symm

lemma tails_congr {i : String} {s s' : ScannerState} (h : ∀ w, explicitOpen i s' w = explicitOpen i s w) :
    ∀ ls, Tails i s' ls = Tails i s ls
  | [] => rfl
  | e :: r => by simp only [Tails, LevelTail, h, tails_congr h r]

/-- Preprocessing inside flow appends placeholders at the cursor it lands on. -/
lemma toks_preprocess_flow {s p : ScannerState} {c : Char} (hf : 0 < s.flowLevel)
    (h : scanNextToken_preprocess s = .ok (some (p, c))) : ∃ l : List PT, p.tokens.toList = s.tokens.toList ++ l ∧
      ∀ t ∈ l, t.val = .placeholder ∧ t.pos.offset = p.offset := by
  obtain ⟨k, hk, rfl⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hf h
  have ht := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s k hk
  have ho : (saveSimpleKey k).offset = k.offset := by
    unfold saveSimpleKey; split
    · rfl
    · split <;> rfl
  rcases L4YAML.Proofs.StreamAccum.saveSimpleKey_cases k with ⟨e, -⟩ | ⟨e, -⟩
  · exact ⟨[], by simp [e, ht], by simp⟩
  · exact ⟨[⟨k.currentPos, .placeholder, k.currentPos⟩, ⟨k.currentPos, .placeholder, k.currentPos⟩],
      by simp [e, ht], by simp; rfl⟩

/-- **The cursor behind a `,`**, off the cursor in front of it. -/
lemma cursor_flowEntry {i : String} {s p s' : ScannerState} {c : Char} (path : ScanPrefix i s) (hO : Owed i s)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : scanFlowEntry (adOf p) = .ok s') : Cursor i s' := by
  obtain ⟨rfl, hin⟩ := flowEntry_at h hpre ha
  have hlv := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre
  have hf : 0 < s.flowLevel := by rw [← hlv]; simpa [ScannerState.inFlow] using hin
  have hs := scanFlowEntry_shape ha
  have had : (adOf p).tokens = p.tokens ∧ (adOf p).offset = p.offset ∧ (adOf p).flowLevel = p.flowLevel ∧
      (adOf p).indents = p.indents ∧ (adOf p).flowStack = p.flowStack ∧ (adOf p).currentPos = p.currentPos := by
    unfold adOf; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  -- the surface: the `,` where the separations end
  obtain ⟨sp, hc⟩ := StreamBridge.corr_of_prefix path
  obtain ⟨sq, hcq, hsk⟩ := land_skip hc hpre
  have hpi : p.input = i := (L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)
  have hpk := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hpre
  rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcq] at hpk
  obtain ⟨cs, col⟩ := sq
  obtain ⟨r, rfl⟩ : ∃ r, cs = ',' :: r := by
    cases cs with
    | nil => cases hpk
    | cons x r => exact ⟨r, by simpa using hpk⟩
  rw [skipSep_stop (s := ⟨',' :: r, col⟩) (by simp [SepStop])] at hsk
  have hch : charAt i p.offset ≠ some '?' := by
    have h3 : charAt i p.offset = (surf i p).chars.head? := rfl
    rw [h3, surf_of_corr hpi hcq]; simp
  have hcr : ScannerSurfCorr s' ⟨r, col + 1⟩ := by
    have hlt : p.offset < p.inputEnd := by
      rcases Nat.lt_or_ge p.offset p.inputEnd with h | h
      · exact h
      · have := L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcq
        simp [ScannerState.peek?, Nat.not_lt.2 h] at this
    have hcq' : ScannerSurfCorr ((adOf p).emit .flowEntry) ⟨',' :: r, ((adOf p).emit .flowEntry).col⟩ := by
      have : ScannerSurfCorr ((adOf p).emit .flowEntry) ⟨',' :: r, col⟩ :=
        L4YAML.Proofs.StructureCoupling.corr_of_emit _ (by unfold adOf; split <;> exact ⟨hcq.1, hcq.2, hcq.3, hcq.4, hcq.5, hcq.6⟩)
      exact this.col_eq ▸ this
    have := L4YAML.Proofs.CouplingBridge.advance_non_newline_corr _ _ _ hcq'
      (by unfold adOf; split <;> exact hlt) (by decide) (by decide)
    have hcol : ((adOf p).emit .flowEntry).col = col := by
      rw [show ((adOf p).emit .flowEntry).col = p.col by unfold adOf; split <;> rfl]; exact hcq.col_eq.symm
    rw [hcol] at this; rw [hs]; exact ⟨this.1, this.2, this.3, this.4, this.5, this.6⟩
  -- the tokens: placeholders and the `,`
  obtain ⟨l, hl, hl'⟩ := toks_preprocess_flow hf hpre
  have ht : s'.tokens.toList = s.tokens.toList ++ (l ++ [⟨p.currentPos, .flowEntry, p.currentPos⟩]) := by
    rw [hs]; simp [L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit, had, hl]
  have hM : Marks i (l ++ [⟨p.currentPos, .flowEntry, p.currentPos⟩]) := by
    intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨h1, h2⟩ := hl' t ht
      rw [h1, h2]; exact ⟨by decide, by decide, by decide, hch⟩
    · obtain rfl := List.mem_singleton.1 ht
      exact ⟨by simp, by simp, by simp, hch⟩
  have hr : realToks s' = ⟨p.currentPos, .flowEntry, p.currentPos⟩ :: realToks s := by
    have : l.reverse.filter isReal = [] := by
      rw [List.filter_eq_nil_iff]; intro t ht; rw [isReal, (hl' t (by simpa using ht)).1]; decide
    simp only [realToks, ht, List.reverse_append, List.filter_append, this, List.reverse_singleton]
    rfl
  have hind : s'.indents = s.indents :=
    (L4YAML.Proofs.FlowIndentStable.scanFlowEntry_preserves_indents ha).trans
      (had.2.2.2.1.trans (L4YAML.Proofs.FlowIndentStable.preprocess_indents_of_inFlow (by simpa [ScannerState.inFlow] using hf) hpre))
  have hst : s'.flowStack = s.flowStack :=
    (L4YAML.Proofs.ScannerFlowStack.scanFlowEntry_preserves_flowStack _ _ ha).trans
      (had.2.2.2.2.1.trans (L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hpre))
  have hfl : s'.flowLevel ≠ 0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ ha, had.2.2.1, hlv]; omega
  have hls := levels_append ht hind hM
  have htw : topWidth s' = topWidth s := by simp only [topWidth, hls]
  have hfs : flowStart s' = flowStart s := flowStart_append hr rfl fun h0 => by
    have h1 := outer_of_stack s.tokens.toList (by simpa [realToks, List.filter_reverse] using h0)
    have h2 := hO.flow.1
    rw [L4YAML.Proofs.FlowReplay.flowReplay, ← Array.foldl_toList, h1] at h2
    have h3 := hO.flow.2
    have : s.flowStack.size = 0 := by simpa using congrArg List.length h2
    omega
  -- the relation
  obtain ⟨fin, ev, hC, hfin⟩ := hO.here
  rw [surf_of_corr (input_of_prefix path) hc] at hC
  cases hC; rename_i m e₁ e₂ hH hT
  have hlast : (realToks s').head?.map (·.val) = some .flowEntry := by rw [hr]; rfl
  have hH' : ∃ e, OwedStatement.Head i s' ⟨r, col + 1⟩ m e := by
    simp only [OwedStatement.Head, Nat.pos_iff_ne_zero.1 hf, hfl, ↓reduceIte, FlowHead, hls, htw, hst, hfs] at hH ⊢
    cases hH with
    | left _ _ _ hH =>
      cases hH; rename_i hI hE
      exact ⟨_, .left _ _ _ (.mk _ _ _ _ _ (flowInner_comma hsk hlast hI).choose_spec hE)⟩
    | right _ _ _ hH =>
      cases hH; rename_i hI hE
      exact ⟨_, .right _ _ _ (.mk _ _ _ _ _ (flowInner_comma hsk hlast hI).choose_spec hE)⟩
  obtain ⟨e, hH'⟩ := hH'
  refine ⟨fin, e ++ e₂, ?_, hfin⟩
  rw [surf_of_corr (input_of_prefix (.step path h)) hcr, hls, tails_congr fun w => (explicit_append ht hM w).2]
  exact .mk _ _ _ _ _ hH' hT

end L4YAML.Tests.Guards.OwedHere
