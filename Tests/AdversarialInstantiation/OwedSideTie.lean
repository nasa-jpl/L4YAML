import Tests.AdversarialInstantiation.OwedSideRows
import Tests.AdversarialInstantiation.StepsPrefix
import Tests.AdversarialInstantiation.PlainCorrectedTie
import Tests.Guards.Proofs.QuotedPropPrice
import Tests.Guards.Proofs.ScalarReadSkeleton
/-! Item 1021: what each column of `P1021R.sides` says of the constant its skeleton states.  `_iff`: the column is
the constant (or its conclusion) at the step, both ways.  `_of_rows`: the side follows from the column true at every
scan prefix it asks, so the reached states with a false column are the only ones that can refute it, and a
0-failure reading is that hypothesis on the population, not the side.  `_row`: the constant gives the column, so a
false column refutes the constant at that step and a true one shows nothing of the conjuncts left out.  The sides'
`Cursor i s` and membership hypotheses are not read: a false column is a refutation only where they hold. -/
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open L4YAML.Tests.Guards L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedAliasRest L4YAML.Tests.Guards.ScalarReadSkeleton
open Tests.AdversarialInstantiation.P1021R
namespace Tests.AdversarialInstantiation.P1021T
variable {i : String} {s s' p : ScannerState} {c : Char} {a : Arm}

/-- the instrument's states: every pair of `P930.steps` is a step from a scan prefix (item 1020) -/
lemma reached {x : ScannerState × ScannerState} (hx : x ∈ (P930.steps i).1) :
    ScanPrefix i x.1 ∧ scanNextToken x.1 = .ok (some x.2) := (P1020.steps_prefix i).1 x hx
lemma sel_of_at (h : a.At p c s') (ha : a = .anchor ∨ a = .alias ∨ a = .tag ∨ a = .blockScalar ∨ a = .doubleQuoted ∨
    a = .singleQuoted ∨ a = .plain) : sel a p c s' = true := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Arm.At] at h <;> simp [sel, h.2] <;> simp_all
lemma eqP_iff {a b : SurfPos} : eqP a b = true ↔ a = b := by cases a; cases b; simp [eqP]

lemma front_iff : frontB i s = true ↔ NodeWalkPrice.BareFront i s := by
  unfold frontB NodeWalkPrice.BareFront; exact decide_eq_true_iff
lemma behind_iff : P1021R.behindB s' = true ↔ PlainSides.Behind s' := by unfold P1021R.behindB PlainSides.Behind; exact decide_eq_true_iff
lemma cut_iff : cutB i s s' = true ↔ PlainSides.LevelsCut i s s' := by unfold cutB PlainSides.LevelsCut; exact decide_eq_true_iff
lemma kept_iff : keptB i s s' = true ↔ PlainSides.KeysKept i s s' := by unfold keptB PlainSides.KeysKept; exact decide_eq_true_iff
/-- `plain: KeySavedE` is item 1019's column and tie -/
lemma savedE_of_row (h : P1019R.savedB i s s' = true) : PlainSidesCorrected.KeySavedE i s s' := P1019T.keySavedE_of_row h
lemma surfBar_of_rows (h : ∀ i s p c, ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) →
    (c == '|' || c == '>') = true → surfBarB i s p = true) : SurfBar :=
  fun i s p c hs hp hc => eqP_iff.1 (h i s p c hs hp (by simpa using hc))
lemma stopBar_of_rows (h : ∀ i s s' p c, ScanPrefix i s → scanNextToken s = .ok (some s') →
    scanNextToken_preprocess s = .ok (some (p, c)) → sel .blockScalar p c s' = true → stopBarB i p s' = true) : StopBar :=
  fun i s s' p c hs hn hp ha => by
    have := h i s s' p c hs hn hp (sel_of_at ha (by simp))
    simp only [stopBarB, Option.any_eq_true, eqP_iff] at this
    obtain ⟨x, hx, rfl⟩ := this; exact hx
lemma indentBar_of_rows {d : Bool} (h : ∀ i s p c, ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) →
    indentAsk d s p = true → indentB s p = true) : IndentBar d :=
  fun i s p c hs hf hd hp h1 h2 h3 => of_decide_eq_true (h i s p c hs hp (decide_eq_true ⟨hf, hd, h1, h2, h3⟩))
lemma bareFacts_row (h : NodeWalkPrice.BareFacts a) (hs : ScanPrefix i s) (hf : s.flowLevel = 0)
    (he : (propsOf s).isEmpty = true) (hC : Cursor i s) (hn : scanNextToken s = .ok (some s'))
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') : bareFactsB i s s' = true := by
  obtain ⟨-, a1, a2, a3, -, a5, -⟩ := h i s s' p c hs hf he hC hn hp ha
  exact Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨a1, a2, a3⟩, decide_eq_true a5⟩
lemma quotedBehind_row (h : QuotedPropPrice.Behind i s s') : bareFactsB i s s' = true :=
  Bool.and_eq_true_iff.2 ⟨decide_eq_true ⟨h.1, h.2.1, h.2.2.1⟩, decide_eq_true h.2.2.2.2⟩
lemma quotedSaved_of_row (h : qSavedB i s s' = true) : QuotedPropPrice.KeySaved i s s' :=
  fun _ _ _ _ _ _ => of_decide_eq_true h
lemma propFront_of_rows (h : ∀ i s, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = false →
    propFrontB i s = true) : AliasPropFront := fun i s hs hf he => by
  have := h i s hs hf he; unfold propFrontB at this; unfold PropFront; exact of_decide_eq_true this
lemma propBehind_row (h : PropWalkPrice.PropBehind i s s') : propBehindB i s s' = true :=
  decide_eq_true ⟨h.flow, h.stack, h.props, fun hl => ⟨(h.run hl).1, by obtain ⟨t, ht⟩ := (h.run hl).2; simp [ht]⟩,
    h.explicitTop, h.cut, fun hf => ⟨(h.kept hf).1, (h.kept hf).2.1⟩, h.same⟩
lemma star_iff : starB i s' = true ↔ PropWalkPrice.nextChar (surf i s') ≠ some '*' := by
  unfold starB PropWalkPrice.nextChar; exact decide_eq_true_iff
lemma head_iff : headB i s = true ↔ ((P1021R.at_ i s).chars.head? = some '&' ∨ (P1021R.at_ i s).chars.head? = some '!') := by
  unfold headB; exact decide_eq_true_iff
/-- `alias: AliasPropAllowed` reads the conclusion `p.simpleKeyAllowed` itself -/
lemma flowFacts_row (h : FlowFacts i s s') : flowFactsB i s s' = true :=
  decide_eq_true ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩
lemma start_row (h : Field.start.Holds i s') : startB i s' = true :=
  decide_eq_true fun hp => by obtain ⟨s₀, h0, -⟩ := h hp; simp [h0]
end Tests.AdversarialInstantiation.P1021T
