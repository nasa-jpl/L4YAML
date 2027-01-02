module

public import Tests.AdversarialInstantiation.AheadRestCheck
import all Tests.AdversarialInstantiation.AheadRestCheck
public meta import Tests.AdversarialInstantiation.AheadRestCheck
public import L4YAML.Proofs.Serialization.TraceOf.ContentTransports

/-!
# The dash after the tag of an empty key’s value

The scanner reaches a sequence entry after the tag. The current residual asks
for a contradiction there, even on this accepted document. No census moves.
-/

namespace Tests.AdversarialInstantiation.IndicatorRestWitness
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover
open Tests.AdversarialInstantiation.P961

def input : String := ": !\n-"
def accepted : Bool := match parseYaml input with | .ok _ => true | _ => false
lemma accepted_true : accepted = true := by native_decide
lemma parses : ∃ docs, parseYaml input = .ok docs := by
  have h := accepted_true
  unfold accepted at h
  cases e : parseYaml input with
  | error err => simp [e] at h
  | ok docs => exact ⟨docs, rfl⟩

lemma kind (n : Nat) (hs : stepOk input n = true) (hp : preOk input n = true)
    (hf : flowNo input n = true) (hm : noMarker input n = true) (hd : (pre input n).2 ≠ '%') :
    BlockGate (pre input n).1 (pre input n).2 ∧
      (IndicatorStep (pre input n).1 (stateAt input (n+1)) (pre input n).2 ∨
        (scanNextToken_dispatchBlockIndicators (adOf (pre input n).1) (pre input n).2 = .ok none ∧
          ContentStep (pre input n).1 (stateAt input (n+1)) (pre input n).2)) := by
  obtain ⟨p,c,hpre,h⟩ := step_kind (step_eq input n hs)
  obtain ⟨rfl, rfl⟩ := pre_inj hp hpre
  rcases h with ⟨hc,-⟩ | hm' | ⟨-,hf'⟩ | ⟨hg,hi⟩ | ⟨hg,hb,hc⟩
  · exact (hd hc).elim
  · unfold noMarker at hm
    rcases hm' with ⟨h,-⟩ | ⟨h,-⟩ <;> simp [h] at hm
  · unfold flowNo at hf
    rw [hf'] at hf
    cases hf
  · exact ⟨hg,.inl hi⟩
  · exact ⟨hg,.inr ⟨hb,hc⟩⟩

lemma indicator (n : Nat) (hs : stepOk input n = true) (hp : preOk input n = true)
    (hf : flowNo input n = true) (hm : noMarker input n = true) (hd : (pre input n).2 ≠ '%')
    (hb : blockNone input n = false) :
    BlockGate (pre input n).1 (pre input n).2 ∧ IndicatorStep (pre input n).1 (stateAt input (n+1)) (pre input n).2 := by
  obtain ⟨hg,hi | ⟨he,_⟩⟩ := kind n hs hp hf hm hd
  · exact ⟨hg,hi⟩
  · unfold blockNone at hb
    rw [he] at hb
    cases hb

lemma content (n : Nat) (hs : stepOk input n = true) (hp : preOk input n = true)
    (hf : flowNo input n = true) (hm : noMarker input n = true) (hd : (pre input n).2 ≠ '%')
    (hb : blockNone input n = true) :
    BlockGate (pre input n).1 (pre input n).2 ∧
    scanNextToken_dispatchBlockIndicators (adOf (pre input n).1) (pre input n).2 = .ok none ∧
    ContentStep (pre input n).1 (stateAt input (n+1)) (pre input n).2 := by
  obtain ⟨hg,hi | he⟩ := kind n hs hp hf hm hd
  · unfold blockNone at hb
    rw [hi.2] at hb
    cases hb
  · exact ⟨hg,he⟩

lemma st0 : scanNextToken (stateAt input 0) = .ok (some (stateAt input 1)) := step_eq input 0 (by native_decide)
lemma st1 : scanNextToken (stateAt input 1) = .ok (some (stateAt input 2)) := step_eq input 1 (by native_decide)
lemma st2 : scanNextToken (stateAt input 2) = .ok (some (stateAt input 3)) := step_eq input 2 (by native_decide)
lemma p0 : scanNextToken_preprocess (stateAt input 0) = .ok (some ((pre input 0).1, ':')) := by
  have h := pre_eq input 0 (by native_decide)
  have he : (pre input 0).2 = ':' := by native_decide
  rw [← he]; exact h
lemma p1 : scanNextToken_preprocess (stateAt input 1) = .ok (some ((pre input 1).1, '!')) := by
  have h := pre_eq input 1 (by native_decide)
  have he : (pre input 1).2 = '!' := by native_decide
  rw [← he]; exact h
lemma p2 : scanNextToken_preprocess (stateAt input 2) = .ok (some ((pre input 2).1, '-')) := by
  have h := pre_eq input 2 (by native_decide)
  have he : (pre input 2).2 = '-' := by native_decide
  rw [← he]; exact h
lemma ind0 : IndicatorStep (pre input 0).1 (stateAt input 1) ':' := by
  have h := (indicator 0 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)).2
  rwa [show (pre input 0).2 = ':' by native_decide] at h
lemma ct1 : BlockGate (pre input 1).1 '!' ∧
    scanNextToken_dispatchBlockIndicators (adOf (pre input 1).1) '!' = .ok none ∧
    ContentStep (pre input 1).1 (stateAt input 2) '!' := by
  have h := content 1 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)
  rwa [show (pre input 1).2 = '!' by native_decide] at h
lemma ind2 : BlockGate (pre input 2).1 '-' ∧ IndicatorStep (pre input 2).1 (stateAt input 3) '-' := by
  have h := indicator 2 (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)
  rwa [show (pre input 2).2 = '-' by native_decide] at h
lemma zero0 : (stateAt input 0).flowLevel = 0 := by native_decide
lemma zero1 : (stateAt input 1).flowLevel = 0 := by native_decide
lemma zero2 : (stateAt input 2).flowLevel = 0 := by native_decide
lemma zero3 : (stateAt input 3).flowLevel = 0 := by native_decide
lemma prefix1 : ScanPrefix input (stateAt input 1) := .step .seed st0
lemma D0 : Depth0 ⟨input.toList, 0⟩ (stateAt input 0) := (scanSeed_depth0 input).2
lemma T0 : TFrames0 ⟨input.toList, 0⟩ (stateAt input 0) := scanSeed_frames0 input

lemma T1 : TFrames0 ⟨input.toList, 0⟩ (stateAt input 1) := by
  have b := D0.2.2
  have h := colonOpen_of_frames0 T0 zero0 b.akpi b.sound p0 ind0 (colonWalk_of_step b zero0 p0 ind0)
  have ha : TFrames0At ⟨input.toList,0⟩ (stateAt input 0) (stateAt input 1) := by
    rcases h with h | hr | hl
    · exact h
    · rcases hr with ⟨_,_,_,_,_,hoff,_⟩ | ⟨_,_,_,hc,_,_,hn⟩
      · exact (show ¬ 0 < (stateAt input 0).offset by native_decide) hoff |>.elim
      · exact (hn (by rw [hc.col_eq]; native_decide)).elim
    · exact ((show ¬ ((pre input 0).1.col : Int) ≤ (pre input 0).1.currentIndent by native_decide) hl).elim
  exact ha.back_step T0 st0 p0 (ind0.not_boundary p0)
lemma D1 : Depth0 ⟨input.toList,0⟩ (stateAt input 1) :=
  ⟨T1.depth0,D0.2.1.step st0 zero0 zero1 D0.2.2,D0.2.2.step st0⟩
lemma K1 : PropColonKey ⟨input.toList, 0⟩ (stateAt input 1) := by
  right
  intro p t hp _
  rw [p1] at hp
  simp at hp
lemma K2 : PropColonKey ⟨input.toList, 0⟩ (stateAt input 2) := by
  right
  intro p t hp _
  rw [p2] at hp
  simp at hp

def nodeLastB (s : ScannerState) : Bool :=
  match s.tokens.back? with
  | none => false
  | some t => t.val.isNodeBody || t.val == .flowSequenceEnd || t.val == .flowMappingEnd
lemma notNodeLast (s : ScannerState) (h : nodeLastB s = false) : ¬ NodeLast s := by
  rintro ⟨t,ht,hnode⟩
  unfold nodeLastB at h
  rw [ht] at h
  rcases hnode with he | he | he <;> simp [he] at h

lemma T2 : TFrames0 ⟨input.toList,0⟩ (stateAt input 2) := by
  have B : BaseStep input (stateAt input 1) (stateAt input 2) := ⟨st1,zero1,prefix1,D1,T1,K1⟩
  have h := ContentTransports.sideContentRest input _ _ _ _ B zero2 p1 ct1.1 ct1.2.1 ct1.2.2
    (notNodeLast _ (by native_decide))
  have ht := (contentOwed_of_frames0 T1 zero1 p1 ct1.2.2).resolve_right h
  exact ht.back_step T1 st1 p1 ct1.2.2.not_boundary
lemma D2 : Depth0 ⟨input.toList,0⟩ (stateAt input 2) :=
  ⟨T2.depth0,D1.2.1.step st1 zero1 zero2 D1.2.2,D1.2.2.step st1⟩
lemma B2 : BaseStep input (stateAt input 2) (stateAt input 3) :=
  ⟨st2,zero2,prefix1.step st1,D2,T2,K2⟩

def propLastB (s : ScannerState) : Bool :=
  match s.tokens.back? with | none => false | some t => t.val.isNodeProperty
lemma propLast2 : PropLast (stateAt input 2) := by
  have h : propLastB (stateAt input 2) = true := by native_decide
  unfold propLastB at h
  cases ht : (stateAt input 2).tokens.back? with
  | none => simp [ht] at h
  | some t => exact ⟨t,ht,by simpa [ht] using h⟩
lemma seqAt2 : SeqAt (stateAt input 2) (pre input 2).1 '-' := by
  refine ⟨rfl,by native_decide,[],?_⟩
  native_decide
lemma owed2 : IndicatorOwed ⟨input.toList,0⟩ (stateAt input 2) (pre input 2).1 '-' :=
  .inr ⟨by native_decide,.inr (.inr ⟨seqAt2,.inr (.inl propLast2)⟩)⟩

/-- An accepted input, actual reachable frames, and an inhabited owed branch:
the original refutation-only proposition is false on unchanged upstream. -/
lemma notSideIndicatorRest : ¬ SideIndicatorRest input := by
  intro h
  exact h _ _ _ _ B2 zero3 p2 ind2.1 ind2.2 (.inl rfl)
    (notNodeLast _ (by native_decide)) owed2

/-- The accepted document witnesses failure of the side, not failure of parsing. -/
example : ∃ docs, parseYaml input = .ok docs ∧ ¬ SideIndicatorRest input := by
  obtain ⟨docs, h⟩ := parses
  exact ⟨docs, h, notSideIndicatorRest⟩

end Tests.AdversarialInstantiation.IndicatorRestWitness
