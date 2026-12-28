module

public import Tests.AdversarialInstantiation.CloseKeyCandidate
public meta import Tests.AdversarialInstantiation.CloseKeyCandidate
import all Tests.AdversarialInstantiation.CloseKeyCandidate

/-!
# Item 1002: what the open of a flow key carries at `- &x b: &y⏎  &x !t [c]: d`

A measurement at input 1 of item 994.  The open's own state (7) holds the frames and `PropColonKey`;
the close needs `PropKey` there, which the frames give at the run's front (state 5) only.
-/

open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover

namespace Tests.AdversarialInstantiation.P994

open P961 L4YAML.Proofs.Serialization

/-- `keyEntryStay_of_frames0` does not apply at the open's park: no mapping level stands at the
open's column, so the frames there give no key's entry. -/
lemma in1_noTop7 :
    ¬ ∃ kq ks, levelsOf (pre in1 7).1 = kq ++ FrameLevel.map (pre in1 7).1.col :: ks := by
  rintro ⟨kq, ks, h⟩
  have hm : FrameLevel.map (pre in1 7).1.col ∈ levelsOf (pre in1 7).1 := by rw [h]; simp
  exact absurd hm (by native_decide)

/-- The key's entry at the open's park is false: the key is saved at the run's front, not there. -/
lemma in1_noEntry7 (ks : List FrameLevel) :
    ¬ KeyEntry ⟨in1.toList, 0⟩ (stateAt in1 7) (pre in1 7).1 ks := by
  rintro ⟨_, _, _, _, _, _, _, hcol, _⟩
  exact absurd hcol (by native_decide)

/-- Both facts behind the close, off the frames at the run's front. -/
lemma in1_close_of_frames5 (hT : TFrames0 ⟨in1.toList, 0⟩ (stateAt in1 5)) :
    TKeyStay0 false ⟨in1.toList, 0⟩ (stateAt in1 10) ∧ Depth0 ⟨in1.toList, 0⟩ (stateAt in1 10) :=
  in1_close_of_propKey7 (in1_propKey7_of_frames5 hT)

#print axioms in1_noTop7
#print axioms in1_noEntry7
#print axioms in1_close_of_frames5

end Tests.AdversarialInstantiation.P994
