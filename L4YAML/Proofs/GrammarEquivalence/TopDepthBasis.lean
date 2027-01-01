module
public import L4YAML.Proofs.Production.ScannerPlainScalarValid

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
namespace L4YAML.Tests.Guards.TopDepthBasis

/-- Cross-cut for Section 7.7: the scanner's allowed placeholder rewrites do
not change flow depth at any existing position. -/
def depthStep (d : Nat) (t : YamlToken) : Nat :=
  match t with
  | .flowSequenceStart | .flowMappingStart => d+1
  | .flowSequenceEnd | .flowMappingEnd => if d > 0 then d-1 else 0
  | _ => d

def DepthKept (old new : Array (Positioned YamlToken)) : Prop :=
  ∃ h : old.size ≤ new.size,
    ∀ j (hj : j < old.size) d, depthStep d (new[j]'(by omega)).val = depthStep d old[j].val

lemma depth_go_kept {old new : Array (Positioned YamlToken)} (hk : DepthKept old new)
    (pos target depth : Nat) (ht : target ≤ old.size) :
    flowNesting.go new pos target depth = flowNesting.go old pos target depth := by
  obtain ⟨hm,he⟩ := hk
  generalize hn : target-pos = n
  induction n generalizing pos depth with
  | zero =>
    rw [flowNesting_go_ge_target _ _ _ _ (by omega), flowNesting_go_ge_target _ _ _ _ (by omega)]
  | succ n ih =>
    have hpos : pos < target := by omega
    have hold : pos < old.size := by omega
    have hnew : pos < new.size := by omega
    rw [flowNesting_go_step new pos target depth hnew hpos,
       flowNesting_go_step old pos target depth hold hpos]
    change flowNesting.go new (pos+1) target (depthStep depth new[pos].val) =
      flowNesting.go old (pos+1) target (depthStep depth old[pos].val)
    rw [he pos hold]
    exact ih _ _ (by omega)

lemma depth_kept {old new : Array (Positioned YamlToken)} (hk : DepthKept old new)
    (i : Nat) (hi : i ≤ old.size) : flowNesting new i = flowNesting old i :=
  depth_go_kept hk 0 i 0 hi

lemma extend_depth {a b : Array (Positioned YamlToken)}
    (h : DepthKept a b) (i : Nat) (hi : a.size ≤ i)
    (hn : ∀ j, a.size ≤ j → j < i → (hj : j < b.size) →
      (b[j]'hj).val ≠ .flowSequenceStart ∧ (b[j]'hj).val ≠ .flowMappingStart ∧
      (b[j]'hj).val ≠ .flowSequenceEnd ∧ (b[j]'hj).val ≠ .flowMappingEnd) :
    flowNesting b i = flowNesting a a.size := by
  unfold flowNesting
  rw [flowNesting_go_split b 0 a.size i 0 (by omega) hi, depth_go_kept h 0 a.size 0 (by omega)]
  exact flowNesting_go_non_flow b a.size i _ hn

end L4YAML.Tests.Guards.TopDepthBasis
