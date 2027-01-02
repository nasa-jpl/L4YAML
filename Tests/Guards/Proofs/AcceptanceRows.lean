import Tests.Guards.Proofs.Section77
import Tests.Guards.Proofs.SuffixGapAudit

/-! Retire 7.1, 7.2 and 7.6 as acceptance evidence only.
Keep the library declarations, 7.3 and the separate scanner obligations.
This argument uses the current grammar. It must be revisited if scannerDrop goes. -/
open L4YAML L4YAML.Surface L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open Tests.Guards.SuffixGapAudit L4YAML.Tests.Guards.Section77

namespace Tests.Guards.AcceptanceRows

def Grammar (x : String) := ExactSurfaceLanguage x ∧ TraceWellFormed x
def Accepts (x : String) := ∃ ds, parseYaml x = .ok ds

/-- The premises may be replaced by any predicate, even universal success.
The middle conclusion spells out 7.2. -/
lemma free (P S : String → Prop) (x : String) :
    (P x → InYamlLanguage x) ∧
    (S x → ∃ q : SurfPos, SLYamlStream ⟨x.toList, 0⟩ q ∧ q.chars = []) ∧
    (S x → InYamlLanguage x) :=
  ⟨fun _ => inYamlLanguage_everything x, fun _ => inYamlLanguage_everything x,
    fun _ => inYamlLanguage_everything x⟩

/-- Behavioural equality under arbitrary suffixes. -/
def Same (obs : String → Prop) (x y : String) :=
  ∀ z : String, obs (x ++ z) ↔ obs (y ++ z)

/-- The old conclusion has one behavioural class. -/
lemma constant (x y : String) : Same InYamlLanguage x y :=
  fun _ => iff_of_true (inYamlLanguage_everything _) (inYamlLanguage_everything _)

/-- Adding the old observation to 7.7 cannot refine any class.
Conversely, every retained distinction has an acceptance witness. -/
lemma exactness (x y : String) :
    Same (fun s => Grammar s ∧ InYamlLanguage s) x y ↔ Same Accepts x y := by
  have eqv (s : String) : (Grammar s ∧ InYamlLanguage s) ↔ Accepts s :=
    (and_iff_left (inYamlLanguage_everything s)).trans (parse_iff_grammar s).symm
  exact ⟨fun h z => (eqv _).symm.trans ((h z).trans (eqv _)),
    fun h z => (eqv _).trans ((h z).trans (eqv _).symm)⟩

/-- Replacing the conclusion of a scanner row by the right side of 7.7
requires exactly the separate scanner-to-parser implication. -/
lemma scanner_boundary (S : String → Prop) :
    (∀ x, S x → Grammar x) ↔ (∀ x, S x → Accepts x) :=
  ⟨fun h x hs => (parse_iff_grammar x).mpr (h x hs),
   fun h x hs => (parse_iff_grammar x).mp (h x hs)⟩

/-- Unlike the old observation, the new one distinguishes two inputs
already at the empty suffix. No assumption about scanner success. -/
lemma strict : Grammar "a" ∧ ¬ Grammar "*x" := by
  have witness : (parseYaml "a").isOk = true ∧ (parseYaml "*x").isOk = false := by
    native_decide
  obtain ⟨ha, hb⟩ := witness
  refine ⟨(parse_iff_grammar _).mp ?_, ?_⟩
  · cases h : parseYaml "a" with
    | ok ds => exact ⟨ds, rfl⟩
    | error e => rw [h] at ha; contradiction
  · intro h
    obtain ⟨ds, hd⟩ := (parse_iff_grammar _).mpr h
    rw [hd] at hb
    contradiction

end Tests.Guards.AcceptanceRows
