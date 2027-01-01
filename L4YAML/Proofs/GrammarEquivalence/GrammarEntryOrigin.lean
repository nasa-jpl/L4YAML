module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockOwnerLicense

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense
namespace L4YAML.Tests.Guards.GrammarEntryOrigin

/-- Only these three genuine producers grant a same-line compact collection.
An implicit value, a property run and a document marker do not. -/
inductive CompactOwner : Owner → Prop where
  | sequence (q : SurfPos) : CompactOwner (.sequence q)
  | explicitKey (q : SurfPos) : CompactOwner (.explicitKey q)
  | explicitValue (q : SurfPos) : CompactOwner (.explicitValue q)

/-- The exact source positions that an owner grant refers to are suffixes
of the original input. This is the source half of the native owner warrant. -/
def OwnerInput (i : String) : Owner → Prop
  | .root q | .sequence q | .explicitKey q | .explicitValue q | .emptyValue q =>
      q.chars <:+ i.toList
  | .implicitValue k c => k.chars <:+ i.toList ∧ c.chars <:+ i.toList

def SourceEnv (i : String) (A : Warrant) : Prop := ∀ o, A o → OwnerInput i o

lemma SourceEnv.add {i : String} {A : Warrant} {o : Owner}
    (h : SourceEnv i A) (ho : OwnerInput i o) : SourceEnv i (add A o) := by
  intro p hp
  rcases hp with hp|rfl
  · exact h p hp
  · exact ho
lemma SourceEnv.release {i : String} {A B : Warrant}
    (h : SourceEnv i A) (ha : ∀ o, B o → A o) : SourceEnv i B := fun o ho => h o (ha o ho)

/-- The source indentation before an entry is either physical line indentation,
or a literal space run after its precise compact producer. The atom begins at
the start of that indentation run, not just at its indicator. -/
inductive EntryOrigin (A : Warrant) : SurfPos → SurfPos → Prop where
  | line {a q : SurfPos} {n : Nat} : AtLine a → SIndent n a q → EntryOrigin A a q
  | compact {o : Owner} {a q : SurfPos} {n : Nat} :
      A o → OwnerStart o a → CompactOwner o → SIndent n a q → EntryOrigin A a q

lemma EntryOrigin.suffix {A : Warrant} {a q : SurfPos} (h : EntryOrigin A a q) :
    q.chars <:+ a.chars := by
  cases h with
  | line _ hi => exact sIndent_suffix hi
  | compact _ _ _ hi => exact sIndent_suffix hi

lemma EntryOrigin.skip {A : Warrant} {a q : SurfPos} (h : EntryOrigin A a q) :
    skipSep a=skipSep q := by
  cases h with
  | line _ hi => exact sindent_skip hi
  | compact _ _ _ hi => exact sindent_skip hi

end L4YAML.Tests.Guards.GrammarEntryOrigin
