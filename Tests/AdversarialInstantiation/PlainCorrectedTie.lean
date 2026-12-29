import Tests.AdversarialInstantiation.PlainCorrectedRows
import Tests.Guards.Proofs.PlainSidesCorrected
/-! Item 1019: the one direction in which a row of `P1019R.stepRow` gives the stated constant without the grammar's
mirror being complete.  Where the row's conclusion is true at a step, `KeySaved` holds there, and so `KeySavedE`.
The other direction (a row reading false gives the statement false) needs every reading of `TImplicitKey` to be
among the mirror's, which nothing proves. -/
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainSidesCorrected
namespace Tests.AdversarialInstantiation.P1019T
lemma keySaved_of_row {i : String} {s s' : ScannerState} (h : P1019R.savedB i s s' = true) : KeySaved i s s' :=
  fun _ _ _ _ _ _ => by simpa [P1019R.savedB] using h
lemma keySavedE_of_row {i : String} {s s' : ScannerState} (h : P1019R.savedB i s s' = true) : KeySavedE i s s' :=
  keySavedE_of (keySaved_of_row h)
#print axioms keySavedE_of_row
end Tests.AdversarialInstantiation.P1019T
