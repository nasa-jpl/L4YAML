/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedHere
public import L4YAML.Proofs.Scanner.DirectiveReplay

/-!
# The prolog's reading (item 905)

While `allowDirectives` is up the scan has read, since the stream's start or the last `...`, comments and
directive lines only.  `Reading` says what a derivation of the input holds from there: with no directive
pending, a chain that may start with any document; with one pending, the rest of its directive run, then
`---` and the document.  Capstone 7.7, the `scans` leaves raised in the prolog (13; then 10, 37, 9, 38).
-/

@[expose] public section

namespace L4YAML.Tests.Guards.PrologReading
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf

/-- The rest of a directive run, `y` saying a `%YAML` was read: none further if so, at most one if not. -/
def RunRest (y : Bool) (x a : SurfPos) (e : List Event) : Prop :=
  TStar TLOtherDirective x a e ∨ (y = false ∧ TLDirectiveRun x a e)

/-- No directive pending: the text at the cursor, comments skipped, starts a chain to the input's end. -/
def Fresh (sp : SurfPos) : Prop :=
  ∃ m f ev, f.chars = [] ∧ Chain true m f ev ∧ skipSep sp = skipSep m

/-- A directive pending: comments skipped, the cursor stands at a line start, in front of the rest of the
run and its `---`. -/
def Pending (y : Bool) (sp : SurfPos) : Prop :=
  ∃ a b m f e₁ e₂ ev, (skipSep sp).col = 0 ∧ RunRest y (skipSep sp) a e₁ ∧ SCDirectivesEnd a b ∧
    TLExplicitBody b m e₂ ∧ Chain false m f ev ∧ f.chars = []

/-- The prolog's reading at a scanner state, on two of its flags and its cursor. -/
def Reading (s : ScannerState) (sp : SurfPos) : Prop :=
  (s.directivesPresent = false → s.seenYamlDirective = false ∧ Fresh sp) ∧
    (s.directivesPresent = true → Pending s.seenYamlDirective sp)

end L4YAML.Tests.Guards.PrologReading
