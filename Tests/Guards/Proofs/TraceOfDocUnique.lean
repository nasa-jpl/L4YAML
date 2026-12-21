module

public import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc

/-! # The document step instantiated (Rule 2): `docDet` in front of `---`; `blockScalarStop_cut` and `skipSep_cut` at marker, CR, CR-LF,
explicit-digit and trailing-blank cuts; `LineAt` shown needed at `|⏎ a b`. -/

namespace L4YAML.Tests.Guards.TraceOfDocUnique

open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf

private abbrev at0 (x : String) : SurfPos := ⟨x.toList, 0⟩

/-- The scanner's stop of `x` at indentation `n`, and of `x` cut `t` characters from its end. -/
private def stops (n t : Nat) (x : String) : Option SurfPos × Option SurfPos :=
  (blockScalarStop n (at0 x), blockScalarStop n (cut t (at0 x)))

/-- The cut commutes with the stop: the conclusion of `blockScalarStop_cut`, computed. -/
private def commutes (n t : Nat) (x : String) : Bool :=
  match stops n t x with
  | (some p, some q) => q.chars == (cut t p).chars && q.col == p.col && t ≤ p.chars.length
  | _ => false

-- `---` and `...` behind the scalar, auto-detected and explicit indentation
example : commutes 0 3 "|\na\n---" = true := by decide
example : commutes 0 3 "|\n a\n..." = true := by decide
example : commutes 1 3 "|2\n  a\n---" = true := by decide
example : commutes 0 4 ">\na\n\n---\n" = true := by decide
-- a `CR` and a `CR ⏎` pair in front of the cut; a cut at the stop and behind it
example : commutes 0 3 "|\na\r---" = true := by decide
example : commutes 0 3 "|\na\r\n---" = true := by decide
example : commutes 1 2 "|\n a\n#\nb\n" = true := by decide
example : commutes 1 4 "|\n a\n#\nb\n" = true := by decide
-- the empty cut, the header alone, trailing blank lines
example : commutes 0 0 "|\na\n" = true := by decide
example : commutes 0 3 "|\n---" = true := by decide
example : commutes 1 3 "|\n a\n\n\n- b" = true := by decide

/-- Off a line start the stop moves: `LineAt` is needed.  `|⏎ a⏎ b`, cut inside the last line. -/
example : (stops 1 1 "|\n a\nb").1.map (·.chars.length) = some 1 ∧
    (stops 1 1 "|\n a\nb").2.map (·.chars.length) = some 0 := by decide

/-- `skipSep_cut` at a comment line in front of a marker. -/
example : skipSep (cut 3 (at0 " #c\n---")) = cut 3 (skipSep (at0 " #c\n---")) :=
  skipSep_cut (by decide)

/-- `docDet` at the empty document in front of `---`: any other bare document there is empty. -/
example {m : SurfPos} {ev : List Event} (h : TLBareDocument (at0 "---") m ev)
    (f : DocFollow (skipSep m)) : ev = [] :=
  (docDet (s₁ := at0 "---") (m₂ := at0 "---") rfl h
    (.mk _ _ _ (.emptyNode 0 .blockIn _ _ (.startOfLine _ _ (.nil _)))
      (fun _ _ _ hlt _ => by simp at hlt)) f
    (Or.inr ⟨rfl, .directivesEnd [] (by simp [isMarkerFollower])⟩)).2

end L4YAML.Tests.Guards.TraceOfDocUnique
