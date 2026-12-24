/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Scanner.CursorReplay
public import L4YAML.Proofs.Scanner.IndentReplay

@[expose] public section Blanket

/-! # Three facts of a scanner step outside flow (item 906)

Statements over the scanner state alone, along `ScanPrefix`; no grammar-side term.

* (a) `Behind`: behind a last token that is an indicator, a marker or a flow opener, the cursor is the token's
  position plus its width, in bytes, on its line.  `AtIndent`: outside flow a last `-` or `?` stands at the top
  indentation level's column, a last `:` at or right of it, and a simple key is allowed.  `ColonAtIndent`: a
  last `:` right of that column closes an implicit key at that column.
* (b) `LevelsPre`: preprocessing cuts `levelsOf` to the levels no wider than the column it lands on, outside
  flow, and keeps it inside; a content token keeps it.
* (c) `KeySaved`: where a simple key is allowed, the state behind an alias holds one at the alias's column on
  its line.

Adversarial grid: `P906` in `Tests/AdversarialInstantiation.lean`. -/

namespace L4YAML.Proofs.StepFacts

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-! ### The statements -/

/-- The width in bytes of an indicator, a marker or a flow opener. -/
def indicator : YamlToken → Option Nat
  | .value | .blockEntry | .key | .flowEntry | .flowSequenceStart | .flowMappingStart => some 1
  | .documentStart | .documentEnd => some 3
  | _ => none

/-- (a) The cursor behind a last indicator: its position plus its width. -/
def Behind (s : ScannerState) : Prop :=
  ∀ v ∈ s.tokens.back?, ∀ wd ∈ indicator v.val,
    s.offset = v.pos.offset + wd ∧ s.line = v.pos.line ∧ s.col = v.pos.col + wd

/-- A block indicator. -/
def blockInd : YamlToken → Bool
  | .blockEntry | .key | .value => true
  | _ => false

/-- (a) Outside flow, a last block indicator against the top indentation level: `-` and `?` at its column, `:`
at or right of it; a simple key is allowed behind it. -/
def AtIndent (s : ScannerState) : Prop :=
  s.flowLevel = 0 → ∀ v ∈ s.tokens.back?, blockInd v.val = true →
    s.simpleKeyAllowed = true ∧ s.currentIndent ≤ (v.pos.col : Int) ∧
      (v.val ≠ .value → (v.pos.col : Int) = s.currentIndent)

/-- The last `.key` at column `w` starts the token behind it: an implicit key's. -/
def implicitKeyAt (toks : List (Positioned YamlToken)) (w : Nat) : Bool :=
  let rev := toks.reverse
  let after := rev.takeWhile fun t => !(t.val == .key && t.pos.col == w)
  ((rev.drop after.length).head?.map fun k =>
    (after.getLast?.map (·.pos.offset == k.pos.offset)).getD false).getD false

/-- (a) Outside flow, a last `:` right of the top level's column closes an implicit key at that column. -/
def ColonAtIndent (s : ScannerState) : Prop :=
  s.flowLevel = 0 → ∀ v ∈ s.tokens.back?, v.val = .value →
    (v.pos.col : Int) = s.currentIndent ∨ implicitKeyAt s.tokens.toList s.currentIndent.toNat = true

/-- The levels no wider than column `k` on top. -/
def cutLevels (k : Nat) (l : List FrameLevel) : List FrameLevel := l.dropWhile fun x => decide (k < x.width)

/-- (b) The levels behind preprocessing `s` to `p`. -/
def LevelsPre (s p : ScannerState) : Prop :=
  levelsOf p = if s.flowLevel = 0 then cutLevels p.col (levelsOf s) else levelsOf s

/-- (c) A simple key is saved at the column of `p`, on the line of `s'`. -/
def KeySaved (p s' : ScannerState) : Prop :=
  s'.simpleKey.possible = true ∧ s'.simpleKey.pos.line = s'.line ∧ s'.simpleKey.pos.col = p.col

instance (s : ScannerState) : Decidable (Behind s) := by unfold Behind; infer_instance
instance (s : ScannerState) : Decidable (AtIndent s) := by unfold AtIndent; infer_instance
instance (s : ScannerState) : Decidable (ColonAtIndent s) := by unfold ColonAtIndent; infer_instance
instance (s p : ScannerState) : Decidable (LevelsPre s p) := by unfold LevelsPre; infer_instance
instance (p s' : ScannerState) : Decidable (KeySaved p s') := by unfold KeySaved; infer_instance

end L4YAML.Proofs.StepFacts

end Blanket
