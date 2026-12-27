module

public import Tests.AdversarialInstantiation.DoubleQuotedBareRows
public meta import Tests.AdversarialInstantiation.DoubleQuotedBareRows

/-!
# Item 958 — `alias_added`, `star_no_directive`, `alias_allowed` over the leading character: rows

Rows only.  Three statements of `Tests/Guards/Proofs/OwedAliasStep.lean` are stated at a `*`; item 956 copied them at
a `"`.  Stated once over the character `c` the step's preprocessing stops at, each takes as a hypothesis what the
character gave it:

* **added**: the step pushes one token at the cursor behind preprocessing (`push`); then the tokens it adds to the
  state in front are block ends and placeholders, then that token, none in front of the cursor.
* **no directive**: `c` is not `%` and the last token behind is no document marker (`plainLast`); then no directive
  is pending at the preprocessed state.
* **allowed**: outside flow, no property in front, the cursor twin in front, no directive pending, and the content
  starts a node that is not a property (`cpB`, `CP`'s text); then a simple key is allowed at the preprocessed state.

Each row counts, per leading character, the steps at which the hypothesis holds and those at which the conclusion
then fails, and the steps at which the conclusion fails with the hypothesis dropped.  `Cursor` is read by
`P868B.cursorB`: a search, not proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P958
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P953 (front)

/-- **added**'s conclusion -/
def addedOk (s s' : ScannerState) : Bool :=
  let a := s.tokens.toList
  let n := s'.tokens.toList.drop a.length
  s'.tokens.toList.take a.length == a && !n.isEmpty &&
    n.dropLast.all (fun t => t.val == .blockEnd || t.val == .placeholder) &&
    n.all fun t => decide (s.offset ≤ t.pos.offset)

/-- **added**'s hypothesis: one token pushed at the cursor behind preprocessing -/
def push (p s' : ScannerState) : Bool :=
  s'.tokens.toList.dropLast == (adOf p).tokens.toList &&
    s'.tokens.toList.getLast?.any fun t => t.pos == (adOf p).currentPos

/-- **no directive**'s hypothesis -/
def plainLast (c : Char) (s' : ScannerState) : Bool :=
  c != '%' && s'.tokens.toList.getLast?.all fun t => t.val != .documentStart && t.val != .documentEnd

/-- `CP` at the content's first character, by its text -/
def cpB (q : SurfPos) : Bool :=
  q.chars.head?.any fun ch => decide (isNsChar ch) && !"#|>&!\uFEFF-.%?:".toList.contains ch

/-- the class of a leading character: itself, or `w` for a letter or digit -/
def cls (c : Char) : String := if c.isAlphanum then "w" else if c == '\n' then "⏎" else String.singleton c

/-- per leading character: steps; `push` holds; it holds and `addedOk` fails; `addedOk` fails; `plainLast` holds; it
holds and a directive is pending; a directive is pending; outside flow with no property, the cursor twin in front, no
directive pending and `cpB`; of those, no key allowed; the same without `cpB`; of those, no key allowed -/
def row (rows : List String) : List (String × List Nat) := Id.run do
  let mut t : List (String × Array Nat) := []
  for i in rows do
    for (s, s') in (steps i).1 do
      if let .ok (some (p, c)) := scanNextToken_preprocess s then
        let k := cls c
        let bare := front s == 0 && P868B.cursorB i s && !p.directivesPresent
        let cp := bare && cpB (skipSep (surf i s))
        let d : Array Nat := #[1, (push p s').toNat, (push p s' && !addedOk s s').toNat, (!addedOk s s').toNat,
          (plainLast c s').toNat, (plainLast c s' && p.directivesPresent).toNat, p.directivesPresent.toNat,
          cp.toNat, (cp && !p.simpleKeyAllowed).toNat, bare.toNat, (bare && !p.simpleKeyAllowed).toNat]
        t := if t.any (·.1 == k) then t.map fun (x, v) => if x == k then (x, v.zipWith (· + ·) d) else (x, v)
          else t ++ [(k, d)]
  return t.map fun (k, v) => (k, v.toList)

/-- directed: each of `*`, `"`, `'` at the stream's start, behind each block park, a marker and a directive, as a
key and as a value; then the characters at which a hypothesis fails -/
def directed : List String :=
  let nodes := ["*a", "\"q\"", "'q'"]
  let ctx := ["", "- ", "k: ", "k:\n ", "? ", "- - ", "---\n", "--- ", "%YAML 1.2\n---\n", "z\n...\n", "- k: ", "  ", "k:\n"]
  let tails := ["", " : c", ": c", "\n", "\nb: c", " # c\n", "\n- b", "\n...\n"]
  (nodes.flatMap fun n => ctx.flatMap fun c => tails.map fun t => "&a x: y\n" ++ c ++ n ++ t) ++
    ["%YAML 1.2\n%TAG ! x\n---\na", "%YAML 1.2\n---\n- a\n- b", "a\n: b", "? a\n: b", "- a\n- b: c\n  d: e", "a: b\n...\n%YAML 1.2\n---\nc",
     "- - a\n  - b\n- c", "k:\n  - a\nb: c", "a:\n  b:\n    c\nd: e", "? - a\n: - b", "%YAML 1.2\n--- a\n...\n", "- ? a\n  : b"]

/-- the directed row: with its hypothesis no statement fails at any character; with it dropped, **added** fails at
`:` `?` `-`, **no directive** at `-` and `%`, **allowed** at `:` -/
def expected : List (String × List Nat) :=
  [("&", [312, 312, 0, 0, 312, 0, 0, 0, 0, 109, 0]), ("w", [799, 799, 0, 0, 799, 0, 0, 233, 0, 233, 0]),
   (":", [431, 3, 0, 428, 431, 0, 0, 0, 0, 202, 199]), ("*", [35, 35, 0, 0, 35, 0, 0, 19, 0, 19, 0]),
   (".", [18, 5, 0, 0, 0, 0, 0, 0, 0, 18, 0]), ("?", [27, 24, 0, 3, 27, 0, 0, 0, 0, 23, 0]),
   ("-", [64, 8, 0, 8, 12, 0, 4, 0, 0, 47, 0]), ("\"", [56, 56, 0, 0, 56, 0, 0, 33, 0, 33, 0]),
   ("'", [56, 56, 0, 0, 56, 0, 0, 33, 0, 33, 0]), ("%", [5, 5, 0, 0, 0, 0, 1, 0, 0, 4, 0])]

#guard directed.length == 324
#guard row directed == expected

open Tests

/-- item 956's rows and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P956.collect
  let state ← IO.mkRef ({ category := "P958" } : Tests.TestCollector)
  check state "P958 B the three statements over the leading character on 324 directed inputs: with its hypothesis none fails at `*`, `\"`, `'` or any other character; with it dropped, added fails at `:` `?` `-`, no directive at `-` `%`, allowed at `:`" (row directed == expected)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P958
