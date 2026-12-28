module

public import Tests.AdversarialInstantiation.StartAtStreamRows
public meta import Tests.AdversarialInstantiation.StartAtStreamRows

/-!
# Item 966 — `content_allowed` without `CP`: rows

Rows only.  `content_allowed` (`Tests/Guards/Proofs/OwedAliasStep.lean`) takes `∀ r, CP c r`, which refuses `&` and
`!`.  The candidate premise is what its proof reads of `CP`: `isNsChar c`, `c ≠ '#'` and `c ≠ ':'`.  Each row counts,
per leading character, the steps at which the candidate statement's hypotheses hold and those at which a simple key
is then not allowed, and the same with one hypothesis dropped.  `Cursor` is read by `P868B.cursorB`: a search, not
proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P966
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P958 (cls cpB)

/-- the hypotheses of the candidate statement at a step, in order: outside flow; no property in front; the cursor
twin in front; no directive pending behind preprocessing; preprocessing lands where the separations end; the
character is `ns-char` and no `#`; it is no `:` -/
def hyps (i : String) (s p : ScannerState) (c : Char) : List Bool :=
  [s.flowLevel == 0, (propsOf s).isEmpty, P868B.cursorB i s, !p.directivesPresent,
   surf i p == skipSep (surf i s), decide (isNsChar c) && c != '#', c != ':']

/-- per leading character: steps; all hypotheses hold; they hold and no key is allowed; they hold and `CP`'s text
fails; then, for each of the seven hypotheses, the steps at which only it fails and those of them with no key
allowed -/
def row (rows : List String) : List (String × List Nat) := Id.run do
  let mut t : List (String × Array Nat) := []
  for i in rows do
    for (s, _) in (steps i).1 do
      if let .ok (some (p, c)) := scanNextToken_preprocess s then
        let k := cls c
        let h := hyps i s p c
        let all := h.all id
        let drops := (List.range 7).flatMap fun j =>
          let only := !h.getD j true && (h.eraseIdx j).all id
          [only.toNat, (only && !p.simpleKeyAllowed).toNat]
        let d : Array Nat := (#[1, all.toNat, (all && !p.simpleKeyAllowed).toNat,
          (all && !cpB (skipSep (surf i s))).toNat] : Array Nat) ++ drops.toArray
        t := if t.any (·.1 == k) then t.map fun (x, v) => if x == k then (x, v.zipWith (· + ·) d) else (x, v)
          else t ++ [(k, d)]
  return t.map fun (k, v) => (k, v.toList)

/-- no step with every hypothesis and no key allowed -/
def clean (t : List (String × List Nat)) : Bool := t.all fun (_, v) => v.getD 2 1 == 0

/-- directed: item 958's inputs with `&x a`, `!t a`, a lone `!`, `!!str a` and a verbatim tag for the node, then
properties behind a closed level, in runs and in flow -/
def directed : List String :=
  let nodes := ["*a", "\"q\"", "'q'", "&x a", "!t a", "!", "!!str a", "!<t> a", "&x", "&x !t a", "!t &x a"]
  let ctx := ["", "- ", "k: ", "k:\n ", "? ", "- - ", "---\n", "--- ", "%YAML 1.2\n---\n", "z\n...\n", "- k: ", "  ", "k:\n"]
  let tails := ["", " : c", ": c", "\n", "\nb: c", " # c\n", "\n- b", "\n...\n"]
  (nodes.flatMap fun n => ctx.flatMap fun c => tails.map fun t => "&a x: y\n" ++ c ++ n ++ t) ++
    ["k:\n  - &x\n!t a: b", "!!str x", "- - &x\n- !t a", "a:\n  b: &x\nc: !t d", "[&x a, !t b]", "{&x a: !t b}",
     "%TAG !e! x\n---\n!e!x a", "a\n: b", "? a\n: b", "&x\n: b", "!t\n: b", "- &x\n- !t", "\uFEFF&x a", "&x\t!t a: b", "- \uFEFFa", "a: \uFEFFb", "a\n\uFEFF: b", "\uFEFF\uFEFFa", "a\n\u00A0b", "- \u0085a"]

/-- the directed row: with every hypothesis a key is allowed at each character, `&` (556 steps) and `!` (186)
included, which `CP` refuses; dropped alone, "outside flow" fails at `,` `]` `}`, "no property in front" at `&`, `!`
and a letter, "no `:`" at 753 of 754 steps; the cursor twin, "no directive", the landing and `ns-char` fail alone at
no step of these inputs with no key allowed -/
def expected : List (String × List Nat) :=
  [("&", [1377, 556, 0, 556, 2, 0, 49, 49, 763, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ("w", [3215, 815, 0, 0, 0, 0, 785, 774, 884, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (":", [1561, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 754, 753]), ("*", [35, 19, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   (".", [64, 54, 0, 54, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ("?", [89, 79, 0, 79, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   ("-", [195, 156, 0, 156, 0, 0, 12, 0, 26, 0, 1, 0, 0, 0, 0, 0, 0, 0]), ("\"", [56, 33, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   ("'", [56, 33, 0, 0, 0, 0, 0, 0, 23, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ("!", [346, 186, 0, 186, 2, 0, 51, 50, 100, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   ("[", [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), (",", [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   ("]", [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ("{", [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   ("}", [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), ("%", [1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]),
   ("\u0085", [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])]

#guard directed.length == 1164
#guard row directed == expected
#guard clean (row directed)

/-- the rows of the chain's head (`P1007`) and those before, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P1007.collect
  let state ← IO.mkRef ({ category := "P966" } : Tests.TestCollector)
  check state "P966 D 1164 directed inputs: with `content_allowed_ns`'s hypotheses a key is allowed at every step, `&` (556) and `!` (186) included" (row directed == expected && clean (row directed))
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P966
