module

public import L4YAML.Parser.Composition
public import L4YAML.Proofs.Scanner.StepFacts
public meta import L4YAML.Parser.Composition
public meta import L4YAML.Proofs.Scanner.StepFacts

/-!
# Item 915: `ColonAtIndent` at every state of a scan, by its text

The states are the scan prefix's, the seed first, a refused scan's up to the refusal.  Decided by the
statement's own instance, with no twin.  A search over populations, not a proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P915
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.StepFacts
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (scanSeed)

/-- the states behind at most `fuel` steps, and whether the scan ended without a refusal -/
def walk (i : String) (fuel : Nat := (i.utf8ByteSize + 1) * 4) : List ScannerState × Bool := Id.run do
  let mut s := scanSeed i
  let mut acc := [s]
  for _ in [0:fuel] do
    match scanNextToken s with
    | .ok (some t) => acc := t :: acc; s := t
    | .ok none => return (acc.reverse, true)
    | .error _ => return (acc.reverse, false)
  return (acc.reverse, false)

/-- every state is reached in the fuel: the walk stops by itself -/
def stops (i : String) : Bool := (walk i ((i.utf8ByteSize + 1) * 4)).1.length ≤ (i.utf8ByteSize + 1) * 4

/-- what the implicit key at the top level's column starts with -/
inductive Key where
  | explicit | empty | flow | prop | alias | quoted | plain
deriving DecidableEq, Repr

/-- a state outside flow with a last `:`: (the `:` at the top level's column, the implicit key there, its kind) -/
def colon (s : ScannerState) : Option (Bool × Bool × Key) :=
  match s.tokens.back? with
  | some v =>
    if s.flowLevel != 0 || v.val != .value then none else
    let w := s.currentIndent.toNat
    let imp := implicitKeyAt s.tokens.toList w
    let after : List (Positioned YamlToken) := s.tokens.toList.reverse.takeWhile fun t => !(t.val == .key && t.pos.col == w)
    some ((v.pos.col : Int) == s.currentIndent, imp, if !imp then .explicit else
      match (after.getLast?.map fun t => t.val : Option YamlToken) with
      | some .value => .empty
      | some .flowSequenceStart | some .flowMappingStart => .flow
      | some (.anchor _) | some (.tag _ _) => .prop
      | some (.alias _) => .alias
      | some (.scalar _ .doubleQuoted) | some (.scalar _ .singleQuoted) => .quoted
      | _ => .plain)
  | none => none

/-- (inputs, scanned, parsed, states, `ColonAtIndent` fails, by disjunct: first alone, second alone, both, by key:
empty, flow, behind a property, alias, quoted, plain) -/
def tally (rs : List String) (fuel : Option Nat := none) : List Nat := Id.run do
  let mut c : Array Nat := Array.replicate 14 0
  for i in rs do
    let (ss, ok) := match fuel with | some f => walk i f | none => walk i
    c := (c.modify 0 (· + 1)).modify 3 (· + ss.length)
    if ok then c := c.modify 1 (· + 1)
    if ok && (parseYaml i).isOk then c := c.modify 2 (· + 1)
    for s in ss do
      if !decide (ColonAtIndent s) then c := c.modify 4 (· + 1)
      match colon s with
      | some (a, b, k) =>
        c := c.modify (if a && b then 7 else if b then 6 else 5) (· + 1)
        c := match k with
          | .explicit => c
          | .empty => c.modify 8 (· + 1) | .flow => c.modify 9 (· + 1) | .prop => c.modify 10 (· + 1)
          | .alias => c.modify 11 (· + 1) | .quoted => c.modify 12 (· + 1) | .plain => c.modify 13 (· + 1)
      | none => pure ()
  return c.toList

/-- one key each: empty, plain, quoted, over a line, alias, flow collections empty, nested, with a key or a `?` or an
alias or a property or a quoted scalar inside, over two and three lines, a comment inside; behind a property on its
line and on the line before; block collections, behind `?` -/
def keys : List String := ["", "a", "a b", "'c'", "\"c\"", "'c\n  d'", "*x", "[]", "{}", "[a]", "[a, b]", "[[a]]", "[[a], [b]]", "{a: b}",
  "[a: b]", "[a: b, c: d]", "[? a : b]", "{? a : b}", "{? a}", "[[a]: b]", "{[a]: b}", "{{a: b}: c}", "[{a: b}: c]", "['a': b]",
  "{\"a\":b}", "[*x : b]", "[&y a: b]", "[&y [a]: b]", "[: b]", "{: b}", "[a,\n   b]", "{a: b,\n   c: d}", "[\n   a: b\n  ]", "[\n  a: b\n  ]", "{\n  a: b,\n  c: d}", "[a, # e\n   b]",
  "[[a,\n   b]: c]", "&y a", "!t a", "&y !t 'c'", "&y [a]", "!t {a: b}", "&y [[a]: b]", "&y", "&y\n  a", "!t\n  [a]", "&y\n  [a: b]",
  "? a\n  ", "? [a]\n  ", "? [a: b]\n  ", "? - a\n  ", "? a: b\n  ", "? [a]: b\n  ", "? ? a\n    : b\n  ", "? &y [a]\n  ", "?\n  ", "? - [a]: b\n  ",
  "? - - a\n    - b\n  ", "? |\n    a\n  ", "? [a,\n    b]\n  ", "? 'c\n    d'\n  "]
/-- the key's column is 2 -/
def fronts : List String := ["  ", "- ", "? ", "a:\n  ", "- a: b\n  ", "? a: b\n  ", "a:\n  c: d\n  ", "a:\n  - c\n  ", "a:\n- ", "? a\n: ",
  "a: b\n? ", "---\n  ", "%YAML 1.2\n---\n  ", "%F x\n---\n- ", "a:\n    - c\n  ", "a:\n  ? c\n  : d\n  ", "&x a: b\nc:\n  ", "a: [b]\nc:\n  ",
  "a:\n    b: c\n  ", "a:\n  # e\n\n  ", "&x\n  ", "!t\n  ", "- &x\n  ", "a: |\n  b\nc:\n  "]
def seps : List String := [":", " :", "\t:"]
def ends : List String := ["", " v", " [v]", " &z v", "\n  - v", "\n    v: w", " # e", "\tv", " v\n  u: w", " : v", "\n    [v]: w\nu:"]
/-- `keys` behind `fronts`, the separation in front of the `:`, what follows -/
def grid : List String := fronts.flatMap fun f => keys.flatMap fun k => seps.flatMap fun s => ends.map fun e => f ++ k ++ s ++ e
/-- an alias as the key and in a flow key, the anchor behind it or not in its document -/
def aliased : List String := ["&x x: y\n", "  &x x: y\n", "- &x y\n", "? &x y\n"].flatMap fun d => fronts.flatMap fun f =>
  ["*x", "[*x]", "[*x : b]", "{*x : b}", "[[*x]: b]", "{[*x : a]: b}", "? *x\n  ", "? [*x]\n  ", "[*x,\n   *x]"].flatMap fun k => [":", " :"].flatMap fun s =>
    ends.map fun e => d ++ f ++ k ++ s ++ e
/-- a front behind a front, two columns to the right -/
def deep : List String := ["- ", "? ", "a:\n  ", "- a: b\n  "].flatMap fun g => ["- ", "? ", "a:\n    ", "? a\n  : ", "- [b]: c\n    "].flatMap fun f =>
  keys.map fun k => g ++ f ++ (k.replace "\n" "\n  ") ++ ": v\n"
def breaks (rs : List String) (b : String) : List String := rs.map (·.replace "\n" b)
/-- the grid's first two separations and four of its ends, with each other break and behind a byte order mark -/
def broken : List String :=
  let g := fronts.flatMap fun f => keys.flatMap fun k => [":", " :"].flatMap fun s => ["", " v", "\n  - v", " # e"].map fun e => f ++ k ++ s ++ e
  breaks g "\r\n" ++ breaks g "\r" ++ g.map ("\uFEFF" ++ ·) ++ breaks (g.map ("\uFEFF" ++ ·)) "\r\n"

/-- every concatenation of at most `n` words -/
def cat (al : List String) (n : Nat) : List String := Id.run do
  let mut last := [""]
  let mut all := last
  for _ in [0:n] do
    last := last.flatMap fun x => al.map (x ++ ·)
    all := all ++ last
  return all
def wordsA : List String := ["[", "]", ": ", "a", "\n", "? ", "  "]
def wordsB : List String := ["{", "}", ": ", ":", "a", ",", "[", "]", "? ", "\n ", "\n"]
def wordsC : List String := ["[", "]", ": ", "a", "'c'", "*x", "&x ", "- ", "? ", "\n", "\t", "#", " ", "--- ", "\n---\n", "\r\n", "é", "|\n  b\n", "!t ", "%F x\n"]
def small : List String := ["", " ", "\n", ":", ": ", ":\n", ": b", "a:", "a: b", "a: b\nc: d", "[a]: b", "[[a]: b]: c", "[[[a]: b]: c]: d", "? a\n: b", "? [a]: b\n: c",
  "{[a]: b}: c", "- [a]: b\n  [c]: d", "- - [a]: b", "&y [a]: b", "&y\n[a]: b", "\uFEFF[a]: b", "\uFEFF: b", "[a]: b\r\n[c]: d", "[a]\t: b", "[a]: # e\n  b",
  "[a,\n b]: c", "'a\n b': c", "?\n :", "? : a", "- ? [a]\n  : b", "a: b: c", "a\n: b", "[a: b", "[a]: b]"]
/-- hand-built: the saved key's slot moved, the slot's next token moved, the key moved left of the level -/
def bad (s : ScannerState) : List ScannerState :=
  let k := s.simpleKey
  [{ s with simpleKey := { k with tokenIndex := k.tokenIndex + 1 } }, { s with simpleKey := { k with pos := ⟨k.pos.offset + 1, k.pos.line, k.pos.col⟩ } },
   { s with simpleKey := { k with pos := ⟨k.pos.offset, k.pos.line, k.pos.col - 1⟩ } }]
/-- per perturbation of the states with a saved key: (states, steps to a state where `ColonAtIndent` fails) -/
def bare (rs : List String) : List (Nat × Nat) := (List.range 3).map fun n =>
  let ss := (rs.flatMap fun i => (walk i).1.filter (·.simpleKey.possible)).filterMap fun s => (bad s)[n]?
  (ss.length, (ss.filter fun s => match scanNextToken s with | .ok (some t) => !decide (ColonAtIndent t) | _ => false).length)
end Tests.AdversarialInstantiation.P915
