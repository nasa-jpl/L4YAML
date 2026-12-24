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

/-! ### The missing invariant, stated and tested, not proved -/

/-- Strictly in front, by line and column. -/
def Past (p q : YamlPos) : Prop := p.line < q.line ∨ p.line = q.line ∧ p.col < q.col

/-- What stands behind the two slots reserved for `k`: the token at `k`'s own position, no `?`, then only tokens
strictly behind it, up to the cursor's line; before that token is there, the cursor itself is at `k`. -/
def SlotOf (s : ScannerState) (k : SimpleKeyState) : Prop :=
  match s.tokens.toList.drop (k.tokenIndex + 2) with
  | [] => s.currentPos = k.pos
  | t :: ts => t.pos = k.pos ∧ t.val ≠ .key ∧ Past k.pos s.currentPos ∧
      ∀ u ∈ ts, Past k.pos u.pos ∧ u.pos.line ≤ s.line

/-- The saved key's slot, unless the next preprocessing saves again, and each stacked key's. -/
def KeySlot (s : ScannerState) : Prop :=
  (s.simpleKey.possible = true → SlotOf s s.simpleKey ∨ s.simpleKeyAllowed = true ∧ s.inFlow = false) ∧
    ∀ k ∈ s.simpleKeyStack.toList, k.possible = true → SlotOf s k

instance (p q : YamlPos) : Decidable (Past p q) := by unfold Past; infer_instance
instance (s : ScannerState) (k : SimpleKeyState) : Decidable (SlotOf s k) := by unfold SlotOf; split <;> infer_instance
instance (s : ScannerState) : Decidable (KeySlot s) := by unfold KeySlot; infer_instance

/-- (states, with a live key, live keys on the stack, `KeySlot` fails, fails without its second disjunct,
preprocessed states, `KeySlot` fails there, a saved key's slot fails there) -/
def slots (rs : List String) : List Nat := Id.run do
  let mut c : Array Nat := Array.replicate 8 0
  for i in rs do
    for s in (walk i).1 do
      let live := s.simpleKey.possible
      c := (c.modify 0 (· + 1)).modify 1 (· + live.toNat)
      c := c.modify 2 (· + (s.simpleKeyStack.toList.filter (·.possible)).length)
      if !decide (KeySlot s) then c := c.modify 3 (· + 1)
      if live && !decide (SlotOf s s.simpleKey) then c := c.modify 4 (· + 1)
      match scanNextToken_preprocess s with
      | .ok (some (p, _)) =>
        c := c.modify 5 (· + 1)
        if !decide (KeySlot p) then c := c.modify 6 (· + 1)
        if p.simpleKey.possible && !decide (SlotOf p p.simpleKey) then c := c.modify 7 (· + 1)
      | _ => pure ()
  return c.toList

/-- hand-built: `bad`'s three; the innermost stacked key's slot moved right; its offset moved; the last token moved to
the line's start; a level opened right of the saved key -/
def worse (s : ScannerState) : List ScannerState :=
  let onTop (f : SimpleKeyState → SimpleKeyState) := { s with simpleKeyStack := s.simpleKeyStack.modify (s.simpleKeyStack.size - 1) f }
  bad s ++ [onTop fun k => { k with tokenIndex := k.tokenIndex + 1 },
    onTop fun k => { k with pos := ⟨k.pos.offset + 1, k.pos.line, k.pos.col⟩ },
    { s with tokens := s.tokens.modify (s.tokens.size - 1) fun t => { t with pos := ⟨t.pos.offset, t.pos.line, 0⟩ } },
    { s with indents := s.indents.push { column := s.simpleKey.pos.col + 1, isSequence := false }, pendingKeys := s.pendingKeys.push none }]

/-- per perturbation of every state: (`KeySlot` fails, steps from there to a state where it fails; it holds and the
step loses it, it holds and `ColonAtIndent` fails behind the step) -/
def bareSlot (rs : List String) : List (List Nat) := (List.range 7).map fun n => Id.run do
  let mut c : Array Nat := Array.replicate 4 0
  for i in rs do
    for s in (walk i).1 do
      match (worse s)[n]? with
      | none => pure ()
      | some b =>
        let h := decide (KeySlot b)
        if !h then c := c.modify 0 (· + 1)
        match scanNextToken b with
        | .ok (some t) =>
          if !decide (KeySlot t) then c := c.modify (if h then 2 else 1) (· + 1)
          if h && !decide (ColonAtIndent t) then c := c.modify 3 (· + 1)
        | _ => pure ()
  return c.toList

/-- each content arm right behind the `:` of a `?` entry, alone and as a key -/
def explicit : List String := ["? a\n: ", "- ? a\n  : ", "? - a\n: ", "? ? a\n  : b\n: ", "? [a]\n:   "].flatMap fun f =>
  ["&y a", "&y", "*x", "!t a", "|\n    a", ">\n    a", "\"a\"", "'a'", "a", "[a]"].flatMap fun c => ["", "\n", " : v", ": v", ":\n      - v"].map fun e =>
    "&x x: y\n" ++ (if f.startsWith "-" then "z:\n" else "") ++ f ++ c ++ e

/-- the content arm of a step outside flow -/
def armOf (c : Char) : Nat := match c with
  | '&' => 0 | '*' => 1 | '!' => 2 | '|' | '>' => 3 | '"' => 4 | '\'' => 5 | _ => 6

/-- per content arm (`&`, `*`, `!`, block scalar, `"`, `'`, plain): steps right behind a `:` at the top level's
column, those whose first character starts a key of a mapping on that line, those behind any other `:` -/
def arms (rs : List String) : List (Nat × Nat × Nat) := Id.run do
  let mut a : Array (Nat × Nat × Nat) := Array.replicate 7 (0, 0, 0)
  for i in rs do
    let ss := (walk i).1
    let fin := (ss.getLast?.map (·.tokens.toList)).getD []
    for (s, t) in ss.zip (ss.drop 1) do
      match colon s, scanNextToken_preprocess s with
      | some (own, imp, _), .ok (some (p, c)) =>
        if t.flowLevel == 0 && (scanNextToken_dispatchContent (if p.allowDirectives then
            { p with allowDirectives := false, directivesPresent := false } else p) c).isOk &&
            !(c matches ':' | '?' | '-' | '%' | '#' | ',' | ']' | '}') then
          let key := own && !imp && p.line == s.line && fin.any fun x => x.val == .key && x.pos == p.currentPos
          a := a.modify (armOf c) fun (x, y, z) => (x + (own && !imp).toNat, y + key.toNat, z + (!(own && !imp)).toNat)
      | _, _ => pure ()
  return a.toList

end Tests.AdversarialInstantiation.P915
