/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.TraceEnum
public import L4YAML
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import L4YAML.Proofs.GrammarEquivalence.OwedStatement
public import L4YAML.Proofs.GrammarEquivalence.OwedStepSplit
public import Tests.TraceEnum.OwedTwin

/-!
# The per-site route's rows (item 944)

`ctorName`, `refusal`, `member`, `walk`, `posAt`, `owedDirected` and `strs` are moved out of `Tests/TraceEnum/ScanSweep.lean` unchanged, so
that a module with no `main` holds them and the adversarial rows can evaluate the reading `scansweep --per-site`
prints.  A SEARCH over the grammar's mirror and the Bool twins of `Cursor` and `Owed`: no soundness or completeness
lemma relates them to the propositions.
-/

set_option autoImplicit false

@[expose] public section

open Tests.TraceEnum L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (scanSeed)

namespace P944

def ctorName (e : ScanError) : String := (((toString (repr e)).splitOn " ").headD "").replace "L4YAML.ScanError." ""

/-- the refusal of `scan`: constructor index and name -/
def refusal (i : String) : Option (Nat × String) :=
  match scan i with
  | .error e => some (e.ctorIdx, ctorName e)
  | .ok _ => none

/-- a member by the mirror: a trace, and every trace well formed -/
def member (i : String) : Bool := let ts := traces i; !ts.isEmpty && ts.all wf

/-- the states of the scan's loop from the seed -/
def walk (i : String) : List ScannerState := Id.run do
  let mut s := scanSeed i; let mut acc := [s]
  for _ in [0 : 4 * (i.utf8ByteSize + 1)] do
    match scanNextToken s with
    | .ok (some s') => s := s'; acc := s' :: acc
    | _ => return acc.reverse
  return acc.reverse

/-- the surface position at byte offset `off`, at the scanner's column -/
def posAt (i : String) (off col : Nat) : SurfPos := Id.run do
  let mut cs := i.toList; let mut b := 0
  while b < off do
    match cs with
    | c :: r => b := b + c.utf8Size; cs := r
    | [] => b := off
  return ⟨cs, col⟩

/-- Item 885: the directed inputs for the arms the sweeps reach thinly (directives, document markers, aliases,
block scalars, tags, quoted scalars) and for the explicit `?` in flow, item 884's forms among them. -/
def owedDirected : List String :=
  ["%YAML 1.2\n---\na", "%TAG !e! tag:e,2000:\n---\n!e!x a\n...\n", "%YAML 1.2\n---\n",
   "%YAML 1.2\n%TAG !e! tag:e,2000:\n---\na", "%YAML 1.2 # c\n---\na", "%YAML 1.2\n# c\n---\na",
   "a\n...\n%YAML 1.2\n---\nb", "--- !t &x a\n...\n%YAML 1.2\n---\n*x", "--- a\n...\n--- b\n...\n",
   "---\n- a\n...\n", "a\n...\n", "--- |\n a\n...\n", "--- >\n a\n", "- |\n a\n- >-\n b\n", "a: |+\n b\n",
   "&a b\n", "- &a b\n- *a\n", "&a x: *a\n", "a: &b c\nd: *b\n", "[&a b, *a]", "{&a b: *a}", "- &a\n  - b\n- *a\n",
   "!t a", "- !t a\n- !!str b\n", "!t\n- a\n", "a: !t b\n", "\"a\"", "- \"a\"\n- 'b'\n", "\"a\": 'b'\n",
   "['a', \"b\"]", "{\"a\": 'b'}", "'a': b\n", "[a, b]", "[[a], [b]]", "{a: b, c: d}", "{a: [b, c]}",
   "[{a: b}, {c: d}]", "[a: b, c: d]", "[]", "{}", "? a\n: b\n", "? - a\n: - b\n", "- ? a\n  : b\n",
   "? |\n a\n: b\n", "[? a]", "{? a: b}", "{? a}", "[? : b]", "[? &x : b]", "[? !t : b]", "[a, ? b]", "[? a: b]",
   "[?\na: b]", "[? \"a\": b]", "[? 'a': b]", "[? [a]: b]", "[? {a: b}: c]", "[? &x a: b]", "[? !t a: b]",
   "[&a b, ? *a : c]", "[a, ? b: c]", "{a: [? b: c]}", "[? []:a]", "{? []:a}", "{? \"a\"\n:b}", "[? \"a\":b]",
   "[? {}:a]",
   -- item 888: a reserved directive, `?` entries on two lines and nested, and the members of `P887`'s rows
   "%FOO x\n---\na", "%YAML 1.2\n--- [? a: b]", "[? a\n: b]", "[? a]", "[? a, b]", "[a, ? b: c, d]", "[[? a: b]]",
   "[? [? a: b]: c]", "{a: {? b: c}}", "[? a: [b]]", "[? a : b]", "[&x ,]", "{\"a\"\n:b}", "{\"a\"\n: b}", "[\"a\" :b]",
   "{\"a\" :b}", "{[a]\n:b}", "[\"a\":b]", "{\"a\":b}",
   -- item 889's `%TAG` forms that scan
   "%TAG ! a #%\n---", "%TAG ! a # a\n---", "%TAG !\n---", "%TAG ! #a\n---", "%TAG ! #%41\n---"]

/-- Item 944: the directed rows of the per-site route — `owedDirected`, a refused input per quote constructor,
double-quoted members by position, and item 941's two member refuters with a quote behind them. -/
def perSiteDirected : List String :=
  owedDirected ++
  ["\"a", "'a", "\"\\", "\"\\q\"", "\"\\xZZ\"", "\"\\UFFFFFFFF\"", "\"a\n---\n\"", "'a\n---\n'", "a:\n \"b\nc\"",
   "a:\n 'b\nc'", "a:\n b\nc", "\"\x01\"", "'\x01'", "- \"\\q\"", "a: \"\\q\"", "[\"\\q\"]", "{a: \"\\xZZ\"}", "&x \"\\q\"",
   "!t \"\\", "? \"\\q\"", "[? \"\\q\"]", "a\n...\n\"\\q\"", "--- \"\\UFFFFFFFF\"", "- a\n- \"\\q\"", "a: b\n\"c\\q\": d",
   "[a, \"\\q\"]", "{\"\\q\": a}", "\"a\\q", "\"a\" \"\\q\"", "a \"\\q\"", "'\"\\q\"'", "# \"\\q\"\na",
   "\"a\\\\b\"", "\"\\x41\"", "\"\\u0041\"", "\"a\n b\"", "- \"a\n  b\"", "a: \"b\"\nc: \"d\"", "- - \"a\"", "? \"a\"\n: \"b\"",
   "&x \"a\"", "!t \"a\"", "--- \"a\"\n...\n", "[\"a\", [\"b\"]]", "{a: \"b\", \"c\": d}", "\"a\": \"b\"",
   "a\n...\n&x |\n b", "[a # c\n]", "{a: b # c\n}", "[a # c\n, \"b\"]", "{a: b # c\n, \"c\": d}", "[a # c\n, \"\\q\"]",
   "a\n...\n&x |\n b\n...\n\"c\"", "a\n...\n&x |\n b\n...\n\"\\q\"", "{a: b # c\n, \"\\q\": d}",
   -- the four arms the rows above do not put in front of a quote
   "%YAML 1.2\n--- \"a\"", "[&a b, *a, \"c\"]", "[[a], \"b\"]", "[{a: b}, \"c\"]"]

/-- Item 944: the per-site route's rows.  At every state of every walk: the cursor twin (`P868B.cursorB`, the field
`here` alone) against the whole twin; at a landing on `"`, whether the mirror reads a double-quoted scalar there and
what the dispatch raises; per step, the cursor twin kept or lost, from a state in the whole twin and from one in the
cursor twin only; per refusal with a quote constructor, the character the last state dispatches on. -/
def perSiteRows (ins : List String) (limit : Nat) : List String := Id.run do
  let mut out : Array String := #[]
  let arms := L4YAML.Tests.Guards.OwedStepSplit.Arm.all
  let ks := [2, 3, 4, 5, 6, 14, 20, 23]
  let B := fun (b : Bool) => if b then 1 else 0
  let add := fun (w : List String) (i : String) => if w.length < limit && !w.contains (repr i).pretty then w ++ [(repr i).pretty] else w
  let mut inputs := 0; let mut members := 0
  -- seed: member on / member off / non-member on / non-member off
  let mut seed := (0, 0, 0, 0); let mut seedW : List String := []
  -- states: member (all, off cursor, off whole twin only), non-member (all, on cursor)
  let mut st := (0, 0, 0, 0, 0); let mut offW : List String := []; let mut startW : List String := []
  -- `"` landings by (member, cursor): count, read by the mirror, raising
  let mut land : Array (Nat × Nat × Nat) := Array.replicate 4 (0, 0, 0)
  let mut landW : Array (List String) := Array.replicate 4 []
  -- raises at a `"` dispatch per constructor: cursor on at a member, cursor on at a non-member, cursor off
  let mut rz : Array (Nat × Nat × Nat) := Array.replicate ks.length (0, 0, 0)
  let mut rzW : List String := []
  -- refusals per constructor: on `"`, on `'`, elsewhere; a member
  let mut rf : Array (Nat × Nat × Nat × Nat) := Array.replicate ks.length (0, 0, 0, 0)
  let mut rfW : Array (List String) := Array.replicate ks.length []
  -- steps per arm at members: from the whole twin (kept, lost), from the cursor twin only (kept, lost), from off the cursor
  let mut sp : Array (Nat × Nat × Nat × Nat × Nat) := Array.replicate arms.length (0, 0, 0, 0, 0)
  let mut spW : Array (List String) := Array.replicate arms.length []
  -- arms in front of a member's `"` landing
  let mut front : Array Nat := Array.replicate arms.length 0
  for i in ins do
    inputs := inputs + 1
    let m := member i
    members := members + B m
    let w := walk i
    let c0 := P868B.cursorB i (scanSeed i)
    seed := match m, c0 with
      | true, true => (seed.1 + 1, seed.2.1, seed.2.2.1, seed.2.2.2)
      | true, false => (seed.1, seed.2.1 + 1, seed.2.2.1, seed.2.2.2)
      | false, true => (seed.1, seed.2.1, seed.2.2.1 + 1, seed.2.2.2)
      | false, false => (seed.1, seed.2.1, seed.2.2.1, seed.2.2.2 + 1)
    if m && !c0 then seedW := add seedW i
    let mut seen : List Nat := []
    let mut prev : Option (ScannerState × Bool × Bool) := none
    for s in w do
      let cur := P868B.cursorB i s
      let own := cur && P868B.owedB i s
      let (a, b, c, d, e) := st
      st := if m then (a + 1, b + B (!cur), c + B (cur && !own), d, e) else (a, b, c, d + 1, e + B cur)
      if m && !cur then offW := add offW i
      if m && cur && !own then startW := add startW i
      match prev with
      | some (s0, cur0, own0) =>
        match (L4YAML.Tests.Guards.OwedStepSplit.armOf s0).bind fun a => arms.idxOf? a with
        | some k =>
          if !seen.contains k then seen := k :: seen
          if m then
            sp := sp.modify k fun (a, b, c, d, e) =>
              if own0 then (a + B cur, b + B (!cur), c, d, e)
              else if cur0 then (a, b, c + B cur, d + B (!cur), e) else (a, b, c, d, e + 1)
            if cur0 && !cur then spW := spW.modify k (add · i)
        | none => pure ()
      | none => pure ()
      prev := some (s, cur, own)
      match scanNextToken_preprocess s with
      | .ok (some (p, '"')) =>
        let q := posAt i p.offset p.col
        let pin := (List.range (p.col + 2)).any fun n =>
          [YamlContext.blockOut, .blockIn, .flowOut, .flowIn, .blockKey, .flowKey].any fun k => !(sDoubleQuoted n k q).isEmpty
        let err := match scanNextToken_dispatchContent (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf p) '"' with | .error e => some e.ctorIdx | .ok _ => none
        let j := 2 * B (!m) + B (!cur)
        land := land.modify j fun (a, b, c) => (a + 1, b + B pin, c + B err.isSome)
        if (j == 1 || (cur && !pin)) then landW := landW.modify j (add · i)
        if m then for k in seen do front := front.modify k (· + 1)
        match err.bind fun k => ks.idxOf? k with
        | some x =>
          rz := rz.modify x fun (a, b, c) => if cur then (a + B m, b + B (!m), c) else (a, b, c + 1)
          if cur then rzW := add rzW i
        | none => pure ()
      | _ => pure ()
    match (refusal i).bind fun (k, _) => ks.idxOf? k with
    | some x =>
      let ch := match w.getLast?.map scanNextToken_preprocess with | some (.ok (some (_, c))) => c | _ => ' '
      rf := rf.modify x fun (a, b, c, d) => (a + B (ch == '"'), b + B (ch == '\''), c + B (ch != '"' && ch != '\''), d + B m)
      if ch != '"' then rfW := rfW.modify x (add · i)
    | none => pure ()
  out := out.push s!"inputs {inputs}, members {members}"
  out := out.push s!"seed: member on {seed.1} off {seed.2.1} {seedW}; non-member on {seed.2.2.1} off {seed.2.2.2}"
  let (a, b, c, d, e) := st
  out := out.push s!"states: member {a}, off the cursor twin {b} {offW}, on it and off the whole twin {c} {startW}; non-member {d}, on the cursor twin {e}"
  for (n, j) in ["member, cursor on", "member, cursor off", "non-member, cursor on", "non-member, cursor off"].zip (List.range 4) do
    let (a, b, c) := land[j]!
    out := out.push s!"  `\"` landings, {n}: {a}, read by the mirror {b}, raising {c} {landW[j]!}"
  for (k, x) in ks.zip (List.range ks.length) do
    let (a, b, c) := rz[x]!
    let (d, e, f, g) := rf[x]!
    out := out.push s!"  {k}: raised at a `\"` dispatch, cursor on at a member {a}, at a non-member {b}, cursor off {c}; refusals on `\"` {d}, on `'` {e}, elsewhere {f}, members {g} {rfW[x]!}"
  out := out.push s!"  raised with the cursor twin on: {rzW}"
  for (a, k) in arms.zip (List.range arms.length) do
    let (x, y, z, u, v) := sp[k]!
    out := out.push s!"  {L4YAML.Tests.Guards.OwedStepSplit.short (repr a)}: member steps from the whole twin, cursor kept {x} lost {y}; from the cursor twin only, kept {z} lost {u}; from off it {v}; in front of a member's `\"` landing {front[k]!} {spW[k]!}"
  out := out.push s!"arms in front of a member's `\"` landing: {(front.toList.filter (· != 0)).length} of {arms.length}"
  return out.toList

/-- every string up to the length over the alphabet, shortest first -/
def strs (alpha : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => (strs alpha n).flatMap fun s => alpha.map (· :: s)

def perSitePop (n : Nat) (alpha : List Char) : List String :=
  (List.range (n + 1)).flatMap fun len => (strs alpha len).map String.ofList

/-- **Where the refusals of 20 away from a quote raise**: over the inputs whose scan is refused with constructor 20 from
a last state that dispatches on neither quote character, how many there are, how many are members, how many dispatch on a
character that starts a plain scalar, and for how many `collectPlainScalarLoop`, called on the dispatched state with
`scanPlainScalar`'s own arguments, returns `underIndentedScalar .plain` — the one `throw` of that loop. -/
def plainRaise (ins : List String) : String := Id.run do
  let mut n := 0; let mut mem := 0; let mut starts := 0; let mut loop := 0
  for i in ins do
    match refusal i with
    | some (20, _) =>
      match (walk i).getLast?.map scanNextToken_preprocess with
      | some (.ok (some (p, c))) =>
        if c != '"' && c != '\'' then
          n := n + 1
          if member i then mem := mem + 1
          let a := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf p
          if L4YAML.CharPredicates.canStartPlainScalarBool c (a.peekAt? 1) a.inFlow then starts := starts + 1
          let contentIndent := if a.inFlow then a.col else (max 0 (a.currentIndent + 1)).toNat
          match collectPlainScalarLoop a "" "" ((a.inputEnd - a.offset + 1) * 2) a.inFlow contentIndent a.inputEnd with
          | .error (.underIndentedScalar .plain _) => loop := loop + 1
          | _ => pure ()
      | _ => pure ()
    | _ => pure ()
  return s!"refusals of 20 away from a quote: {n}, members {mem}, on a plain scalar's first character {starts}, raised by `collectPlainScalarLoop` as `underIndentedScalar .plain` {loop}"

end P944
