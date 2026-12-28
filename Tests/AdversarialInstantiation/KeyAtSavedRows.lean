module

public import Tests.AdversarialInstantiation
public meta import Tests.AdversarialInstantiation

/-!
# Item 995 — the saved key's offset behind a property run: rows before the conjunct

`TKeyFramesOn true` gains `∃ pre, sc.input.toList = pre ++ sp_key.chars ∧ listByteSize pre = sc.simpleKey.pos.offset`.
Every input here is `opener ++ run ++ key`, so the prefix in front of the chosen `sp_key` is the opener by
construction.  At each accepted step that leaves a state the block can speak at (`noPropKeyB` false, the
necessary side `not_propKey` proves), the rows compare the opener's byte size with the saved key's offset and
with the landing's offset at the step that saved it.  A search on Boolean mirrors, not a proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P995
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.CouplingBridge (listByteSize)

/-- Where a key can start: the stream's start, behind `-`, `?`, a value's line, `---`; four with
characters of two to four bytes in front, so a byte offset is not a character index. -/
def openers : List String :=
  ["", "- ", "? ", "a:\n  ", "é: b\n", "- ü\n- ", "--- ", "# ☃ 😀\n"]

/-- Property runs: one property, two in either order, wide names, blanks of both kinds, a full run,
a run that ends its line. -/
def runs : List String :=
  ["&x ", "!t ", "&x !t ", "!t &x ", "&é ", "!!str ", "&x  !t ", "&x\t", "!<é> &ü ", "&x &y ", "&x\n  "]

def keys : List String :=
  ["a: b", "\"a\": b", "'é': b", "*x : b", ": b", "a", "é ü: b\n"]

def flowKeys : List String :=
  ["[a]: b", "{a: b}: c", "[é, ü]: b", "[]: b", "{}", "[a,\n b]: c", "[[a]]: b"]

/-- (input, the opener's byte size, the run). -/
def popOf (ks : List String) : List (String × Nat × String) :=
  openers.flatMap fun o => runs.flatMap fun r => ks.map fun k => (o ++ r ++ k, listByteSize o.toList, r)

def pop : List (String × Nat × String) := popOf keys
def flowPop : List (String × Nat × String) := popOf flowKeys

/-- The prefix the conjunct asks for, read off the offset alone: the characters in front of byte `n`,
when `n` is a character boundary. -/
def prefixAt (cs : List Char) (n : Nat) : Option (List Char) :=
  (List.range (cs.length + 1)).findSome? fun j => if listByteSize (cs.take j) == n then some (cs.take j) else none

/-- One input: whether the scan accepts it, then per accepted step that leaves a speaking state
(the saved key's offset, the landing's offset at the step that saved the key, whether the offset is a
character boundary with `&` or `!` behind it). -/
def walk (i : String) : Bool × List (Nat × Nat × Bool) := Id.run do
  let mut s := P143Test.scanSeed i
  let mut out : List (Nat × Nat × Bool) := []
  let mut land := 0
  let mut ok := false
  let mut fuel := (i.utf8ByteSize + 2) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      if !P287.noPropKeyB t then
        if P287.noPropKeyB s then land := (P205.prepS s).offset
        let b := match prefixAt i.toList t.simpleKey.pos.offset with
          | some pre => (i.toList.drop pre.length).head? == some '&' || (i.toList.drop pre.length).head? == some '!'
          | none => false
        out := out ++ [(t.simpleKey.pos.offset, land, b)]
      s := t
    | .ok none => ok := true; fuel := 0
    | .error _ => fuel := 0
  return (ok, out)

/-- Per run: (inputs, accepted), then speaking steps at (accepted, refused) inputs, then the steps
where the saved key's offset is not the opener's byte size, where the saving landing's is not, and
where the offset is not a boundary in front of `&`/`!`. -/
def hist (p : List (String × Nat × String)) : List (String × List Nat) :=
  runs.map fun r =>
    let ms := p.filter (·.2.2 == r)
    let ws := ms.map fun (i, n, _) => (n, walk i)
    (r, [ms.length, ws.countP (·.2.1),
      (ws.filter (·.2.1)).foldl (· + ·.2.2.length) 0, (ws.filter (!·.2.1)).foldl (· + ·.2.2.length) 0,
      ws.foldl (fun a (n, _, st) => a + st.countP (·.1 != n)) 0,
      ws.foldl (fun a (n, _, st) => a + st.countP (·.2.1 != n)) 0,
      ws.foldl (fun a (_, _, st) => a + st.countP (!·.2.2)) 0])

/-- The members that fail a reading, with their input. -/
def fails (p : List (String × Nat × String)) : List String :=
  (p.filter fun (i, n, _) => (walk i).2.any fun (a, b, c) => a != n || b != n || !c).map (·.1)

/-- The seven columns of `hist`, summed over the runs. -/
def totals (p : List (String × Nat × String)) : List Nat :=
  (hist p).foldl (fun a r => List.zipWith (· + ·) a r.2) [0, 0, 0, 0, 0, 0, 0]

-- 616 inputs each; the block speaks at 522 steps of accepted inputs (scalar keys) and 515 (flow keys);
-- the last three columns are the failures: none.
#guard pop.length == 616 && flowPop.length == 616
#guard totals pop == [616, 393, 522, 206, 0, 0, 0]
#guard totals flowPop == [616, 386, 515, 213, 0, 0, 0]
#guard fails pop == [] && fails flowPop == []
-- Not vacuous: a four-byte opener and a two-property run give two speaking steps at offset 11.
#guard walk "# ☃ 😀\n&x !t [é, ü]: b" == (true, [(11, 11, true), (11, 11, true)])

end Tests.AdversarialInstantiation.P995
