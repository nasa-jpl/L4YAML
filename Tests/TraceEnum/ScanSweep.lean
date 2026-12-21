/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.TraceEnum
public import L4YAML
public import L4YAML.Proofs.Serialization.TokenEvents
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-!
# `lake exe scansweep` (item 828)

The refused side of `scans`: for a string `scan` refuses, the refusal's constructor and whether the
hand-written mirror of the trace grammar (`Tests.TraceEnum`) reads the string as a member, i.e. finds
a trace and finds every trace well formed.  A SEARCH: the mirror has no soundness or completeness
lemma, so `member` is a candidate to confirm in Lean and `no member` is not a proof.

* `scansweep` — the named inputs, one or more per constructor the scanner raises (none found for 43,
  `sameLineExplicitValue`): each is refused with its constructor.  Exit 1 otherwise.
* `scansweep --at INPUT…` — the scan's verdict and the mirror's traces (`\n`, `\t`, `\r` unescaped).
* `scansweep --sweep N ALPHABET [LIMIT]` — every string of length ≤ `N`: per constructor, the refused
  strings and the members among them (the first `LIMIT` printed).
* `scansweep --ahead N ALPHABET [LIMIT]` — the events twin of `P828.Fwd.ahead`: on every string with
  exactly one trace by the mirror, at every state of the scan's walk the events of the tokens so far
  are a prefix of that trace.  Exit 1 on a state where they are not.
* `scansweep --key N ALPHABET [LIMIT]` — item 836: the strings refused with constructor 43 by `scan` and by
  `scanIx`, and the states of the walk that break `KeyUp` (`keyUp`).  Exit 1 if there is one of either.
-/

open Tests.TraceEnum L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TokenEvents (goOut)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (scanSeed)

def unescape (a : String) : String :=
  a.replace "\\n" "\n" |>.replace "\\t" "\t" |>.replace "\\r" "\r"

def strs (alpha : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => (strs alpha n).flatMap fun s => alpha.map (· :: s)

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

/-- the refusal of the indexed twin `scanIx`: constructor index -/
def refusalIx (i : String) : Option Nat :=
  match L4YAML.Scanner.Indexed.ScannerStateIx.scanIx i with
  | .error e => some e.ctorIdx
  | .ok _ => none

/-- item 836's `KeyUp`, the Bool twin: outside flow a key is allowed or saved; inside, the bottom of the stack is a saved key -/
def keyUp (s : ScannerState) : Bool :=
  if s.flowLevel == 0 then s.simpleKeyAllowed || s.simpleKey.possible
  else (s.simpleKeyStack[0]?.map (·.possible)).getD false

/-- the constructors the scanner raises (`ScanRaised.Raised`), each with inputs written to reach it -/
def named : List (Nat × List String) :=
  [(0, ["\ta: b", "- a\n\t- b", "|\n a\n\t"]), (1, ["@a", "`a"]), (2, ["\"a", "'a"]), (3, ["\"\\"]),
   (4, ["\"\\q\""]), (5, ["\"\\xZZ\""]), (6, ["\"\\UFFFFFFFF\""]), (7, ["| a", "|x"]),
   (9, ["%YAML 1.2 x\n---"]), (10, ["%YAML 1.2\n%YAML 1.2\n---"]), (12, ["a: 1\n%YAML 1.2\n---\nb: 2", "[a,\n%b]"]),
   (13, ["%YAML 1.2\n"]), (14, ["\"a\n---\n\""]), (15, ["... a"]), (16, ["]"]), (17, ["[}"]),
   (18, ["[|]"]), (19, ["&a &b c", "&a *b", "!<a>:"]), (20, ["a:\n \"b\nc\""]), (21, ["[\n---\n]"]),
   (22, ["a:\n [\nb]"]), (23, ["\"\x01\""]), (24, ["\"a\":b", "[a]:b"]), (25, ["a: - b"]),
   (26, ["a: b: c"]), (30, ["'a' b"]), (32, ["--- a: b"]), (33, ["["]), (34, ["[,]"]),
   (35, ["[a\n:]"]), (36, ["&a\n&b", ">\n #\n-"]), (37, ["%TAG\n---"]), (38, ["%TAG ! %zz\n---"]),
   (40, ["|\n \nx"]), (41, ["*a"]), (42, ["?\n :"]), (43, []), (44, ["&"]), (45, ["!<>"]),
   (46, ["!<a"])]

def showAt (i : String) : String :=
  let ts := traces i
  let v := match refusal i with | some (k, n) => s!"refused {k} {n}" | none => "scans"
  s!"{repr i}: {v}, {ts.length} trace(s), member={member i}"

public def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let mut bad := 0
    for (k, ins) in named do
      for i in ins do
        let hit := (refusal i).map (·.1) == some k
        if !hit then bad := bad + 1
        IO.println s!"{if hit then "ok " else "BAD"} {k} {showAt i}"
      if ins.isEmpty then IO.println s!"--  {k} no input found that is refused with it"
    IO.println s!"{named.length} constructors, {bad} input(s) not refused with their constructor"
    return if bad == 0 then 0 else 1
  | "--at" :: rest =>
    for a in rest do
      let i := unescape a
      IO.println (showAt i)
      for t in traces i do IO.println s!"  wf={wf t} {repr t}"
    return 0
  | "--sweep" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 3
    let alpha := (unescape alpha).toList.eraseDups
    let mut raised : Array Nat := Array.replicate 47 0
    let mut mem : Array Nat := Array.replicate 47 0
    let mut names : Array String := Array.replicate 47 ""
    let mut total := 0
    let mut scans := 0
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        total := total + 1
        let i := String.ofList cs
        match refusal i with
        | none => scans := scans + 1
        | some (k, nm) =>
          raised := raised.modify k (· + 1)
          names := names.set! k nm
          if member i then
            if mem[k]! < limit then IO.println s!"MEMBER {k} {nm} {repr i}"
            mem := mem.modify k (· + 1)
    IO.println s!"swept {total} inputs, {scans} scan"
    for k in List.range 47 do
      if raised[k]! > 0 then IO.println s!"  {k} {names[k]!}: refused {raised[k]!}, members {mem[k]!}"
    return 0
  | "--ahead" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 10
    let alpha := (unescape alpha).toList.eraseDups
    let mut total := 0
    let mut one := 0
    let mut states := 0
    let mut bad := 0
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        total := total + 1
        let i := String.ofList cs
        match traces i with
        | [t] =>
          one := one + 1
          for s in walk i do
            states := states + 1
            let ev := (goOut s.tokens.toList []).1
            if !ev.isPrefixOf t then
              bad := bad + 1
              if bad ≤ limit then IO.println s!"AHEAD {repr i} at offset {s.offset}: {repr ev} not a prefix of {repr t}"
        | _ => pure ()
    IO.println s!"swept {total} inputs, {one} with one trace, {states} states, {bad} not a prefix"
    return if bad == 0 then 0 else 1
  | "--key" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 10
    let alpha := (unescape alpha).toList.eraseDups
    let mut total := 0
    let mut r43 := 0
    let mut r43ix := 0
    let mut states := 0
    let mut onLine := 0
    let mut bad := 0
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        total := total + 1
        let i := String.ofList cs
        if (refusal i).map (·.1) == some 43 then
          r43 := r43 + 1
          if r43 ≤ limit then IO.println s!"RAISED 43 {repr i}"
        if refusalIx i == some 43 then
          r43ix := r43ix + 1
          if r43ix ≤ limit then IO.println s!"RAISED 43 (indexed) {repr i}"
        for s in walk i do
          states := states + 1
          if !s.inFlow && s.explicitKeyLine == some s.line then onLine := onLine + 1
          if !keyUp s then
            bad := bad + 1
            if bad ≤ limit then IO.println s!"KEYUP {repr i} at offset {s.offset}"
    IO.println s!"swept {total} inputs: {r43} refused with 43, {r43ix} by the indexed scanner; {states} states, {onLine} on a pending `?`'s line in block context, {bad} break KeyUp"
    return if r43 + r43ix + bad == 0 then 0 else 1
  | _ =>
    IO.println "usage: scansweep | --at INPUT… | --sweep N ALPHABET [LIMIT] | --ahead N ALPHABET [LIMIT] | --key N ALPHABET [LIMIT]"
    return 2
