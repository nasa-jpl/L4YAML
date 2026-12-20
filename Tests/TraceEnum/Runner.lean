/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.TraceEnum
public import L4YAML

/-!
# `lake exe traceenum`

* `traceenum` — the self-check: the three inputs that refuted `verdict` each have one well-formed
  trace, and a small sweep reports no `ILL`, `MULTI` or `NOTRACE`.  Exit 1 otherwise.
* `traceenum INPUT…` — the traces of each input (`\n`, `\t`, `\r` are unescaped).
* `traceenum --sweep N ALPHABET` — every string of length ≤ `N` over `ALPHABET`, classified
  against `parseYaml`:
  * `ILL`    — accepted, and some trace is ill-formed (a `verdict` candidate);
  * `MULTI`  — accepted, more than one trace (a uniqueness candidate);
  * `NOTRACE`— accepted, no trace (a `trace` candidate, or the mirror is incomplete);
  * `REFUSED`— refused, with a trace and every trace well-formed (a `scans`/`shape` candidate).
  Candidates only: each is to be confirmed in Lean before it is believed.
-/

open Tests.TraceEnum L4YAML

def unescape (a : String) : String :=
  a.replace "\\n" "\n" |>.replace "\\t" "\t" |>.replace "\\r" "\r"

def strs (alpha : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => (strs alpha n).flatMap fun s => alpha.map (· :: s)

def classify (input : String) : Option String :=
  let ts := traces input
  match TokenParser.parseYaml input with
  | .ok _ =>
    if ts.isEmpty then some "NOTRACE"
    else if !ts.all wf then some "ILL"
    else if ts.length > 1 then some "MULTI"
    else none
  | .error e => if !ts.isEmpty && ts.all wf then
      some s!"REFUSED[{((toString (repr e)).splitOn " ").headD ""}]" else none

/-- The inputs that refuted `verdict` before their grammar repairs. -/
def repaired : List String := ["?- *x", "- |\n a- *x", "?\n:*a :"]

def selfCheck : IO UInt32 := do
  let mut bad := 0
  for input in repaired do
    let ts := traces input
    let ok := (TokenParser.parseYaml input).isOk && ts.length == 1 && ts.all wf
    IO.println s!"{if ok then "ok " else "BAD"} {repr input}: {ts.length} trace(s)"
    if !ok then bad := bad + 1
  let alpha := "-: \na*&?".toList
  let mut total := 0
  for k in List.range 5 do
    for cs in strs alpha k do
      total := total + 1
      let input := String.ofList cs
      match classify input with
      | some tag =>
        if !tag.startsWith "REFUSED" then
          IO.println s!"BAD {tag} {repr input}"
          bad := bad + 1
      | none => pure ()
  IO.println s!"swept {total} inputs; {bad} failure(s)"
  return if bad == 0 then 0 else 1

public def main (args : List String) : IO UInt32 := do
  match args with
  | [] => selfCheck
  | "--sweep" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 40
    let alpha := (unescape alpha).toList
    let mut counts : List (String × Nat) := []
    let mut total := 0
    for k in List.range (n.toNat! + 1) do
      for cs in strs alpha k do
        total := total + 1
        let input := String.ofList cs
        if let some tag := classify input then
          let seen := (counts.lookup tag).getD 0
          counts := (tag, seen + 1) :: counts.filter (·.1 != tag)
          if seen < limit then IO.println s!"{tag} {repr input}"
    IO.println s!"swept {total} inputs: {counts}"
    return 0
  | _ =>
    for a in args do
      let input := unescape a
      let ts := traces input
      let verdict := match TokenParser.parseYaml input with
        | .ok _ => "accepted"
        | .error _ => "refused"
      IO.println s!"{repr input}: {verdict}, {ts.length} trace(s)"
      for t in ts do IO.println s!"  wf={wf t} {repr t}"
    return 0
