module

public import Tests.AdversarialInstantiation.OwedLeafCensus
public meta import Tests.AdversarialInstantiation.OwedLeafCensus

/-!
# Item 1000 — `StartRest a`, reach per content arm

Rows only.  A step's arm is `OwedStepSplit.armOf` (the sweeps' twin of `Arm.At`, not proved against it); `Owed` is
read by `P868B.owedB`, a trace's existence by `Tests.TraceEnum.traces`: searches, none proved against its `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1000
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps upTo)
open Tests.AdversarialInstantiation.P941 (restAt)

/-- the last real token in front, under `StartRest`'s hypotheses: 0 the stream's start, 1 `---`, 2 `...`, 3 a
directive, 4 a scalar, 5 an alias, 6 a flow closer, 7 any other, 8 none -/
def front (s : ScannerState) : Nat :=
  match (realToks s).head?.map (·.val) with
  | none => 8
  | some v => match v with
    | YamlToken.streamStart => 0 | YamlToken.documentStart => 1 | YamlToken.documentEnd => 2
    | YamlToken.versionDirective .. | YamlToken.tagDirective .. => 3
    | YamlToken.scalar .. => 4 | YamlToken.alias _ => 5
    | YamlToken.flowSequenceEnd | YamlToken.flowMappingEnd => 6
    | _ => 7

/-- words that reach an alias behind a finished node, a marker and the stream's start, the anchor defined or not -/
def aliasWords : List String :=
  ["*x", " : ", ": ", ":", "\n", " ", "a", "- ", "? ", "---", "...", " # c", "\"q\"", "[", "]", ",", "{", "}", "&x "]

def aliasFronts : List (String × String) :=
  [("", ""), ("&x a: b\n", ""), ("--- &x a\n...\n", ""), ("&x a: b\n? c\n", ""), ("- &x a\n- b\n", ""),
   ("&x [a]: b\n", ""), ("&x a:\n  b: c\n", ""), ("\uFEFF&x a: b\n", ""), ("[&x a, b]: c\n", ""), ("{&x a: ", "}")]

def aliasSweep (n : Nat) : List String := (upTo aliasWords n).flatMap fun w =>
  aliasFronts.flatMap fun (f, c) => if c.isEmpty then [f ++ w] else [f ++ w, f ++ w ++ c]

/-- per content arm: steps of the arm at members; those with `StartRest`'s two hypotheses; those also on `Owed`'s
twin in front (the lemma's domain); a node pending behind; the start twin false behind; a placeholder or a block
end last in front; then the domain by `front` (9 columns). -/
def reachRow (rows : List String) : List (List Nat) := Id.run do
  let arms := L4YAML.Tests.Guards.OwedStart.content
  let mut t : Array (Array Nat) := Array.replicate arms.length (Array.replicate 15 0)
  for i in rows do
    if !(Tests.TraceEnum.traces i).isEmpty then
      for (s, s') in (steps i).1 do
        if let some a := (armOf s).bind fun a => arms.idxOf? a then
          t := t.modify a (·.modify 0 (· + 1))
          if restAt s then
            t := t.modify a (·.modify 1 (· + 1))
            if P868B.owedB i s then
              t := t.modify a fun r => ((((r.modify 2 (· + 1)).modify 3 (· + (decide (Pending s')).toNat)).modify 4
                (· + (!P868B.startB i s').toNat)).modify 5
                (· + (s.tokens.toList.getLast?.any (!isReal ·)).toNat)).modify (6 + front s) (· + 1)
  return t.toList.map (·.toList)

/-- the same steps at NON-members (no trace): steps with the two hypotheses; those on `Owed`'s twin in front; a node
pending behind; the start twin false behind. -/
def outRow (rows : List String) : List (List Nat) := Id.run do
  let arms := L4YAML.Tests.Guards.OwedStart.content
  let mut t : Array (Array Nat) := Array.replicate arms.length (Array.replicate 4 0)
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty then
      for (s, s') in (steps i).1 do
        if let some a := (armOf s).bind fun a => arms.idxOf? a then
          if restAt s then
            t := t.modify a fun r => (((r.modify 0 (· + 1)).modify 1 (· + (P868B.owedB i s).toNat)).modify 2
              (· + (decide (Pending s')).toNat)).modify 3 (· + (!P868B.startB i s').toNat)
  return t.toList.map (·.toList)

/-- the first `n` inputs with a step of arm `a` in the lemma's domain whose `front` is `k`; `mem` picks members -/
def witness (rows : List String) (a : Arm) (k : Nat) (mem : Bool) (bad : Bool := false) (n : Nat := 4) : List String :=
  (rows.filter fun i => (Tests.TraceEnum.traces i).isEmpty != mem && (steps i).1.any fun (s, s') =>
    armOf s == some a && restAt s && P868B.owedB i s && front s == k && (!bad || !P868B.startB i s')).take n

end Tests.AdversarialInstantiation.P1000
