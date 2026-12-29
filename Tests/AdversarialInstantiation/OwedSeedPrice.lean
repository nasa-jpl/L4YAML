/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.AdversarialInstantiation.FlowWalkProof
public meta import Tests.AdversarialInstantiation.FlowWalkProof

/-!
# Item 940 — `OwedSeed` at the seed of named inputs, member or not, by field

Rows only, nothing proved.  Membership is read by the grammar mirror (`Tests.TraceEnum.traces`) and `Cursor` by
`P868B.cursorB`: NEITHER IS PROVED EQUAL TO ITS `Prop`.  `IndentReplay`, `FlowReplay` and `Pending` are decided as stated.
-/

set_option autoImplicit false

@[expose] public section

namespace Tests.AdversarialInstantiation.P940
open L4YAML L4YAML.Scanner L4YAML.Surface Tests.TraceEnum
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf scanSeed)

def member (i : String) : Bool := !(traces i).isEmpty

/-- One seed: its fields, and what each says there. -/
structure Row where
  input : String
  mem : Bool
  indents : Bool
  flow : Bool
  here : Bool
  start : Bool
  pending : Bool
  frames : Bool
  opened : Bool
  /-- `Cursor`'s park, properties and levels are the ones `Head` reads as the stream's first production -/
  parked : Bool
deriving Repr

def row (i : String) : Row :=
  let s := scanSeed i
  { input := i, mem := member i, indents := decide (IndentReplay s), flow := decide (L4YAML.Proofs.FlowReplay.FlowReplay s)
    here := P868B.cursorB i s, start := P868B.startB i s, pending := decide (Pending s)
    frames := !(levelsOf s).isEmpty, opened := s.flowLevel != 0 || !s.flowStack.isEmpty
    parked := parkOf s == .streamStart && (propsOf s).isEmpty }

/-- A member whose seed is off a field. -/
def Row.refutes (r : Row) : Bool := r.mem && !(r.indents && r.flow && r.here && r.start)

structure Tally where
  members : Nat := 0
  others : Nat := 0
  refuters : Nat := 0
  /-- non-members, by the field that fails -/
  offReplay : Nat := 0
  offHere : Nat := 0
  offStart : Nat := 0
  /-- `here` differs from membership -/
  apart : Nat := 0
  /-- the informative sides of `start`, `indents`, `flow` -/
  pending : Nat := 0
  frames : Nat := 0
  opened : Nat := 0
  unparked : Nat := 0
deriving Repr, BEq

def tally (l : List String) : Tally := l.foldl (init := {}) fun t i =>
  let r := row i
  { members := t.members + r.mem.toNat, others := t.others + (!r.mem).toNat, refuters := t.refuters + r.refutes.toNat
    offReplay := t.offReplay + (!(r.indents && r.flow)).toNat, offHere := t.offHere + (!r.here).toNat
    offStart := t.offStart + (!r.start).toNat, apart := t.apart + (r.here != r.mem).toNat
    pending := t.pending + r.pending.toNat, frames := t.frames + r.frames.toNat, opened := t.opened + r.opened.toNat
    unparked := t.unparked + (!r.parked).toNat }

/-- Members by what stands first. -/
def named : List String :=
  -- nothing, blanks, breaks, comments
  ["", " ", "\t", "\n", "\r", "\r\n", "\n\n", " \n\t\n", "# c", "# c\n", "\n# c\n\n", "\t# c\n", "#", "\n\na", "\t\na", "# c\na",
   -- directives, markers
   "%YAML 1.2\n---", "%YAML 1.2\n--- a\n", "%TAG !e! tag:e,2000:\n---\n!e!x a", "%FOO bar\n---\n", "# c\n%YAML 1.2\n---\n",
   "%YAML 1.2\n%TAG !e! t:\n---\na", "---", "---\n", "--- a", "---\na\n...\n", "--- # c\n", "...", "...\n", "...\n---\na", "a\n...\nb",
   "a\n---\nb", "a\n...\n%YAML 1.2\n---\nb", "---\n---\n", "a\n...\n...\n",
   -- the first character of a node
   "a", "-a", ":a", "?a", "é", "0", "  a", "\ta", "\"a\"", "'a'", "\"a\n b\"", "|\n a\n", ">\n a\n", "|-\n", "&x a", "&x", "!t a", "!", "!!str a",
   "!<t:x> a", "&x !t a", "*x", "[]", "{}", "[a, b]", "{a: b}", "[\n]", "- a", "-", "-\n", "  - a\n  - b", "- - a", "? a", "?", "? a\n: b",
   ": a", ":", "a: b", "a:", "a: b\nc: d", "\"a\": b", "[a]: b", "&x a: b", "&x\na: b", "!t\n- a", "&x : a", "a\nb", "a # c", "a\n# c\n"]

/-- The same inputs behind a byte order mark. -/
def marked : List String := named.map ("\uFEFF" ++ ·)

/-- Non-members, and inputs where the mark stands elsewhere. -/
def refused : List String :=
  ["]", "}", ",", "@", "@a", "`a", "%", "%a", "%YAML 1.2", "%YAML 1.2\n", "%YAML 1.2\na", "%YAML 1.2\n%YAML 1.2\n---\n", "\"a", "'a", "\"\\q\"",
   "[", "{", "[a", "[a]b", "{a", "[a]]", "|a", "| a\n", "&", "& a", "*", "* a", "&x &y a", "&x *a", "- a\nb", "-\ta: b", "a: b: c", "a: - b",
   "\ta: b", "\t- a", "a: b\n c: d", "a\n---b: c", "[---\n]", "\"---\n---\"", "!<", "!<a", "? a\n b: c\n:d", "\u0007", "a\u0007",
   "\uFEFF\uFEFF", "\uFEFF\uFEFFa", " \uFEFF", " \uFEFFa", "\n\uFEFFa", "a\uFEFF", "a\n\uFEFFb", "# c\n\uFEFFa", "---\uFEFF", "--- \uFEFFa", "a\n...\n\uFEFFb"]
def refusedMarked : List String := refused.map ("\uFEFF" ++ ·)

/-- Every string over `cs` of at most `n` characters. -/
def strings (cs : List Char) : Nat → List String
  | 0 => [""]
  | n + 1 => "" :: (strings cs n).flatMap fun t => cs.map fun c => String.singleton c ++ t
def sweep (cs : List Char) (n : Nat) : List String := (strings cs n).eraseDups

/-- The mark with each class of first character. -/
def sweeps : List (List Char × Nat) :=
  [(['\uFEFF', 'a', ' ', '\n', '#'], 5), (['\uFEFF', '-', ' ', '\n', 'a'], 5), (['\uFEFF', '-', '.', '\n'], 6), (['\uFEFF', '%', 'a', '-', '\n'], 5),
   (['\uFEFF', ':', '?', ' ', 'a', '\n'], 4), (['\uFEFF', '&', '!', '*', 'a', ' '], 4), (['\uFEFF', '[', ']', ',', 'a', ':'], 4),
   (['\uFEFF', '"', '\'', '\\', 'a', '\n'], 4), (['\uFEFF', '|', '>', '\n', ' ', 'a'], 4), (['\t', ' ', '\n', '\r', 'a', '#'], 4)]

/-! ## The three goals `OwedSeed` is derived from (`Tests/Guards/Proofs/OwedSeedPrice.lean`), each by its text -/

/-- `OwedSeedPrice.behindMark`, the same text -/
def behindMark : List Char → SurfPos
  | '\uFEFF' :: r => ⟨r, 0⟩
  | cs => ⟨cs, 0⟩
/-- comments, a document and the rest of the stream: what `OwedHere.chain_rest` reads off a `Chain true`, so no
less than the premise of `SeedMark` -/
def streamB (s : SurfPos) : Bool :=
  (tseq (lift (gstar sLComment)) (tseq (topt tAnyDocument) P868B.rest) s).any fun (f, _) => f.chars.isEmpty

structure Goals where
  /-- refuters of `SeedSurf`, `SeedHead` -/
  surf : Nat := 0
  head : Nat := 0
  /-- `SeedMark`: prefix readings whose rest is a stream (behind a mark; without one), readings whose rest is none, refuters -/
  marked : Nat := 0
  bare : Nat := 0
  none : Nat := 0
  mark : Nat := 0
deriving Repr, BEq

def goals (l : List String) : Goals := l.foldl (init := {}) fun t i =>
  let s := scanSeed i
  let b := behindMark i.toList
  let head := parkOf s == .streamStart && (propsOf s).isEmpty && (levelsOf s).isEmpty && s.flowLevel == 0
  let t := { t with surf := t.surf + (surf i s != b).toNat, head := t.head + (!head).toNat }
  (sDocumentPrefix ⟨i.toList, 0⟩).foldl (init := t) fun t p =>
    if streamB p then
      let t := if i.startsWith "\uFEFF" then { t with marked := t.marked + 1 } else { t with bare := t.bare + 1 }
      { t with mark := t.mark + (!(gstar sLComment b).contains p).toNat }
    else { t with none := t.none + 1 }

def swept (f : List String → Bool) : Bool := sweeps.all fun (cs, n) => f (sweep cs n)
def sum (f : Tally → Nat) : Nat := (sweeps.map fun (cs, n) => f (tally (sweep cs n))).sum
/-- the non-members where `here` holds: each starts with two marks -/
def twoMarks (l : List String) : Bool := l.all fun i => let r := row i; r.here == r.mem || (r.here && i.startsWith "\uFEFF\uFEFF")
def quiet (t : Tally) : Bool :=
  t.refuters + t.offReplay + t.offStart + t.pending + t.frames + t.opened + t.unparked == 0
def sound (g : Goals) : Bool := g.surf + g.head + g.mark == 0

/-- item 936's rows, then this item's -/
def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P936.collect
  let state ← IO.mkRef ({ category := "P940" } : Tests.TestCollector)
  check state "P940 N `OwedSeed` on 84 named inputs, each also behind a mark: 83 members each, no refuter, `here` holds at the members alone"
    (tally named == { members := 83, others := 1, offHere := 1 } && tally marked == { members := 83, others := 1, offHere := 1 })
  check state "P940 R on 55 refused inputs, each also behind a mark: 2 members each, no refuter; `here` holds at two non-members, a doubled mark"
    (tally refused == { members := 2, others := 53, offHere := 51, apart := 2 } && tally refusedMarked == { members := 2, others := 53, offHere := 53 })
  check state "P940 S ten sweeps, 26509 inputs, 10807 members: no refuter, no node pending, no level and no flow collection open; `here` holds at 463 non-members, each behind two marks"
    (swept (fun l => quiet (tally l) && twoMarks l) && sum (·.members) == 10807 && sum (·.others) == 15702 && sum (·.apart) == 463)
  check state "P940 G `SeedSurf`, `SeedHead`, `SeedMark` by their texts on all of them: no refuter; `SeedMark` read behind a mark 107 times on the named"
    ([named, marked, refused, refusedMarked].all (sound <| goals ·) && swept (sound <| goals ·) &&
      (goals marked).marked + (goals refusedMarked).marked == 107)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P940
