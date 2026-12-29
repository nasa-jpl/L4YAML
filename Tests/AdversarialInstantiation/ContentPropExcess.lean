module

public import Tests.AdversarialInstantiation.ContentRightPrice
public meta import Tests.AdversarialInstantiation.ContentRightPrice

@[expose] public section

/-!
# Item 929 — `PropExcess`: the rows of the conjunct, and the transport from `PropFull sc`

The conjunct of the right-of-level arm of `ContentOwed`, as a decidable mirror on the preprocessed
state, counted at both sides; and `PropFull sc` (what `ContentResidue` reads, before the preprocess)
against it at the same steps.  A search, not a proof.
-/

namespace Tests.AdversarialInstantiation.P929
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The conjunct's text, as the rows read it before the library line; `P287.propExcessB` is the copy
the walk's decider holds (`P287.propExcess_of`). -/
def excessB (sc p : ScannerState) (c : Char) : Bool :=
  !sc.allowDirectives && (c == '&' || c == '!') &&
    match prevRealIdx? p.tokens p.tokens.size with
    | some k => p.tokens[k]!.val.isNodeProperty &&
      (match prevRealIdx? p.tokens k with | some j => p.tokens[j]!.val.isNodeProperty | none => false)
    | none => false

/-- (the conjunct, the walk's stop class or `""`, `PropFull sc` at an anchor or tag, the directives
flag) of every content step at depth 0 right of the level, behind no node. -/
def rows (r : String) : List (Bool × String × Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      match scanNextToken_preprocess s with
      | .ok (some (q, c)) =>
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !P269.nodeLastB s &&
            decide (q.currentIndent < (q.col : Int)) then
          out := out ++ [(excessB s q c, if P287.contentClearB s q c then "" else P914.why s q c,
            (c == '&' || c == '!') && P287.fullB s, s.allowDirectives)]
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return out

/-- The rows' text is the decider's. -/
lemma excessB_eq : excessB = P287.propExcessB := rfl

/-- (accepted, refused) rows that satisfy `f`. -/
def count (rs : List String) (f : Bool × String × Bool × Bool → Bool) : Nat × Nat :=
  rs.foldl (fun a r => let n := ((rows r).filter f).length
    if P869.cls r == 0 then (a.1 + n, a.2) else (a.1, a.2 + n)) (0, 0)

/-- A landing that dedents under the run's mapping, right of an outer level; a run of four; a run
behind a comment; a document's start. -/
def dedent : List String :=
  ["a:\n    b: &x !t\n  &y c: d", "a:\n    b: &x !t\n  &y c", "- a:\n      b: &x\n        !t\n   &y c: d",
   "a:\n  - &x !t\n &y b: c", "a: &x !t\n  &y !u b: c", "a: &x !t # c\n  &y b: c", "--- &x !t\n  &y b: c",
   "a:\n    - b: &x !t\n  !u c"]


-- How many steps reach the conjunct (accepted, refused).
#guard count P918.pop2 (·.1) == (88, 2656)
#guard count P926.pop (·.1) == (3090, 9965)
-- Before the conjunct joined the walk's decider (this file's first commit) the `run-full` stops were
-- (77, 2480) and (1200, 9100), every one at the conjunct.  With it: none, and no stop at the conjunct.
#guard count P918.pop2 (fun x => x.2.1 == "right: run-full") == (0, 0)
#guard count P926.pop (fun x => x.2.1 == "right: run-full") == (0, 0)
#guard count P918.pop2 (fun x => x.1 && x.2.1 != "") == (0, 0)
#guard count P926.pop (fun x => x.1 && x.2.1 != "") == (0, 0)
-- The other side of the conjunct: steps right of the level it does not hold at.
#guard count P918.pop2 (!·.1) == (13988, 23366)
#guard count P926.pop (!·.1) == (66630, 81850)

-- The transport: `PropFull sc` at an anchor or tag gives the conjunct.  Rows it is read at, and counterexamples.
#guard count P918.pop2 (·.2.2.1) == (88, 2656)
#guard count P926.pop (·.2.2.1) == (3090, 9965)
#guard count (P918.pop 3) (·.2.2.1) == (22, 2508)
#guard count P918.pop2 (fun x => x.2.2.1 && !x.1) == (0, 0)
#guard count P926.pop (fun x => x.2.2.1 && !x.1) == (0, 0)
#guard count (P918.pop 3) (fun x => x.2.2.1 && !x.1) == (0, 0)
-- The converse on these rows: no step at the conjunct without `PropFull sc`.
#guard count P918.pop2 (fun x => x.1 && !x.2.2.1) == (0, 0)
#guard count P926.pop (fun x => x.1 && !x.2.2.1) == (0, 0)
-- The directives flag is up at no row of the transport.
#guard count (P918.pop2 ++ P926.pop) (fun x => x.2.2.1 && x.2.2.2) == (0, 0)

-- The dedent rows: (class, rows at the conjunct, rows of the transport, its counterexamples).  The dedenting
-- landings are refused before the step; no row has `PropFull sc` without the conjunct.
#guard dedent.map (fun r => (P869.cls r, ((rows r).filter (·.1)).length, ((rows r).filter (·.2.2.1)).length,
    ((rows r).filter fun x => x.2.2.1 && !x.1).length)) ==
  [(2, 0, 0, 0), (2, 0, 0, 0), (2, 0, 0, 0), (2, 0, 0, 0), (0, 2, 2, 0), (0, 1, 1, 0), (0, 1, 1, 0), (2, 0, 0, 0)]

/-- `n` more key-reservation placeholders behind a state's tokens. -/
def pad (q : ScannerState) : Nat → ScannerState
  | 0 => q
  | n + 1 => let q' := pad q n
    { q' with tokens := q'.tokens.push { q'.tokens[q'.tokens.size - 1]! with val := .placeholder } }

/-- At every step at the conjunct, with `n` more placeholders behind the run: (steps, the conjunct
still holds, the dispatch succeeds, the state behind has the excess, it has a dangling node). -/
def padded (rs : List String) (n : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut out := (0, 0, 0, 0, 0)
  for r in rs do
    let mut s := StreamBridge.scanSeed r
    let mut fuel := (r.utf8ByteSize + 1) * 4
    while fuel > 0 do
      fuel := fuel - 1
      match scanNextToken s with
      | .ok (some t) =>
        match scanNextToken_preprocess s with
        | .ok (some (q, c)) =>
          if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !P269.nodeLastB s &&
              decide (q.currentIndent < (q.col : Int)) && excessB s q c then
            let q' := pad q n
            let (ok, ex, dn) := match scanNextToken_dispatchContent (adOf q') c with
              | .ok t' => (1, if (crossedPropsExcessPos? t'.tokens).isSome then 1 else 0,
                  if (danglingNodePos? t').isSome then 1 else 0)
              | .error _ => (0, 0, 0)
            out := (out.1 + 1, out.2.1 + (if excessB s q' c then 1 else 0), out.2.2.1 + ok,
              out.2.2.2.1 + ex, out.2.2.2.2 + dn)
        | _ => pure ()
        s := t
      | _ => fuel := 0
  return out

-- The scanner's check is not bounded in the placeholders it skips: 0 to 3 more behind the run, every step
-- at the conjunct stays at it, dispatches, and has the excess and a dangling node behind.
#guard [0, 1, 2, 3].all fun n => padded P918.pop2 n == (2744, 2744, 2744, 2744, 2744)
#guard [0, 3].all fun n => padded P926.pop n == (13055, 13055, 13055, 13055, 13055)

end Tests.AdversarialInstantiation.P929
