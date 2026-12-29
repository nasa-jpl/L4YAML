module

public import Tests.AdversarialInstantiation.TokenSurfSample
import all Tests.AdversarialInstantiation.TokenSurfSample
import all Tests.AdversarialInstantiation.SlotTokenRows
public meta import Tests.AdversarialInstantiation.TokenSurfSample

/-!
# Item 988 — is the grammar's `sp_key` the saved key's position?  (item 987's step (0), `keySurf`, folded in)

Tests only; no library edit.  Item 987's prediction V0 (`keySurf` compiles in at most 30 lines and does not close
B′'s lack (1)) HELD.  Item 988's predictions, committed before its row is read:
* W1: at asked steps, a position other than the saved key's from which `[96]` properties parse up to the cursor
  exists whenever two properties stand in line in front of the cursor (the later property's own position), at
  members and non-members; without the column shadow the row is inhabited.
* W2: with the column shadow (`col = simpleKey.pos.col`) a candidate remains only where the saved key is on an
  earlier line at the cursor line's first property's column (`&x⏎&y !u b: c` shapes); none at a `kept` row.
* W3: the witness is NOT DECIDED within 60 lines (a full `TKeyFramesOn true` needs `TSLYamlStream` and the
  entry's resume frames).
* W4: `sc.input = input` on `ScanPrefix`: no lemma found by `exact?`.
-/

namespace Tests.AdversarialInstantiation.P988

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.KeySlot L4YAML.Proofs.CouplingBridge
open Tests.AdversarialInstantiation.P983

/-- (0) From `TokenSurf` and `kept_along`: on a scan prefix with the key possible and `simpleKeyAllowed = false`,
the saved key's offset is a prefix's byte size.  Read of `Kept` / `Filled` / `SlotOf` (quoted in full in
`P986.phSlot`'s docstring): the first conjunct of `Kept` at the current key, `Filled`'s size bound, and the
slot's `t.pos = k.pos`; unused: `t.val ≠ .key`, `Past k.pos s.currentPos`, the tokens behind the slot, the
stack's keys (none of them is about the slot's position). -/
lemma keySurf (hT : TokenSurf) {input : String} {sc : ScannerState} (path : ScanPrefix input sc)
    (hk : sc.simpleKey.possible = true) (ha : sc.simpleKeyAllowed = false) :
    ∃ pre suf, input.toList = pre ++ suf ∧ listByteSize pre = sc.simpleKey.pos.offset := by
  obtain ⟨hs, hlt⟩ := ((kept_along path).1 hk).resolve_right (by simp [ha])
  unfold SlotOf at hs
  split at hs
  · rename_i h; simp at h; omega
  · rename_i t ts h
    have hm : t ∈ sc.tokens.toList := List.mem_of_mem_drop (h ▸ List.mem_cons_self)
    rw [← hs.1]; exact hT path t hm
#print axioms keySurf

open L4YAML.TokenParser Tests.AdversarialInstantiation.P961 Tests.AdversarialInstantiation.P975

/-- Character boundaries `(offset, line, col)` of the input in front of byte offset `stop`. -/
def bounds (input : String) (stop : Nat) : List (Nat × Nat × Nat) := Id.run do
  let mut out := []
  let mut off := 0
  let mut line := 0
  let mut col := 0
  for ch in input.toList do
    if off < stop then
      out := (off, line, col) :: out
      off := off + ch.utf8Size
      if ch == '\n' then line := line + 1; col := 0 else col := col + 1
  return out.reverse

/-- (1) One row per asked step (item 975's filter): the positions OTHER than the saved key's from which `[96]`
properties (`tProperties 0 .blockKey`, the twin; a search) read up to `sc`'s cursor, split by the column shadow
`col = sc.simpleKey.pos.col` and by whether the candidate is behind the saved key; and whether the saved key's
own position reads (`key`); `gram` is item 975's mark at `s'`, `L` B′'s landing side (the row is residue). -/
def candRows (input : String) : List String :=
  (steps input).zipIdx.filterMap fun ((sc, s'), n) =>
    match scanNextToken_preprocess sc with
    | .ok (some (p, c)) =>
      let content := (match scanNextToken_dispatchFlowIndicators (adOf p) c with | .ok (some _) => false | _ => true) &&
        (match scanNextToken_dispatchBlockIndicators (adOf p) c with | .ok none => true | _ => false) &&
        !atDocumentStart p && !atDocumentEnd p
      if sc.flowLevel == 0 && (c == '&' || c == '!') && content && keyNec sc then
        let rest := (P944.posAt input sc.offset sc.col).chars.length
        let reads := fun (o cl : Nat) => (Tests.TraceEnum.tProperties 0 .blockKey (P944.posAt input o cl)).any
          fun (q, _) => q.chars.length == rest
        let k := sc.simpleKey.pos
        let cs := (bounds input sc.offset).filter fun (o, _, cl) => o != k.offset && reads o cl
        let colC := cs.filter fun (_, _, cl) => cl == k.col
        some s!"{accOf input} | {n} | {if reads k.offset k.col then "key" else "nokey"} cand={cs.length} col={colC.length}{
          if cs.any (fun (o, _, _) => o < k.offset) then " FRONT" else ""}{if gramB input sc s' then " gram" else ""}{
          if decide (sc.line < p.line) || sc.col == 0 || p.offset == sc.offset then " L" else ""}"
      else none
    | _ => none

def candTally (ins : List String) : List (String × Nat) :=
  tallyOf (fun i => (candRows i).map fun r => match r.splitOn " | " with | [a, _, c] => a ++ " " ++ c | _ => r) ins
def expectedCand : List (String × Nat) :=
  [("acc key cand=0 col=0 L", 1288), ("acc key cand=0 col=0 gram", 2066), ("acc key cand=1 col=0 L", 320),
   ("ref key cand=0 col=0 L", 1704), ("ref key cand=0 col=0 gram", 2307), ("ref key cand=1 col=0 L", 448)]
#guard ["&a !t x: y", "! &x : b", "- &a !t x: y"].all fun i => (candRows i).all (·.endsWith "key cand=0 col=0 gram")
#guard candRows in2 == ["acc | 3 | key cand=0 col=0 gram", "acc | 4 | key cand=1 col=0 L", "acc | 5 | key cand=0 col=0 gram"]

/-- (4) `sc.input = input` on a scan prefix: found by build (`exact?`), in the tests tree, not the library. -/
example {input : String} {sc : ScannerState} (path : ScanPrefix input sc) : sc.input = input :=
  Tests.Guards.OwedHere.input_of_prefix path

public def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P986.collect
  let state ← IO.mkRef ({ category := "P988" } : Tests.TestCollector)
  check state "P988 no `sp_key` candidate off the saved key at a step B′ speaks of (8,133 asked steps)" (candTally (pop ++ popLine) == expectedCand)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P988
