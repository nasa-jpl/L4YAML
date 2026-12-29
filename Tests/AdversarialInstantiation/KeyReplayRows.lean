module

public import Tests.AdversarialInstantiation.PlainCorrectedRows
public meta import Tests.AdversarialInstantiation.PlainCorrectedRows

/-! Item 1026: the fold of the candidate and its rows, read before anything is proved.  `keyStep`, `keyOf` and
`KeyReplay` are the constants the candidate states (`KeyReplay.lean`); every statement column evaluates them, the last
through `decide`.  Two columns are twins no lemma ties: `slotOf` (`KeySlot.SlotOf`, a `Prop` of the library) and
`keyIx` (the fold with the token's index in place of its position).  Not a gate. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1026R
open L4YAML L4YAML.Scanner Tests.TraceEnum
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation

/-- The saved key the tokens leave, and the ones of the enclosing flow collections, innermost first. -/
abbrev KeyAcc := Option YamlPos × List (Option YamlPos)

/-- One token: a placeholder saves a key at its position; `?`, `:`, `,`, a document marker and a block scalar leave
none; a flow open sets the saved key aside and a flow close takes it back. -/
def keyStep (a : KeyAcc) (t : Positioned YamlToken) : KeyAcc :=
  match t.val with
  | .placeholder => (some t.pos, a.2)
  | .key | .value | .flowEntry | .documentStart | .documentEnd => (none, a.2)
  | .scalar _ .literal | .scalar _ .folded => (none, a.2)
  | .flowSequenceStart | .flowMappingStart => (none, a.1 :: a.2)
  | .flowSequenceEnd | .flowMappingEnd => (a.2.head?.join, a.2.tail)
  | _ => a

/-- The saved key of a token array. -/
def keyOf (ts : Array (Positioned YamlToken)) : Option YamlPos := (ts.foldl keyStep (none, [])).1

/-- The candidate's conclusion: `simpleKey.possible` and `simpleKey.pos` are `keyOf` of the tokens. -/
def KeyReplay (s : ScannerState) : Prop :=
  s.simpleKey.possible = (keyOf s.tokens).isSome ∧ s.simpleKey.pos = (keyOf s.tokens).getD default

instance (s : ScannerState) : Decidable (KeyReplay s) := by unfold KeyReplay; infer_instance

/-- twin of `keyOf` on indices: the index of the placeholder the fold saves -/
def keyIx (ts : Array (Positioned YamlToken)) : Option Nat :=
  ((ts.toList.zip (List.range ts.size)).foldl (fun (a : Option Nat × List (Option Nat)) (t, k) =>
    match t.val with
    | .placeholder => (if a.1.isSome && ts[k - 1]?.map (·.val) == some .placeholder && a.1 == some (k - 1) then a.1 else some k, a.2)
    | .key | .value | .flowEntry | .documentStart | .documentEnd => (none, a.2)
    | .scalar _ .literal | .scalar _ .folded => (none, a.2)
    | .flowSequenceStart | .flowMappingStart => (none, a.1 :: a.2)
    | .flowSequenceEnd | .flowMappingEnd => (a.2.head?.join, a.2.tail)
    | _ => a) (none, [])).1

def past (p q : YamlPos) : Bool := p.line < q.line || (p.line == q.line && p.col < q.col)

/-- twin of `KeySlot.SlotOf` -/
def slotOf (s : ScannerState) (k : SimpleKeyState) : Bool :=
  match s.tokens.toList.drop (k.tokenIndex + 2) with
  | [] => s.currentPos == k.pos
  | t :: ts => t.pos == k.pos && t.val != .key && past k.pos s.currentPos &&
      ts.all fun u => past k.pos u.pos && u.pos.line ≤ s.line

def cols : Nat := 22

/-- the states a scan of `i` reaches: the first of every pair of `P930.steps`, then the state the loop stops at -/
def reached (i : String) : List ScannerState := let (ps, last) := steps i; ps.map (·.1) ++ [last]

/-- the preprocessed states behind the reached ones -/
def landings (i : String) : List ScannerState := (reached i).filterMap fun s =>
  match scanNextToken_preprocess s with | .ok (some (p, _)) => some p | _ => none

/-- rows members then non-members.  Columns: 0 inputs; 1 reached states; 2 `possible` is not the fold's; 3 `pos` is
not the fold's; 4 `KeyReplay` false; 5 preprocessed states; 6, 7, 8 the same three there; 9 reached states with a
possible key; 10 of them, the token at `tokenIndex` is not a placeholder at `pos`; 11 `tokenIndex` is not `keyIx`;
12 `slotOf` false (the exception of `KeySlot` taken); 13 `pos.line` is not the cursor's line; 14 preprocessed states
with a key allowed outside flow; 15 of them, `keyOf` is not the cursor; 16 a last state where the scanner errs;
17 one where the scan ends; 18 one where a step still follows; 19 inputs with no step; 20 reached states with no key
possible; 21 of them, `pos` is not `default`. -/
def row (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate cols 0)
  let mut w : Array String := Array.replicate cols ""
  for i in rows do
    let mem := !(traces i).isEmpty
    let (ps, last) := steps i
    let rs := reached i
    let ls := landings i
    let cnt (xs : List ScannerState) (f : ScannerState → Bool) : Nat := (xs.filter f).length
    let badP (s : ScannerState) : Bool := s.simpleKey.possible != (keyOf s.tokens).isSome
    let badQ (s : ScannerState) : Bool := s.simpleKey.pos != (keyOf s.tokens).getD default
    let badR (s : ScannerState) : Bool := !decide (KeyReplay s)
    let ks := rs.filter (·.simpleKey.possible)
    let as := ls.filter fun p => p.simpleKeyAllowed && !p.inFlow
    let (e, n, f) := match scanNextToken last with
      | .error _ => (1, 0, 0) | .ok none => (0, 1, 0) | .ok (some _) => (0, 0, 1)
    let ns := rs.filter (!·.simpleKey.possible)
    let fs := [1, rs.length, cnt rs badP, cnt rs badQ, cnt rs badR, ls.length, cnt ls badP, cnt ls badQ, cnt ls badR,
      ks.length,
      cnt ks fun s => s.tokens[s.simpleKey.tokenIndex]?.map (fun t => (t.val, t.pos)) != some (.placeholder, s.simpleKey.pos),
      cnt ks fun s => keyIx s.tokens != some s.simpleKey.tokenIndex,
      cnt ks fun s => !slotOf s s.simpleKey,
      cnt ks fun s => s.simpleKey.pos.line != s.line,
      as.length, cnt as fun p => keyOf p.tokens != some p.currentPos,
      e, n, f, if ps.isEmpty then 1 else 0, ns.length, cnt ns fun s => s.simpleKey.pos != default]
    t := t.modify (if mem then 0 else 1) fun c => c.zipWith (· + ·) fs.toArray
    for (b, k) in fs.zip (List.range cols) do
      if b != 0 && k ≥ 2 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

/-- a pair of inputs: 0 pairs of reached states (one of each) with the same tokens; 1 of them, a different
`possible` or `pos`; 2 a different cursor line; 3 a different `possible && pos.line == line`; 4, 5 `KeyReplay` false
at a reached, at a preprocessed state of either; 6 whether the two last states have the same tokens -/
def pair (i j : String) : List Nat :=
  let same := ((reached i).flatMap fun a => (reached j).map fun b => (a, b)).filter fun (a, b) => a.tokens == b.tokens
  let ok (s : ScannerState) : Bool := s.simpleKey.possible && s.simpleKey.pos.line == s.line
  let bad (xs : List ScannerState) : Nat := (xs.filter fun s => !decide (KeyReplay s)).length
  [same.length,
    (same.filter fun (a, b) => a.simpleKey.possible != b.simpleKey.possible || a.simpleKey.pos != b.simpleKey.pos).length,
    (same.filter fun (a, b) => a.line != b.line).length,
    (same.filter fun (a, b) => ok a != ok b).length,
    bad (reached i) + bad (reached j), bad (landings i) + bad (landings j),
    if (steps i).2.tokens == (steps j).2.tokens then 1 else 0]

/-- the four pairs every statement on the consumed input or the saved key's line is read on -/
def pairs : List (String × String) := [(":", "::"), ("a\na", "a a"), ("a", "a "), ("? : a", "? ::")]

def main (args : List String) : IO Unit := do
  let pop := if args.head? == some "flow" then P930.flowSweep else P1015R.popOf (args.getD 1 "0").toNat! (args.getD 0 "new")
  if args.head? == some "pairs" then
    for (i, j) in pairs do IO.println s!"  {i.quote} {j.quote} {pair i j}"
    return
  let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => row x).map (·.get)
  let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate 2 (List.replicate cols 0))
  let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
    (List.replicate cols "")
  IO.println s!"keyreplay {args} {pop.length}"
  IO.println s!"  member: {r.getD 0 []}"
  IO.println s!"  non-member: {r.getD 1 []}"
  IO.println s!"  witnesses {w.map String.quote}"
end Tests.AdversarialInstantiation.P1026R
