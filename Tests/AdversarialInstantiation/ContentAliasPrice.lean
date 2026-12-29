module

public import Tests.AdversarialInstantiation.ContentLeftBuild
public meta import Tests.AdversarialInstantiation.ContentLeftBuild

/-!
# Item 931: `noClose_of_aliasOnProp` by its exact text

The hypotheses and the conclusion of the lemma read at every step of a scan, at the state the content
dispatch runs on, and at that state with placeholders appended; beside them the unbounded hypothesis
(`prevRealIdx?`) the lemma does not take.  `closeB` decides the surface claim
off the scanner's cursor; the populations are a search, not a proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P931
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- `∃ sp_mid, SSLComments sp sp_mid` at the cursor of `t`: column 0, or behind the white run a break,
the input's end, or a `#` that a white or column 0 separates. -/
def closeB (t : ScannerState) : Bool :=
  t.col == 0 ||
    let w := skipTrailingSpaces t (t.inputEnd - t.offset + 1)
    match w.peek? with
    | none => true
    | some ch => L4YAML.CharPredicates.isLineBreakBool ch || (ch == '#' && w.offset != t.offset)

/-- `AliasOnProp`'s token hypothesis, the text of the library's definition: `lastRealTokenBefore?`,
what `aliasBehindPropertyPos?` reads (two placeholders at most). -/
def nearB (s : ScannerState) : Bool :=
  match lastRealTokenBefore? s.tokens s.tokens.size with
  | some t => t.val.isNodeProperty
  | none => false

/-- The unbounded text item 927 guessed: `prevRealIdx?`, any run of placeholders. -/
def farB (s : ScannerState) : Bool :=
  match prevRealIdx? s.tokens s.tokens.size with
  | some k => s.tokens[k]!.val.isNodeProperty
  | none => false

/-- `noClose_of_aliasOnProp` at a state whose dispatch of `*` passes in block context: (conclusion
holds, the unbounded hypothesis, the lemma's hypothesis). -/
def at? (s : ScannerState) : Option (Bool × Bool × Bool) :=
  match scanNextToken_dispatchContent s '*' with
  | .ok t => if !t.inFlow && (farB s || nearB s) then some (!closeB t, farB s, nearB s) else none
  | _ => none

def more (s : ScannerState) (n : Nat) : ScannerState :=
  { s with tokens := s.tokens ++ Array.replicate n ⟨s.currentPos, .placeholder, s.currentPos⟩ }

/-- (placeholders appended, in a flow collection, the lemma's reading) at every step dispatching `*`. -/
def rows (r : String) : List (Nat × Bool × Bool × Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken_preprocess s with
    | .ok (some (p, c)) =>
      if c == '*' then
        for n in [0, 1, 2, 3] do
          match at? (more (StreamBridge.adOf p) n) with
          | some x => out := out ++ [(n, p.flowLevel != 0, x)]
          | none => pure ()
      match scanNextToken s with
      | .ok (some t) => s := t
      | _ => fuel := 0
    | _ => fuel := 0
  return out

/-- A tab, a comment, a break before the `:`; a document's start; behind a flow node; the alias's
line refused later. -/
def extra : List String :=
  P927.extra ++ P927.noColon ++
  ["a: &x\n  *x\t\t: c", "a: &x\n  *x # c\n  : d", "a: &x\n  *x #c", "a: &x\n  *x\n  : c", "&x\n*x : c", "&x *x : c",
   "--- &x\n*x : c", "[a]: &x\n  *x : c", "- [a]\n- &x\n  *x : c", "{a: b}: &x\n  *x : c", "a: &x\n  *x : c\n  ]",
   "a: &x\n  *x : c\n b", "a: &x\n  *x : [", "[&x\n *x : c]", "{a: &x\n  *x : c}", "[&x\n *x]", "{&x\n *x : c}",
   "a: &x\n  *x :c", "a: &x\n  *x:", "a: &x\r\n  *x : c", "a: &x\n  *x :", "a: &x\n  *x  "]

/-- Per (class of the input, placeholders appended): (steps reaching the unbounded hypothesis, its
refuters, steps reaching the lemma's hypothesis, its refuters). -/
def tally (rs : List String) : List ((Nat × Nat) × Nat × Nat × Nat × Nat) :=
  let xs := rs.flatMap fun r => let k := P869.cls r; (rows r).map fun x => (k, x)
  [0, 1, 2].flatMap fun k => [0, 1, 2, 3].map fun n =>
    let ys := (xs.filter fun x => x.1 == k && x.2.1 == n).map (·.2.2.2)
    ((k, n), (ys.filter (·.2.1)).length, (ys.filter fun y => y.2.1 && !y.1).length,
      (ys.filter (·.2.2)).length, (ys.filter fun y => y.2.2 && !y.1).length)

/-- A tally without its empty cells. -/
def seen (rs : List String) := (tally rs).filter fun e => e.2.1 != 0

-- The lemma's text (`lastRealTokenBefore?`) has no refuter: it reaches at the scan's own states only,
-- accepted (1170, 162, 20) and refused later (845, 124, 4).  The unbounded text (`prevRealIdx?`) is
-- refuted on refused inputs one placeholder further (2015, 286, 12).  A search, not a proof; the proof
-- is `noClose_of_aliasOnProp`.
#guard seen P926.pop == [((0, 0), 1170, 0, 1170, 0), ((0, 1), 1170, 0, 0, 0), ((0, 2), 1170, 0, 0, 0),
  ((0, 3), 1170, 0, 0, 0), ((2, 0), 845, 0, 845, 0), ((2, 1), 2860, 2015, 0, 0), ((2, 2), 2860, 2015, 0, 0),
  ((2, 3), 2860, 2015, 0, 0)]
#guard seen P918.pop2 == [((0, 0), 162, 0, 162, 0), ((0, 1), 162, 0, 0, 0), ((0, 2), 162, 0, 0, 0),
  ((0, 3), 162, 0, 0, 0), ((2, 0), 124, 0, 124, 0), ((2, 1), 410, 286, 0, 0), ((2, 2), 410, 286, 0, 0),
  ((2, 3), 410, 286, 0, 0)]
#guard seen extra == [((0, 0), 20, 0, 20, 0), ((0, 1), 20, 0, 0, 0), ((0, 2), 20, 0, 0, 0), ((0, 3), 20, 0, 0, 0),
  ((2, 0), 4, 0, 4, 0), ((2, 1), 16, 12, 0, 0), ((2, 2), 16, 12, 0, 0), ((2, 3), 17, 12, 0, 0)]
-- Flow context never reaches the hypotheses: vacuous there, by search only.
#guard seen P928.flowPop == []
#guard (P928.flowPop.length, P926.pop.length, P918.pop2.length, extra.length) == (17640, 39480, 10752, 55)

-- `a: &x⏎  *x`, one to three placeholders appended: a refuter of the unbounded text that does not
-- reach the lemma's hypothesis.  Unappended it is refused at the alias and reaches neither.
#guard rows "a: &x\n  *x" ==
  [(1, false, false, true, false), (2, false, false, true, false), (3, false, false, true, false)]
-- Steps behind more than two placeholders stay owed; no scan of these populations has one.
#guard (P926.pop ++ P918.pop2 ++ extra).all fun r => (rows r).all fun x => x.1 != 0 || (x.2.2.2.1 == x.2.2.2.2)

end Tests.AdversarialInstantiation.P931
