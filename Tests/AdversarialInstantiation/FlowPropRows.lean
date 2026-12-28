module
public import Tests.AdversarialInstantiation.CompactBehindProp
public meta import Tests.AdversarialInstantiation.CompactBehindProp
public import Tests.AdversarialInstantiation.FlowWalkPrice
public meta import Tests.AdversarialInstantiation.FlowWalkPrice

/-!
# Item 978 — an implicit key behind a property in a flow sequence: the cursor twin against three candidate texts

Behind a property in a sequence, `FlowEntry` reads the key's `:` with a separation that may cross lines; behind the
finished key it reads it on the key's line only.  The candidates are on a copy.  Searches only.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P978
open L4YAML L4YAML.Scanner L4YAML.Surface Tests.TraceEnum P868B
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Proofs.Serialization.TraceOf (skipSep)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)

/-- the readings that stay on the cursor's line -/
def line (p : T) : T := fun a =>
  (p a).filter fun (b, _) => (a.chars.take (a.chars.length - b.chars.length)).all fun c => c != '\n' && c != '\r'

/-- where the candidates differ from the text: behind a property in a sequence's entry with no `?` in front -/
def touched (i : String) (s : ScannerState) : Bool :=
  s.flowLevel != 0 && s.flowStack.toList.getLast? == some true && !flowExplicitOpen i s &&
    match (((realToks s).head?.map (·.val)) : Option YamlToken) with
    | some YamlToken.flowSequenceStart | some YamlToken.flowMappingStart | some YamlToken.flowEntry | some YamlToken.value => false
    | some v => !finished v
    | none => true

/-- 1: the separation in front of the `:` on one line; 2: everything from the cursor through the `:` on one line; 3: 2, and the key
saved at the first property still on the cursor's line -/
def open_ (m : Nat) (ok : Bool) (n : Nat) (c : YamlContext) : T :=
  let node := tseq (oSep n c) (tFlowNode n c)
  let colon : T := tseq (oSep n c) (lift (glit ':'))
  let val := optT node
  let pair := if m == 1 then tseq node (tseq (line colon) val) else tseq (line (tseq node colon)) val
  talt here (talt node (gd (m != 3 || ok) (talt pair (tseq (line colon) val))))

def headM (m : Nat) (s : ScannerState) : T :=
  let n := if (levelsOf s).isEmpty then 0 else topWidth s + 1
  let inner := fun c => match s.flowStack.toList.reverse with
    | top :: r => tseq (tseq (open_ m (keyOk s) n c) (flowTail n c top)) (flowOuter n c r)
    | [] => nope
  talt (tseq (inner .flowIn) fun a => lift sSLComments a ++ (if a.chars.isEmpty || a.col == 0 then [(a, [])] else []))
    (tseq (inner .flowKey) (colonVal (flowStart s).col))

/-- the cursor twin on the text (0) or a candidate -/
def cursorM (m : Nat) (i : String) (s : ScannerState) : Bool :=
  if m == 0 || !touched i s then cursorB i s
  else (tseq (headM m s) (tseq (tails i s (levelsOf s)) rest) (surf i s)).any fun (fin, _) => fin.chars.isEmpty

/-- members then non-members: touched states; on the twin; dropped by candidate 1; admitted; dropped by 2; admitted; dropped by 3; admitted -/
def table (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 16 0
  for i in rows do
    let ss := (P943.states i).filter (touched i)
    if ss.isEmpty then continue
    let o := if (traces i).isEmpty then 8 else 0
    for s in ss do
      let c := cursorM 0 i s; let c₁ := cursorM 1 i s; let c₂ := cursorM 2 i s; let c₃ := cursorM 3 i s
      for (b, j) in [true, c, c && !c₁, !c && c₁, c && !c₂, !c && c₂, c && !c₃, !c && c₃].zipIdx do
        if b then t := t.modify (o + j) (· + 1)
  return t.toList

def arms : List Arm := [.plain, .doubleQuoted, .singleQuoted, .alias, .anchor, .tag, .seqStart, .mapStart]
/-- the index of a step's arm in `arms`; 8 every other arm -/
def armIx (s : ScannerState) : Nat := ((armOf s).map arms.idxOf).getD 8
/-- cell `4 * arm + 2 * (a property in front) + (non-member)`, by text 0 to 3: steps inside flow from a state on the
twin; of them off it behind -/
def fails (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate (36 * 8) 0
  for i in rows do
    let non := (traces i).isEmpty.toNat
    for (s, s') in (steps i).1 do
      if s.flowLevel != 0 then
        let k := 8 * (4 * armIx s + 2 * (!(propsOf s).isEmpty).toNat + non)
        for m in [0, 1, 2, 3] do
          if cursorM m i s then t := (t.modify (k + 2 * m) (· + 1)).modify (k + 2 * m + 1) (· + (!cursorM m i s').toNat)
  return t.toList

/-- the statements proved without membership, each at the steps or states of its own hypotheses, (asked, false):
`blockBare`, `blockProp`, `flowWalk`, `HeadPeel .bare`, `TailPeel`, `Walk .bare` at alias, double and single quoted, `alias_step` -/
def proved (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 18 0
  let put := fun (t : Array Nat) k n x => (t.modify (2 * k) (· + n)).modify (2 * k + 1) (· + x)
  for i in rows do
    for s in P943.states i do
      let q := skipSep (surf i s)
      if q.chars.head?.any (fun ch => ch == '"' || ch == '\'') && cursorB i s then
        let n := if (levelsOf s).isEmpty then 0 else topWidth s + 1
        t := put t (if s.flowLevel != 0 then 2 else (!(propsOf s).isEmpty).toNat) 1 (!P932.opens n q).toNat
    for (s, s') in (steps i).1 do
      if armOf s == some .alias && s.flowLevel == 0 then
        t := put t 8 1 (!(s'.flowLevel == 0 && (propsOf s').isEmpty && parkOf s' == .finished && P930.aliasSpan i s s' &&
          P930.sameOpen i s s')).toNat
  for r in P962.parkRow rows do t := put t 3 (r.getD 0 0 + r.getD 1 0) (r.getD 4 0)
  for r in P971.tailRow rows do t := put t 4 (r.getD 2 0 + r.getD 13 0) (r.getD 10 0 + r.getD 21 0)
  for (r, k) in ((P953.cellRow rows).take 3).zipIdx do
    let c := r.headD []
    t := put t (5 + k) (c.getD 0 0 + c.getD 2 0) (c.getD 1 0 + c.getD 3 0)
  return t.toList

/-- the place of the entry: what stands in front of it, what closes it -/
def places : List (String × String × String) :=
  [("[", "[", "]"), (", in [", "[a, ", "]"), ("{", "{", "}"), (", in {", "{a: b, ", "}"), ("? in [", "[? ", "]"), ("? in {", "{? ", "}"),
   (": in [", "[a: ", "]"), (": in {", "{a: ", "}"), ("[ in [", "[[", "]]"), ("[ in {", "{a: [", "]}")]
def runs : List String := ["", "&x", "!t", "&x !t", "!t &x"]
def keys : List String := ["k", "\"k\"", "'k'", "*a", "[a]", "{a}", "k\n l", "\"k\n l\"", "[a,\n b]", "&y k", "!u k", ""]
def rowsAt (pre post : String) : List String :=
  ["", "- &a b\n- "].flatMap fun f => runs.flatMap fun r => (if r.isEmpty then [""] else [" ", "  ", "\n ", " # c\n "]).flatMap fun g₁ =>
    keys.flatMap fun k => ["", " ", "\n ", " # c\n "].flatMap fun g₂ => [": w", ":", ":w", "", ", z", ": w, z"].map fun t =>
      f ++ pre ++ r ++ g₁ ++ k ++ g₂ ++ t ++ post
/-- a closed collection as the key of a sequence's entry, no property needed -/
def outer : List String := ["[", "[a, ", "[? ", "{", "[&x "].flatMap fun p => ["[a]", "{a}", "[]", "[a,\n b]"].flatMap fun k =>
  ["", " ", "\n ", " # c\n "].flatMap fun g => [": w", ":", ""].flatMap fun t => ["]", "}"].map fun c => p ++ k ++ g ++ t ++ c

/-- one non-member per defect, each losing the twin at a step: the one priced, then the three it does not touch -/
def lost : List String := ["[&x k\n : w]", "[[a]\n : w]", "{&x k # c\n :w}", "[&a b, ? *a :w]"]
#guard lost.all fun i => (traces i).isEmpty && (steps i).1.any fun (s, s') => cursorB i s && !cursorB i s'

end Tests.AdversarialInstantiation.P978
