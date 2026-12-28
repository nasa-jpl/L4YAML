module
public import Tests.AdversarialInstantiation.CursorDependenceView
public meta import Tests.AdversarialInstantiation.CursorDependenceView
public import Tests.AdversarialInstantiation.IndentOpenRows
public import Tests.AdversarialInstantiation.PlainWalkRows
public import Tests.TraceEnum.PerSite
public meta import Lean

/-! Cursor dependence probe: one row of hashes per reached state, and the counts of groups in which a field takes
more than one value.  Values are compared by 62-bit hash; every witness printed is re-read by decidable equality. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.CursorDep
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)

/-- Mixed, so that small numbers and the two booleans do not share a value once the low bits are dropped. -/
def h62 {α : Type} [Hashable α] (a : α) : Nat := (mixHash 0x9e3779b97f4a7c15 (hash a)).toNat >>> 2
def mix (a b : Nat) : Nat := (mixHash (UInt64.ofNat a) (UInt64.ofNat b)).toNat >>> 2
def oneLine (s : String) : String :=
  (((s.replace "\n" " ").replace "  " " ").replace "L4YAML.YamlToken." "").replace "L4YAML.ScalarStyle." ""
def sh {α : Type} [Repr α] (a : α) : String := oneLine (toString (repr a))

/-! ## The fields of the view -/

def noSurf (r : Readings) : Readings := { r with surf := ([], 0) }

/-- name, hash and print of every field of the view -/
def viewCols : List (String × (View → Nat) × (View → String)) :=
  [("offset", (h62 ·.raw.offset), (sh ·.raw.offset)), ("line", (h62 ·.raw.line), (sh ·.raw.line)),
   ("col", (h62 ·.raw.col), (sh ·.raw.col)), ("flowLevel", (h62 ·.raw.flowLevel), (sh ·.raw.flowLevel)),
   ("flowStack", (h62 ·.raw.flowStack), (sh ·.raw.flowStack)), ("indents", (h62 ·.raw.indents), (sh ·.raw.indents)),
   ("tokens.val", (h62 ·.raw.vals), (sh ·.raw.vals)), ("tokens.pos", (h62 ·.raw.poss), (sh ·.raw.poss)),
   ("simpleKey.possible", (h62 ·.raw.keyPossible), (sh ·.raw.keyPossible)),
   ("simpleKey.pos.line", (h62 ·.raw.keyLine), (sh ·.raw.keyLine)),
   ("simpleKey.pos.col", (h62 ·.raw.keyCol), (sh ·.raw.keyCol)),
   ("levelsOf", (h62 ·.readings.levels), (sh ·.readings.levels)),
   ("topWidth", (h62 ·.readings.topWidth), (sh ·.readings.topWidth)),
   ("parkOf", (h62 ·.readings.park), (sh ·.readings.park)),
   ("propsOf.isEmpty", (h62 ·.readings.propsEmpty), (sh ·.readings.propsEmpty)),
   ("keyOk", (h62 ·.readings.keyOk), (sh ·.readings.keyOk)),
   ("key col under keyOk", (h62 ·.readings.keyColOk), (sh ·.readings.keyColOk)),
   ("blank (charBefore)", (h62 ·.readings.blank), (sh ·.readings.blank)),
   ("next (surf)", (h62 ·.readings.next), (sh ·.readings.next)),
   ("explicitKey at top", (h62 ·.readings.explicitTop), (sh ·.readings.explicitTop)),
   ("level tails (explicitOpen)", (h62 ·.readings.levelTails), (sh ·.readings.levelTails)),
   ("flowStart.col", (h62 ·.readings.flowStartCol), (sh ·.readings.flowStartCol)),
   ("jsonLast", (h62 ·.readings.jsonLast), (sh ·.readings.jsonLast)),
   ("flowExplicitOpen", (h62 ·.readings.flowExplicitOpen), (sh ·.readings.flowExplicitOpen)),
   ("last real token", (h62 ·.readings.lastReal), (sh ·.readings.lastReal)),
   ("Pending", (h62 ·.readings.pending), (sh ·.readings.pending)),
   ("surf", (h62 ·.readings.surf), (sh ·.readings.surf)),
   ("rewind's view", (h62 ·.start), (sh ·.start)),
   ("rewind's view less surf", (fun v => h62 (v.start.map fun (a, b) => (a, noSurf b))),
      (fun v => sh (v.start.map fun (a, b) => (a, noSurf b)))),
   ("view less surf", (fun v => h62 (v.raw, noSurf v.readings, v.start.map fun (a, b) => (a, noSurf b))), fun _ => "…"),
   ("view", (h62 ·), fun _ => "…")]

/-! ## Every field of `ScannerState` -/

def hTok (t : Positioned YamlToken) : Nat := h62 (t.val, t.pos, t.endPos)
def hKey (k : SimpleKeyState) : Nat := h62 (k.possible, k.tokenIndex, k.pos, k.endLine)

def stateCols : List (String × (ScannerState → Nat)) :=
  [("input", (h62 ·.input)), ("inputEnd", (h62 ·.inputEnd)), ("offset", (h62 ·.offset)), ("line", (h62 ·.line)),
   ("col", (h62 ·.col)), ("indents", fun s => h62 (s.indents.toList.map fun e => (e.column, e.isSequence))),
   ("pendingKeys", (h62 ·.pendingKeys.toList)), ("flowLevel", (h62 ·.flowLevel)),
   ("tokens", fun s => h62 (s.tokens.toList.map hTok)), ("simpleKey", (hKey ·.simpleKey)),
   ("simpleKeyStack", fun s => h62 (s.simpleKeyStack.toList.map hKey)), ("simpleKeyAllowed", (h62 ·.simpleKeyAllowed)),
   ("needIndentCheck", (h62 ·.needIndentCheck)), ("allowDirectives", (h62 ·.allowDirectives)),
   ("seenYamlDirective", (h62 ·.seenYamlDirective)), ("directivesPresent", (h62 ·.directivesPresent)),
   ("documentEverStarted", (h62 ·.documentEverStarted)), ("flowStack", (h62 ·.flowStack.toList)),
   ("explicitKeyLine", (h62 ·.explicitKeyLine)), ("implicitValueLine", (h62 ·.implicitValueLine)),
   ("docStartLine", (h62 ·.docStartLine)), ("explicitKeyCol", (h62 ·.explicitKeyCol)),
   ("explicitKeyStack", (h62 ·.explicitKeyStack.toList)), ("comments", (h62 ·.comments.toList)),
   ("definedAnchors", (h62 ·.definedAnchors.toList))]

/-- `stateCols` names every field of `ScannerState`, in order. -/
example : stateCols.map (·.1) = state_fields% := by decide

/-! ## Rows -/

def nMeta : Nat := 5
def nComp : Nat := 11
def nView : Nat := viewCols.length
def nState : Nat := stateCols.length
def vAt (k : Nat) : Nat := nMeta + nComp + k
def sAt (k : Nat) : Nat := nMeta + nComp + nView + k

def armIx (s : ScannerState) : Nat :=
  match armOf s with
  | some a => (Arm.all.findIdx (· == a)) + 1
  | none => 0

def statusOf : Except ScanError (Option ScannerState) → Nat
  | .ok (some _) => 0 | .ok none => 1 | .error e => 2 + e.ctorIdx

/-- The states of an input's scan, first to last. -/
def statesOf (i : String) : List ScannerState := let (st, last) := steps i; st.map (·.1) ++ [last]

def member (i : String) : Bool := !(Tests.TraceEnum.traces i).isEmpty

/-- Components of the keys: token values, tokens with both positions, the consumed prefix, the offset, one and
two characters of lookahead, the rest of the cursor's line, the input, the number of tokens, tokens with `pos`
only, the rest of the line up to a comment's `#`. -/
def comps (i : String) (s : ScannerState) : List Nat :=
  let rest := dropBytes i.toList s.offset
  let pre := i.toList.take (i.toList.length - rest.length)
  let lineRest := rest.takeWhile fun c => c != '\n' && c != '\r'
  [h62 (s.tokens.toList.map (·.val)), h62 (s.tokens.toList.map hTok), h62 pre, s.offset, h62 rest.head?,
   h62 (rest.take 2), h62 lineRest, h62 i, s.tokens.size, h62 (s.tokens.toList.map fun t => (t.val, t.pos)),
   h62 (rest.take 3)]

def rowOf (ix : Nat) (i : String) (mem : Bool) (k : Nat) (s : ScannerState) : Array Nat :=
  let v := view i s
  (#[ix, k, mem.toNat, armIx s, statusOf (scanNextToken s)] ++ (comps i s).toArray ++
    (viewCols.map fun c => c.2.1 v).toArray ++ (stateCols.map fun c => c.2 s).toArray)

def rowsOf (inputs : Array String) (lo hi : Nat) : Array (Array Nat) := Id.run do
  let mut out := #[]
  for ix in [lo:hi] do
    let i := inputs[ix]!
    let mem := member i
    for s in statesOf i, k in [0:1000000] do out := out.push (rowOf ix i mem k s)
  return out

def allRows (inputs : Array String) (chunks : Nat := 128) : Array (Array Nat) :=
  let n := inputs.size
  let ts := (List.range chunks).map fun c => Task.spawn fun _ => rowsOf inputs (c * n / chunks) ((c + 1) * n / chunks)
  ts.foldl (fun a t => a ++ t.get) #[]

/-! ## Collisions -/

structure Coll where
  states : Nat := 0
  groups : Nat := 0
  multi : Nat := 0
  /-- per field: groups in which it takes more than one value -/
  hits : Array Nat
  /-- per field: the first pair of rows found, smallest by the two inputs' lengths -/
  wit : Array (Option (Nat × Nat))

/-- Group the selected rows by `key`; per column of `cols`, the groups with more than one value. -/
def collide (rows : Array (Array Nat)) (lens : Array Nat) (sel : Array Nat → Bool) (key : Array Nat → Nat)
    (cols : Array Nat) : Coll := Id.run do
  let mut m : Std.HashMap Nat (Nat × Nat × Nat) := {}
  let mut wit : Array (Option (Nat × Nat)) := Array.replicate cols.size none
  let mut states := 0
  for r in rows, ri in [0:rows.size] do
    if sel r then
      states := states + 1
      let k := key r
      match m[k]? with
      | none => m := m.insert k (ri, 1, 0)
      | some (f, cnt, mask) =>
        let fr := rows[f]!
        let mut mask := mask
        for c in cols, j in [0:cols.size] do
          if fr[c]! != r[c]! then
            mask := mask ||| (1 <<< j)
            let sz := lens[fr[0]!]! + lens[r[0]!]!
            match wit[j]! with
            | some (a, b) => if sz < lens[rows[a]![0]!]! + lens[rows[b]![0]!]! then wit := wit.set! j (some (f, ri))
            | none => wit := wit.set! j (some (f, ri))
        m := m.insert k (f, cnt + 1, mask)
  let mut hits := Array.replicate cols.size 0
  let mut multi := 0
  for (_, (_, cnt, mask)) in m do
    if cnt > 1 then multi := multi + 1
    if mask != 0 then
      for j in [0:cols.size] do
        if mask &&& (1 <<< j) != 0 then hits := hits.modify j (· + 1)
  return { states, groups := m.size, multi, hits, wit }

/-- A key from row columns. -/
def keyOf (cs : List Nat) (r : Array Nat) : Nat := cs.foldl (fun a c => mix a r[c]!) 17

def cAt (k : Nat) : Nat := nMeta + k

/-- The keys: name, what, and the components. -/
def keys : List (String × String × List Nat) :=
  [("K0", "nothing (control)", []),
   ("K1", "token values", [cAt 0]),
   ("K2", "tokens with pos and endPos", [cAt 1]),
   ("K3", "consumed prefix", [cAt 2]),
   ("K4", "K2 and offset", [cAt 1, cAt 3]),
   ("K5", "K3 and 1 character ahead", [cAt 2, cAt 4]),
   ("K6", "K3 and 2 characters ahead", [cAt 2, cAt 5]),
   ("K7", "K3 and the rest of the line", [cAt 2, cAt 6]),
   ("K8", "K2 and K3", [cAt 1, cAt 2]),
   ("K10", "token values with pos only", [cAt 9]),
   ("K11", "K3 and 3 characters ahead", [cAt 2, cAt 10]),
   ("K12", "the input and offset", [cAt 7, cAt 3]),
   ("K9", "input and token count (control)", [cAt 7, cAt 8])]

/-! ## Addition A: is a field of the state a function of other fields? -/

/-- groups by the fields `ks` in which field `f` takes more than one value, and a witness -/
def depCount (rows : Array (Array Nat)) (lens : Array Nat) (f : Nat) (ks : List Nat) : Nat × Option (Nat × Nat) :=
  let c := collide rows lens (fun _ => true) (keyOf (ks.map sAt)) #[sAt f]
  (c.hits[0]!, c.wit[0]!)

/-- Greedy: add the field that leaves the fewest collisions until none is left, then drop every field not needed.
`none` when all the other fields together do not determine `f`. -/
def smallest (rows : Array (Array Nat)) (lens : Array Nat) (f : Nat) : Except (Nat × Option (Nat × Nat)) (List Nat) := Id.run do
  let others := (List.range nState).filter (· != f)
  let (c, w) := depCount rows lens f others
  if c != 0 then return .error (c, w)
  let mut ks : List Nat := []
  for _ in [0:nState] do
    if (depCount rows lens f ks).1 == 0 then break
    let mut best := (0, rows.size + 1)
    for g in others do
      if !ks.contains g then
        let n := (depCount rows lens f (ks ++ [g])).1
        if n < best.2 then best := (g, n)
    ks := ks ++ [best.1]
  for g in ks do
    let ks' := ks.filter (· != g)
    if (depCount rows lens f ks').1 == 0 then ks := ks'
  return .ok ks

/-! ## Addition B: read and write, by arm -/

/-- per arm and field: steps, and steps that change the field -/
def writes (rows : Array (Array Nat)) : Array (Nat × Array Nat) := Id.run do
  let mut t : Array (Nat × Array Nat) := Array.replicate 19 (0, Array.replicate nState 0)
  for ri in [0:rows.size - 1] do
    let r := rows[ri]!
    let r' := rows[ri + 1]!
    if r[3]! != 0 && r'[0]! == r[0]! then
      t := t.modify r[3]! fun (n, a) => (n + 1, Id.run do
        let mut a := a
        for f in [0:nState] do
          if r[sAt f]! != r'[sAt f]! then a := a.modify f (· + 1)
        return a)
  return t

/-- Does the outcome differ in something other than field `f` (status, arm, another field), or in `f` alone while
`f` is not copied by both steps? -/
def differs (f : Nat) (pre1 post1 pre2 post2 : Array Nat) (st1 st2 : Nat) : Bool × Bool :=
  if st1 != st2 then (true, false) else if st1 != 0 then (false, false) else
  let other := (List.range nState).any fun g => g != f && post1[sAt g]! != post2[sAt g]!
  let self := post1[sAt f]! != post2[sAt f]! && !(post1[sAt f]! == pre1[sAt f]! && post2[sAt f]! == pre2[sAt f]!)
  (other, !other && self)

/-- Reached pre-states that agree on every field but `f` and differ on `f`: per arm of the first, the pairs, those
whose outcome differs elsewhere, those whose outcome differs in `f` alone; and the first pair. -/
def readsReached (rows : Array (Array Nat)) (f : Nat) : Array (Nat × Nat × Nat) × Option (Nat × Nat) := Id.run do
  let ks := ((List.range nState).filter (· != f)).map sAt
  let mut m : Std.HashMap Nat Nat := {}
  let mut t : Array (Nat × Nat × Nat) := Array.replicate 19 (0, 0, 0)
  let mut w := none
  for ri in [0:rows.size - 1] do
    let r := rows[ri]!
    if r[3]! != 0 && rows[ri + 1]![0]! == r[0]! then
      let k := keyOf ks r
      match m[k]? with
      | none => m := m.insert k ri
      | some fi =>
        let fr := rows[fi]!
        if fr[sAt f]! != r[sAt f]! then
          let (o, s) := if fr[3]! != r[3]! then (true, false) else differs f fr rows[fi + 1]! r rows[ri + 1]! 0 0
          t := t.modify fr[3]! fun (a, b, c) => (a + 1, b + o.toNat, c + s.toNat)
          if w.isNone then w := some (fi, ri)
  return (t, w)

/-- One field of a reached state changed, the others kept: states no scan need reach. -/
def mutants (s : ScannerState) : List (Nat × ScannerState) :=
  let cs := s.input.toList
  let rest := dropBytes cs s.offset
  let pre := cs.take (cs.length - rest.length)
  let swap (c : Char) : List (Nat × ScannerState) := match rest with
    | x :: r => if x.utf8Size == 1 && x != c then [(0, { s with input := String.ofList (pre ++ c :: r) })] else []
    | [] => []
  let pop {α : Type} (a : Array α) : List (Array α) := if a.isEmpty then [] else [a.pop]
  let opt (o : Option Nat) : Option Nat := if o.isSome then none else some s.line
  swap 'a' ++ swap ' ' ++ swap '\n' ++ swap ':' ++
  [(1, { s with inputEnd := s.inputEnd + 1 }), (1, { s with inputEnd := s.offset }),
   (2, { s with offset := s.offset + 1 }), (2, { s with offset := s.offset - 1 }),
   (3, { s with line := s.line + 1 }), (3, { s with line := s.line - 1 }),
   (4, { s with col := s.col + 1 }), (4, { s with col := 0 }), (4, { s with col := s.col + 2 }),
   (5, { s with indents := s.indents.push { column := s.col, isSequence := false } }),
   (5, { s with indents := s.indents.push { column := s.col, isSequence := true } })] ++
  (if s.indents.size > 1 then [(5, { s with indents := s.indents.pop }),
    (5, { s with indents := s.indents.modify (s.indents.size - 1) fun e => { e with isSequence := !e.isSequence } })] else []) ++
  [(6, { s with pendingKeys := s.pendingKeys.modify (s.pendingKeys.size - 1) opt }),
   (6, { s with pendingKeys := s.pendingKeys.push none }),
   (7, { s with flowLevel := s.flowLevel + 1 }), (7, { s with flowLevel := s.flowLevel - 1 }),
   (8, { s with tokens := s.tokens.push { pos := s.currentPos, val := .placeholder } }),
   (8, { s with tokens := s.tokens.push { pos := s.currentPos, val := .key } })] ++
  ((pop s.tokens).map fun a => (8, { s with tokens := a })) ++
  [(9, { s with simpleKey := { s.simpleKey with possible := !s.simpleKey.possible } }),
   (9, { s with simpleKey := { s.simpleKey with pos := { s.simpleKey.pos with col := s.simpleKey.pos.col + 1 } } }),
   (9, { s with simpleKey := { s.simpleKey with pos := { s.simpleKey.pos with line := s.simpleKey.pos.line + 1 } } }),
   (9, { s with simpleKey := { s.simpleKey with tokenIndex := s.simpleKey.tokenIndex + 1 } }),
   (9, { s with simpleKey := { s.simpleKey with endLine := s.simpleKey.endLine + 1 } }),
   (10, { s with simpleKeyStack := s.simpleKeyStack.push {} })] ++
  ((pop s.simpleKeyStack).map fun a => (10, { s with simpleKeyStack := a })) ++
  [(11, { s with simpleKeyAllowed := !s.simpleKeyAllowed }), (12, { s with needIndentCheck := !s.needIndentCheck }),
   (13, { s with allowDirectives := !s.allowDirectives }), (14, { s with seenYamlDirective := !s.seenYamlDirective }),
   (15, { s with directivesPresent := !s.directivesPresent }),
   (16, { s with documentEverStarted := !s.documentEverStarted }),
   (17, { s with flowStack := s.flowStack.push true }), (17, { s with flowStack := s.flowStack.push false })] ++
  ((pop s.flowStack).map fun a => (17, { s with flowStack := a })) ++
  [(18, { s with explicitKeyLine := opt s.explicitKeyLine }), (19, { s with implicitValueLine := opt s.implicitValueLine }),
   (20, { s with docStartLine := opt s.docStartLine }),
   (21, { s with explicitKeyCol := s.explicitKeyCol + 1 }), (21, { s with explicitKeyCol := s.col }),
   (22, { s with explicitKeyStack := s.explicitKeyStack.push (none, -1) })] ++
  ((pop s.explicitKeyStack).map fun a => (22, { s with explicitKeyStack := a })) ++
  [(23, { s with comments := s.comments.push (s.currentPos, "x") })] ++
  ((pop s.comments).map fun a => (23, { s with comments := a })) ++
  [(24, { s with definedAnchors := s.definedAnchors.push "zz" }), (24, { s with definedAnchors := #[] })]

def stateRow (s : ScannerState) : Array Nat :=
  Array.replicate (nMeta + nComp + nView) 0 ++ (stateCols.map fun c => c.2 s).toArray

/-- Per arm and field over the steps of `inputs[lo:hi]`: mutants tried, outcomes that differ elsewhere, outcomes that
differ in the field alone. -/
def readsMutated (inputs : Array String) (lo hi : Nat) : Array (Array (Nat × Nat × Nat)) := Id.run do
  let mut t : Array (Array (Nat × Nat × Nat)) := Array.replicate 19 (Array.replicate nState (0, 0, 0))
  for ix in [lo:hi] do
    for (s, s') in (steps inputs[ix]!).1 do
      let a := armIx s
      let pre := stateRow s
      let post := stateRow s'
      for (f, m) in mutants s do
        if (stateCols.map fun c => c.2 m) != (stateCols.map fun c => c.2 s) then
          let r := scanNextToken m
          let post2 := match r with | .ok (some x) => stateRow x | _ => #[]
          let (o, sf) := differs f pre post (stateRow m) post2 0 (statusOf r)
          t := t.modify a fun row => row.modify f fun (x, y, z) => (x + 1, y + o.toNat, z + sf.toNat)
  return t

/-! ## Populations -/

/-- Added where a class is thin: flow inside block, explicit keys, several documents, comments, a byte-order mark,
tabs. -/
def addWords : List String :=
  ["a", "- ", "? ", ": ", ":", "\n", "\n  ", " ", "\t", " # c", "# c\n", "[", "]", "{", "}", ",", "---\n", "...\n",
   "%YAML 1.2\n", "\uFEFF", "\"q\"", "'q'", "&x ", "*x", "!t ", "k: ", "|\n", "\r\n"]

def addFronts : List (String × String) :=
  [("k:\n  ", ""), ("&x a\n", ""), ("- &x a\n- ", ""), ("&x k: ", ""), ("- ", ""), ("? a\n: ", ""), ("? ", ""), ("a\n---\n", ""), ("a\n...\n", ""), ("\uFEFF", ""),
   ("# c\n", ""), ("\t", ""), ("k: [", "]"), ("- {", "}"), ("k:\n  - [", "]"), ("? [", "]"), ("- ? {", "}")]

def added : List String :=
  P930.upTo addWords 3 ++ (P930.upTo addWords 2).flatMap fun w =>
    addFronts.flatMap fun (f, c) => if c.isEmpty then [f ++ w] else [f ++ w, f ++ w ++ c]

def pops : List (String × String × (Unit → List String)) :=
  [("944a", "item 944: length ≤ 6 over a\".&|⏎␠", fun _ => _root_.P944.perSitePop 6 "a\".&|\n ".toList),
   ("944b", "item 944: length ≤ 5 over a\"\\␠⏎[,]:", fun _ => _root_.P944.perSitePop 5 "a\"\\ \n[,]:".toList),
   ("1009", "item 1009: the pinned plain population", fun _ => P970.pinned),
   ("stop", "item 1014: directedStop", fun _ => P1014.directedStop),
   ("scalar", "item 1001: directedScalar", fun _ => P1001.directedScalar),
   ("ind", "item 1001: directedInd", fun _ => P1001.directedInd),
   ("non", "item 1005: directedNon", fun _ => P1005.directedNon),
   ("prop", "item 1006: directedProp", fun _ => P1006.directedProp),
   ("dedent", "item 1006: directedDedent", fun _ => P1006.directedDedent),
   ("sweep2", "item 941: the sweep of 2 words", fun _ => P941.sweep 2),
   ("sweep3", "item 941: the sweep of 3 words", fun _ => P941.sweep 3),
   ("flow", "item 930: flowSweep", fun _ => P930.flowSweep),
   ("propsweep", "item 930: propSweep", fun _ => P930.propSweep),
   ("added", "new: flow in block, explicit keys, documents, comments, BOM, tabs", fun _ => added)]

end Tests.AdversarialInstantiation.CursorDep
