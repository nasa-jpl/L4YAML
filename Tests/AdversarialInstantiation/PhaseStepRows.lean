module

public import Tests.AdversarialInstantiation.PhaseRows
public meta import Tests.AdversarialInstantiation.PhaseRows
public import L4YAML.Proofs.Serialization.TokenEvents
public meta import L4YAML.Proofs.Serialization.TokenEvents

/-!
# Item 1060 — the `Phase` mirror across the overwriting step and behind directives, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.  Uses item 1059's `checkP`, `phase`, `variants`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1060
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation.P1037 Tests.AdversarialInstantiation.P1039 Tests.AdversarialInstantiation.P1059

def kd (ts : Array PT) : Array YamlToken := ts.map (·.val)
def isPh (ts : Array PT) (k : Nat) : Bool := (ts[k]?.map (·.val)) == some .placeholder
/-- the first slot a step changed -/
def firstChanged (s s' : ScannerState) : Option Nat :=
  (List.range s.tokens.size).find? fun k => (s.tokens[k]?.map (·.val)) != (s'.tokens[k]?.map (·.val))
/-- the first slot of the pair a step overwrote: the changed slot when it took `blockMappingStart`, else the one before -/
def pairOf (s s' : ScannerState) : Option Nat := (firstChanged s s').map fun c =>
  if (s'.tokens[c]?.map (·.val)) == some .blockMappingStart then c else c - 1
/-- the last reserved pair of an array -/
def lastPair (ts : Array PT) : Option Nat := (List.range ts.size).reverse.find? fun k => isPh ts k && isPh ts (k + 1)
/-- the array with the pair at `k` read as `xs`, the other placeholders dropped -/
def readAt (ts : Array PT) (k : Nat) (xs : List YamlToken) : Array PT :=
  real (ts.extract 0 k) ++ (xs.toArray.map fun x => { ts[k]! with val := x }) ++ real (ts.extract (k + 2) ts.size)
/-- the reading of the old array the step makes: `blockMappingStart` `key` when the indentation stack grows -/
def stepReading (s s' : ScannerState) (k : Nat) : Array PT :=
  readAt s.tokens k (if s'.indents.size > s.indents.size then [.blockMappingStart, .key] else [.key])
def spineOf : Res → Option (List Nat) | .opn sp => some (sp.map (·.ctorIdx)) | _ => none
def common : List Nat → List Nat → Nat
  | a :: l, b :: m => if a == b then common l m + 1 else 0
  | _, _ => 0

/-- the overwriting steps: (steps, overwriting, the step's reading followed by `value` not the new array, pair not
the last reserved pair, old reading or new array not open, flow frames differing, block frames differing, spines
equal by constructor, a tail of more than two symbols on either side) -/
def atOver (l : List String) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat := l.foldl (fun acc i =>
  (P930.steps i).1.foldl (fun (n, ow, na, nl, no, ff, bf, eq, tl) (s, s') =>
    match pairOf s s' with
    | none => (n + 1, ow, na, nl, no, ff, bf, eq, tl)
    | some k =>
      let v := stepReading s s' k
      let b := real s'.tokens
      let p := phase v
      let p' := phase b
      let (op, e, t) := match spineOf p, spineOf p' with
        | some S, some S' => let c := common S S'; (true, S == S', S.length - c > 2 || S'.length - c > 2)
        | _, _ => (false, false, false)
      (n + 1, ow + 1, na + (kd v ++ #[YamlToken.value] != kd b).toNat, nl + (lastPair s.tokens != some k).toNat,
        no + (!op).toNat, ff + (flowFrames p != flowFrames p').toNat, bf + (blockFrames p != blockFrames p').toNat,
        eq + e.toNat, tl + t.toNat)) acc) (0, 0, 0, 0, 0, 0, 0, 0, 0)

/-- the first inputs with an overwriting step of the given defect (0 not an append, 1 pair not last, 2 not open,
3 frames, 4 long tail) -/
def witOver (d : Nat) (l : List String) : List String := (l.filter fun i => (P930.steps i).1.any fun (s, s') =>
  match pairOf s s' with
  | none => false
  | some k =>
    let v := stepReading s s' k
    let b := real s'.tokens
    let p := phase v
    let p' := phase b
    match d with
    | 0 => kd v ++ #[YamlToken.value] != kd b
    | 1 => lastPair s.tokens != some k
    | 2 => spineOf p == none || spineOf p' == none
    | 3 => flowFrames p != flowFrames p' || blockFrames p != blockFrames p'
    | _ => match spineOf p, spineOf p' with
      | some S, some S' => let c := common S S'; S.length - c > 2 || S'.length - c > 2
      | _, _ => false).take 8

def flowKeys : List String := ["[a]: b", "{a: b}: c", "[a, [b]]: c", "[[a]]: b", "{a: [b]}: c", "[a]: [b]: c", "- [a]: b",
  "x:\n  [a]: b", "[a: b]", "[[a]: b]", "{[a]: b}", "{a: b, [c]: d}", "[a, b: c]", "[{a: b}: c]", "&x [a]: b", "? [a]\n: b"]
def piecesC4 : List String := sweep piecesC 4 ++ flowKeys

/-- every maximal run of directives has its `%TAG` handles distinct -/
def handlesUnique (ts : Array PT) : Bool := Id.run do
  let mut ok := true
  let mut i := 0
  for p in [0:ts.size + 1] do
    if !isDirective (tok ts p) then
      if i < p then ok := ok && decide (DirectiveHandlesUnique ts i p)
      i := p + 1
  return ok
def allFail (s : ScannerState) : Bool := (variants s.tokens).all fun v => isFail (phase v)

def piecesD : List String := ["%YAML 1.2\n", "%TAG !a! x\n", "%TAG !b! y\n", "---\n", "...\n", "a\n", "!a!t "]
def insD : List String := sweep piecesD 4

/-- the directive sweep: (inputs, scans, scans with a repeated handle; of those: `checkTokenGrammar`, accepted by
the parser, a state failing under every reading, the first such state ending in `documentStart`; of the scans with
unique handles: states failing under every reading, `closed` differing from `checkTokenGrammar`, accepted by the
parser without `checkTokenGrammar`) -/
def atDirs (l : List String) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat := l.foldl (fun (n, sc, du, dg, da, df, dd, uf, ud, ua) i =>
  match scanFiltered i with
  | .error _ => (n + 1, sc, du, dg, da, df, dd, uf, ud, ua)
  | .ok ts =>
    let c := checkTokenGrammar ts
    let acc := (parseStream ts) matches .ok _
    let st := states i
    if handlesUnique ts then
      (n + 1, sc + 1, du, dg, da, df, dd, uf + (st.filter allFail).length, ud + (closed ts != c).toNat, ua + (acc && !c).toNat)
    else
      let first := st.find? allFail
      (n + 1, sc + 1, du + 1, dg + c.toNat, da + acc.toNat, df + first.isSome.toNat,
        dd + ((first.bind fun s => (real s.tokens).back?.map (·.val)) == some .documentStart).toNat, uf, ud, ua)) (0, 0, 0, 0, 0, 0, 0, 0, 0, 0)

/-- the parser's refusals of the scans with a repeated handle, by constructor index, counted -/
def dupCtors (l : List String) : List (Nat × Nat) :=
  let cs := l.filterMap fun i => match scanFiltered i with
    | .ok ts => if handlesUnique ts then none else match parseStream ts with | .error e => some e.ctorIdx | .ok _ => none
    | .error _ => none
  cs.eraseDups.map fun c => (c, cs.count c)
def scanErrs (l : List String) : List (Nat × Nat) :=
  let cs := l.filterMap fun i => match scanFiltered i with | .error e => some e.ctorIdx | .ok _ => none
  cs.eraseDups.map fun c => (c, cs.count c)

/-- every reserved pair of an array -/
def pairs (ts : Array PT) : List Nat := (List.range ts.size).filter fun k => isPh ts k && isPh ts (k + 1)
/-- the readings with any one reserved pair read as the key it may become -/
def variantsAll (ts : Array PT) : List (Array PT) :=
  real ts :: (pairs ts).flatMap fun k => [readAt ts k [.key], readAt ts k [.blockMappingStart, .key]]
/-- states failing: (with the placeholders dropped, under every reading of the last pair, under every reading of
any pair), in inputs that scan; then the same three in inputs the scanner refuses -/
def failAll (l : List String) : Nat × Nat × Nat × Nat × Nat × Nat := l.foldl (fun acc i =>
  let ok := (scanFiltered i) matches .ok _
  (states i).foldl (fun (a, b, c, d, e, f) s =>
    let x := isFail (phase (real s.tokens))
    let y := x && allFail s
    let z := y && (variantsAll s.tokens).all fun v => isFail (phase v)
    if ok then (a + x.toNat, b + y.toNat, c + z.toNat, d, e, f) else (a, b, c, d + x.toNat, e + y.toNat, f + z.toNat)) acc) (0, 0, 0, 0, 0, 0)
def witLast (l : List String) : List String := (l.filter fun i => ((scanFiltered i) matches .ok _) && (states i).any allFail).take 8

def rowOver3 : Bool := atOver ins3 == (7742, 285, 0, 4, 0, 0, 0, 158, 0)
def rowOver4 : Bool := atOver piecesC4 == (41684, 1485, 0, 71, 0, 0, 0, 704, 0)
def rowDirs : Bool := atDirs insD == (2801, 870, 26, 0, 0, 26, 26, 0, 0, 0) && dupCtors insD == [(11, 26)]
def rowFailAll : Bool := failAll piecesC4 == (2, 0, 0, 111, 20, 20) && failAll insD == (34, 34, 34, 6, 6, 6)
/-- compiled witnesses: `[]: ` overwrites a pair that is not the last reserved pair; a handle declared twice scans,
has no `checkTokenGrammar`, is refused by the parser with 11 and has a state failing under every reading of any pair -/
def rowWitness : Bool :=
  ((P930.steps "[]: ").1.any fun (s, s') => match pairOf s s' with | some k => lastPair s.tokens != some k | none => false) &&
  (match scanFiltered "%TAG !a! x\n%TAG !a! x\n---\na\n" with
    | .ok ts => !checkTokenGrammar ts && (match parseStream ts with | .error e => e.ctorIdx == 11 | .ok _ => false)
    | .error _ => false) &&
  ((states "%TAG !a! x\n%TAG !a! x\n---\na\n").any fun s => (variantsAll s.tokens).all fun v => isFail (phase v))

/-- the state check against the handles: (scans, a handle repeated, of those passing the state check, handles
unique, of those passing the state check) -/
def atCheck (l : List String) : Nat × Nat × Nat × Nat × Nat := l.foldl (fun (sc, du, dc, uq, uc) i =>
  match scanFiltered i with
  | .error _ => (sc, du, dc, uq, uc)
  | .ok ts =>
    let c := L4YAML.Proofs.Serialization.SerializationWellFormed.checkFrom {}
      (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents ts)
    if handlesUnique ts then (sc + 1, du, dc, uq + 1, uc + c.toNat) else (sc + 1, du + 1, dc + c.toNat, uq, uc)) (0, 0, 0, 0, 0)
def rowCheck : Bool := atCheck insD == (870, 26, 0, 844, 574)

/-- a token at a default position; `chk` is the state check on the array's events -/
def pt (v : YamlToken) : PT := ⟨default, v, default⟩
def chk (ts : Array PT) : Bool := L4YAML.Proofs.Serialization.SerializationWellFormed.checkFrom {}
  (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents ts)
def tA : YamlToken := .tagDirective "!a!" "x"
def tB : YamlToken := .tagDirective "!b!" "y"
def sc : YamlToken := .scalar "a" .plain
/-- hand-built arrays that are not scans, each with (state check, handles unique) -/
def handBuilt : List (List YamlToken × Bool × Bool) :=
  [([], true, true),
   ([.documentStart], true, true),
   ([tA, .documentStart, sc, .documentEnd, tB, .documentStart, sc], true, true),
   ([tA, .documentStart, sc, .documentEnd, tA, .documentStart, sc], true, true),
   ([sc, tA], true, true),
   ([sc, tA, tA], false, false),
   ([tA, sc, tA, .documentStart], false, true),
   ([tA, .documentStart, sc, .documentEnd, tB, tB, .documentStart, sc], false, false),
   ([tA, .versionDirective 1 2, tB, .documentStart], true, true),
   ([tA, .versionDirective 1 2, tA, .documentStart], false, false),
   ([tA, tA], false, false),
   ([.tagDirective "!" "x", .tagDirective "!" "y", .documentStart], false, false),
   ([.tagDirective "!!" "x", .tagDirective "!!" "y", .documentStart], false, false)]
def rowHand : Bool := handBuilt.all fun (w, c, u) =>
  let ts := (w.map pt).toArray
  chk ts == c && handlesUnique ts == u && (!chk ts || handlesUnique ts)
/-- every array of at most `n` tokens over nine kinds: (arrays, passing the check, a handle repeated, passing with a handle repeated) -/
def alphaU : List YamlToken := [tA, .tagDirective "!" "x", .tagDirective "!!" "x", .versionDirective 1 2,
  .documentStart, .documentEnd, .streamStart, .streamEnd, .alias "a"]
def wordsU : Nat → List (List YamlToken)
  | 0 => [[]]
  | n + 1 => (wordsU n).flatMap fun w => alphaU.map (· :: w)
def atUnique (n : Nat) : Nat × Nat × Nat × Nat :=
  ((List.range (n + 1)).flatMap wordsU).foldl (fun (a, c, d, x) w =>
    let ts := (w.map pt).toArray
    let k := chk ts
    let u := handlesUnique ts
    (a + 1, c + k.toNat, d + (!u).toNat, x + (k && !u).toNat)) (0, 0, 0, 0)
def rowUnique : Bool := atUnique 5 == (66430, 25545, 10794, 0)

/-- in refused inputs, the distance from a state failing under every reading to the last state, counted -/
def dist (l : List String) : List (Nat × Nat) :=
  let ds := l.flatMap fun i => if (scanFiltered i) matches .ok _ then [] else
    let st := states i
    (List.range st.length).filterMap fun k => if allFail st[k]! then some (st.length - 1 - k) else none
  ds.eraseDups.map fun d => (d, ds.count d)
/-- (scans, passing the state check, of those with `checkTokenGrammar`, of those `closed`) -/
def fin (l : List String) : Nat × Nat × Nat × Nat := l.foldl (fun (a, c, g, d) i => match scanFiltered i with
  | .ok ts => let k := chk ts; (a + 1, c + k.toNat, g + (k && checkTokenGrammar ts).toNat, d + (k && closed ts).toNat)
  | .error _ => (a, c, g, d)) (0, 0, 0, 0)
def rowDist : Bool := dist ins3 == [(0, 6)] && dist piecesC4 == [(0, 20)] && dist insD == [(0, 6)]
def rowFin : Bool := fin ins3 == (2113, 2113, 2113, 2113) && fin piecesC4 == (5623, 5623, 5623, 5623) && fin insD == (870, 574, 574, 574)

/-- the per-leaf refusal route: every array `streamStart w streamEnd`, `w` of at most `n` tokens over eleven kinds, by the
constructor the parser refuses it with: (constructor, refused, of those passing the state check) -/
def alphaR : List YamlToken := [sc, .flowSequenceStart, .flowSequenceEnd, .flowMappingStart, .flowEntry, .key, .value,
  .blockMappingStart, .blockEnd, .documentStart, .anchor "x"]
def wordsR : Nat → List (List YamlToken)
  | 0 => [[]]
  | n + 1 => (wordsR n).flatMap fun w => alphaR.map (· :: w)
def arrR (w : List YamlToken) : Array PT := ((YamlToken.streamStart :: w ++ [YamlToken.streamEnd]).map pt).toArray
def refusedWith (ts : Array PT) : Option Nat := match parseStream ts with
  | .error e => some e.ctorIdx
  | .ok _ => none
def byRefusal (n : Nat) : List (Nat × Nat × Nat) :=
  let m := ((List.range (n + 1)).flatMap wordsR).foldl (fun (m : Std.HashMap Nat (Nat × Nat)) w =>
    let ts := arrR w
    match refusedWith ts with
    | some k => let (a, b) := m.getD k (0, 0); m.insert k (a + 1, b + (chk ts).toNat)
    | none => m) {}
  (m.toList.map fun (k, a, b) => (k, a, b)).mergeSort (fun a b => a.1 ≤ b.1)
def rowRefusal : Bool :=
  byRefusal 4 == [(27, 3373, 3373), (30, 10537, 10537), (31, 143, 143), (32, 192, 192), (36, 1660, 1660)] &&
  [([YamlToken.flowSequenceStart], 27), ([.flowSequenceEnd], 30), ([sc, sc], 36)].all fun (w, k) =>
    refusedWith (arrR w) == some k && chk (arrR w)

deriving instance Repr for StreamState
deriving instance Repr for Sym
def resKey : Res → String
  | .opn sp => "o" ++ toString (repr sp)
  | .done _ => "d"
  | .fail => "f"
/-- the append read off the spine: over the appends at an open prefix of a scan, (appends, distinct keys, appends whose
result differs from the first with their key); the key is the spine and the token, with the token's positions when `pos` -/
def spineAppend (pos : Bool) (l : List String) : Nat × Nat × Nat := Id.run do
  let mut m : Std.HashMap String String := {}
  let mut n := 0
  let mut bad := 0
  for i in l do
    match scanFiltered i with
    | .ok ts =>
      for k in [1:ts.size] do
        match phase (ts.extract 0 k) with
        | .opn sp =>
          let t := ts[k]!
          let kk := toString (repr sp) ++ "|" ++ toString (repr t.val) ++
            (if pos then toString (repr t.pos) ++ toString (repr t.endPos) else "")
          let r := resKey (phase (ts.extract 0 (k + 1)))
          n := n + 1
          match m[kk]? with
          | some r' => if r' != r then bad := bad + 1
          | none => m := m.insert kk r
        | _ => pure ()
    | .error _ => pure ()
  return (n, m.size, bad)
/-- the witness: same spine and same fifth token at the same positions, different phases behind it -/
def spineWitness (a b : String) (k : Nat) : Bool := match scanFiltered a, scanFiltered b with
  | .ok ta, .ok tb =>
    (match phase (ta.extract 0 k), phase (tb.extract 0 k) with
      | .opn x, .opn y => toString (repr x) == toString (repr y)
      | _, _ => false) &&
    toString (repr ta[k]!) == toString (repr tb[k]!) &&
    resKey (phase (ta.extract 0 (k + 1))) != resKey (phase (tb.extract 0 (k + 1)))
  | _, _ => false
def rowSpine : Bool :=
  spineAppend false ins3 == (8141, 1232, 130) && spineAppend true ins3 == (8141, 1952, 12) &&
  spineWitness "&a  : " " &b : " 4

/-- the rows G to R; collected behind the chain's last link in `PhaseStepRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1060 G at the 285 overwriting steps of item 1059's sweeps the old array, its overwritten pair read as the key, followed by `value` is the new array; both spines open, same flow and block frames, tails of at most two symbols, 158 equal; 4 steps overwrite a pair that is not the last" rowOver3
  check state "P1060 H the same at 1,485 overwriting steps of the fourth-length sweep and the flow keys: 0 exceptions, 704 equal spines, 71 pairs not the last" rowOver4
  check state "P1060 I directive sweep: 870 scans of 2,801, 26 with a handle declared twice, none with `checkTokenGrammar`, all refused by the parser with 11, each with a state failing under every reading, first at `documentStart`; with unique handles 0 failing states and 0 differences" rowDirs
  check state "P1060 J failing states under every reading of any reserved pair: 0 in the scanning inputs of the fourth-length sweep (20 in refused ones), 34 in the scanning inputs of the directive sweep" rowFailAll
  check state "P1060 K the two witnesses, compiled: `[]: ` (overwritten pair not the last) and `%TAG !a! x⏎%TAG !a! x⏎---⏎a` (scans, refused by the parser with 11, failing under every reading)" rowWitness
  check state "P1060 L the state check refuses the repeated handle: of the 26 scans with a handle declared twice 0 pass `checkFrom {} (tokenEvents ts)`; of the 844 with unique handles 574 pass" rowCheck
  check state "P1060 M thirteen hand-built arrays that are not scans (empty, lone `documentStart`, directives in two documents, `%TAG` behind content with no `---`, a handle repeated in the second document only, `%YAML` between two `%TAG`, the built-in handles): the state check and the handles' uniqueness as pinned, and no array passes the check with a handle repeated" rowHand
  check state "P1060 N every array of at most five tokens over nine kinds: 66,430 arrays, 25,545 pass the state check, 10,794 repeat a handle in a directive run, 0 do both" rowUnique
  check state "P1060 O behind the refusal: in refused inputs every state failing under every reading is the last state the scanner reaches (6, 20 and 6 states on the three lists, all at distance 0)" rowDist
  check state "P1060 P every scan passing the state check has `checkTokenGrammar` and a closed phase: 2,113 of 2,113, 5,623 of 5,623, 574 of 574 (870 scans on the directive sweep)" rowFin
  check state "P1060 Q the per-leaf refusal route is refuted for 27, 30 and 36: of every array of at most four tokens over eleven kinds between the stream markers, the 3,373 refused with 27, the 10,537 with 30 and the 1,660 with 36 all pass the state check (witnesses: a lone `[`, a lone `]`, two scalars)" rowRefusal
  check state "P1060 R the append is not a function of the spine and the token: 130 of 8,141 appends at an open prefix of a scan differ from the first with their key, 12 with the token's positions in the key (witness: `&a  : ` against ` &b : ` at the fifth token)" rowSpine

end Tests.AdversarialInstantiation.P1060
