module

public import Tests.AdversarialInstantiation.PhasePairRows
public meta import Tests.AdversarialInstantiation.PhasePairRows

/-!
# Item 1082 — the append at each arm class, rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1082
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1059 Tests.AdversarialInstantiation.P1060
open Tests.AdversarialInstantiation.P1062 Tests.AdversarialInstantiation.P1064 Tests.AdversarialInstantiation.P1065
open Tests.AdversarialInstantiation.P1066 Tests.AdversarialInstantiation.P1071 Tests.AdversarialInstantiation.P1080
open Tests.AdversarialInstantiation.P1081

/-- the reading taken at a state: item 1081's function applied to the state's array -/
def rdg (s : ScannerState) : Array PT := readSet s.tokens ((pickS s).map fun (k, xs, _) => (k, xs))
def clsS (s : ScannerState) : Nat :=
  if doomedS s then 3 else if (pickS s).isEmpty then 0 else if s.flowLevel == 0 then 1 else 2
def sameTok (a b : PT) : Bool := toString (repr a) == toString (repr b)
/-- how many tokens `b` adds at the end of `a`, when it is `a` with tokens added -/
def added (a b : Array PT) : Option Nat :=
  if a.size ≤ b.size && (List.range a.size).all (fun j => sameTok a[j]! b[j]!) then some (b.size - a.size) else none
/-- the two halves of every step: (label, before, after) -/
def halves (i : String) : List (String × ScannerState × ScannerState) :=
  (P930.steps i).1.flatMap fun (s, s') => match scanNextToken_preprocess s with
    | .ok (some (p, _)) => [("pre " ++ arm s', s, p), ("arm " ++ arm s', p, s')]
    | _ => []
/-- per half, arm and class before and after: how the reading taken moves (`+k` tokens added, `x` not an append) -/
def moves (l : List String) : List (String × Nat) := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for i in l do
    for (lb, x, y) in halves i do
      let k := match added (rdg x) (rdg y) with | some k => s!"+{k}" | none => "x"
      let key := s!"{lb} {clsS x}>{clsS y} {k}"
      m := m.insert key (m.getD key 0 + 1)
  return m.toList.mergeSort (fun a b => a.1 ≤ b.1)
/-- the halves that are not an append: the tokens put in, how many old tokens stand behind them, what is added
at the end; `other` when the old reading is not kept around one insertion -/
def inserts (l : List String) : List (String × Nat) := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for i in l do
    for (lb, x, y) in halves i do
      let a := rdg x
      let b := rdg y
      if (added a b).isNone then
        let c := ((List.range a.size).find? fun j => !(b[j]?.map (sameTok a[j]!)).getD false).getD a.size
        let tail := a.size - c
        let n := (List.range 3).find? fun n => c + n + tail ≤ b.size &&
          (List.range tail).all fun j => sameTok a[c + j]! b[c + n + j]!
        let key := match n with
          | some n => s!"{lb} {clsS x}>{clsS y} in {repr ((b.extract c (c + n)).map (·.val))} behind {tail} end " ++
              s!"{repr ((b.extract (c + n + tail) b.size).map (·.val))}"
          | none => s!"{lb} {clsS x}>{clsS y} other"
        m := m.insert key (m.getD key 0 + 1)
  return m.toList.mergeSort (fun a b => a.1 ≤ b.1)
def frKey (r : Res) : String := match r with
  | .opn _ => toString (repr (flowFrames r, blockFrames r))
  | .done _ => "d" | .fail => "f"
/-- the one-token appends inside the halves between states not doomed: [appends, intermediate arrays not open,
keys with two tokens at each frame, differing from the first with that key, differing keyed without the frames'
tokens, differing keyed by the frames and the token's kind, appends where the uniqueness test is what decides] -/
def appends (l : List String) : List Nat := Id.run do
  let mut m2 : Std.HashMap String String := {}
  let mut m0 : Std.HashMap String String := {}
  let mut mf : Std.HashMap String String := {}
  let mut seen : Std.HashSet String := {}
  let mut c := List.replicate 7 0
  for i in l do
    for (_, x, y) in halves i do
      if !doomedS x && !doomedS y then
        let a := rdg x
        let b := rdg y
        match added a b with
        | some k =>
          for d in [0:k] do
            let old := b.extract 0 (a.size + d)
            let t := b[a.size + d]!
            let id := toString (repr (old, t))
            if !seen.contains id then
              seen := seen.insert id
              let new := old.push t
              c := c.modify 0 (· + 1)
              if d > 0 && !((phaseN old) matches .opn _) then c := c.modify 1 (· + 1)
              if keyOf (forget (phaseI old)) != keyOf (phaseN old) || keyOf (forget (phaseI new)) != keyOf (phaseN new)
              then c := c.modify 6 (· + 1) else
              match phaseI old with
              | .opn sp =>
                let r := resKey (forget (phaseI new))
                let tk := "|" ++ toString (repr t)
                let k2 := toString (repr (sp.map fun (s, j) => (s, old.extract j (min (j + 2) old.size)))) ++ tk
                let k0 := toString (repr (sp.map (·.1))) ++ tk
                let kf := frKey (phaseN old) ++ s!"|{t.val.ctorIdx}"
                match m2[k2]? with
                | some r' => if r' != r then c := c.modify 3 (· + 1)
                | none => m2 := m2.insert k2 r
                match m0[k0]? with
                | some r' => if r' != r then c := c.modify 4 (· + 1)
                | none => m0 := m0.insert k0 r
                let rf := frKey (phaseN new)
                match mf[kf]? with
                | some r' => if r' != rf then c := c.modify 5 (· + 1)
                | none => mf := mf.insert kf rf
              | _ => pure ()
        | none => pure ()
  return c.modify 2 (fun _ => m2.size)

/-- how the frames move across an append: flow and block, `=`, `+s`/`+m` one pushed, `-n` popped, `?` otherwise -/
def delta (a b : List Bool) : String :=
  if a == b then "=" else if b == a ++ [true] then "+s" else if b == a ++ [false] then "+m"
  else if b.length < a.length && b == a.take b.length then s!"-{a.length - b.length}" else "?"
def kindName (t : YamlToken) : String := ((toString (repr t)).splitOn " ").head!.replace "L4YAML.YamlToken." ""
/-- the distinct open readings in front of an append and the token appended, in the halves between states not doomed -/
def reached (l : List String) : Array (Array PT × PT) := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out := #[]
  for i in l do
    for (_, x, y) in halves i do
      if !doomedS x && !doomedS y then
        let a := rdg x
        let b := rdg y
        match added a b with
        | some k =>
          for d in [0:k] do
            let old := b.extract 0 (a.size + d)
            let id := toString (repr (old, b[a.size + d]!))
            if !seen.contains id then
              seen := seen.insert id
              out := out.push (old, b[a.size + d]!)
        | none => pure ()
  return out
/-- per kind of token appended by the scanner, the moves of (flow frames, block frames), with counts -/
def deltas (l : List String) : List (String × Nat) := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for (old, t) in reached l do
    let r := phaseN old
    let r' := phaseN (old.push t)
    let key := match r' with
      | .opn _ => s!"{kindName t.val} {delta (flowFrames r) (flowFrames r')} {delta (blockFrames r) (blockFrames r')}"
      | _ => s!"{kindName t.val} not open"
    m := m.insert key (m.getD key 0 + 1)
  return m.toList.mergeSort (fun a b => a.1 ≤ b.1)
def kinds : List YamlToken := [.scalar "a" .plain, .alias "a", .anchor "a", .tag "!" "t", .key, .value, .blockEntry,
  .blockMappingStart, .blockSequenceStart, .blockEnd, .flowSequenceStart, .flowSequenceEnd, .flowMappingStart,
  .flowMappingEnd, .flowEntry, .documentStart, .documentEnd, .streamEnd, .versionDirective 1 2]
/-- the control: every kind appended to every reached reading at three positions, the scanner's choice or not:
[appends, open behind, open with a move of the frames the scanner's appends of that kind never show] -/
def control (l : List String) : List Nat := Id.run do
  let tab := (deltas l).map (·.1)
  let mut seen : Std.HashSet String := {}
  let mut c := List.replicate 3 0
  for (old, _) in reached l do
    let id := toString (repr old)
    if !seen.contains id then
      seen := seen.insert id
      let r := phaseN old
      let e := (old.back?.map (·.endPos)).getD default
      for v in kinds do
        for p in [e, { e with col := e.col + 1, offset := e.offset + 1 }, { e with line := e.line + 1, col := 0, offset := e.offset + 1 }] do
          let r' := phaseN (old.push ⟨p, v, p⟩)
          c := c.modify 0 (· + 1)
          if r' matches .opn _ then
            c := c.modify 1 (· + 1)
            let key := s!"{kindName v} {delta (flowFrames r) (flowFrames r')} {delta (blockFrames r) (blockFrames r')}"
            if !tab.contains key then c := c.modify 2 (· + 1)
  return c
/-- the control's appends keyed by the innermost `d` symbols of the spine, the kind and the position's variant
(`d = 0`: the whole spine; `d = 99`: the indexed spine with two tokens at each frame and the last token): the
appends whose openness differs from the first with their key -/
def openBy (d : Nat) (l : List String) : Nat := Id.run do
  let mut m : Std.HashMap String Bool := {}
  let mut seen : Std.HashSet String := {}
  let mut bad := 0
  for (old, _) in reached l do
    let id := toString (repr old)
    if !seen.contains id then
      seen := seen.insert id
      match phaseI old with
      | .opn sp =>
        let e := (old.back?.map (·.endPos)).getD default
        let sk := if d == 99 then toString (repr (sp.map fun (s, j) => (s, old.extract j (min (j + 2) old.size)), old.back?))
          else toString (repr ((sp.map (·.1)).drop (if d == 0 then 0 else sp.length - d)))
        let mut vi := 0
        for p in [e, { e with col := e.col + 1, offset := e.offset + 1 }, { e with line := e.line + 1, col := 0, offset := e.offset + 1 }] do
          vi := vi + 1
          for v in kinds do
            let o := (phaseN (old.push ⟨p, v, p⟩)) matches .opn _
            let key := s!"{sk}|{kindName v}|{vi}"
            match m[key]? with
            | some o' => if o' != o then bad := bad + 1
            | none => m := m.insert key o
      | _ => pure ()
  return bad
/-- the insertions of `:`: [insertions, the part in front not open, some array of the replay (the key's tokens,
then the old tokens behind, then `value`) not open, the old tokens behind not one node in the old reading, not one
node in the new] -/
def replay (l : List String) : List Nat := l.foldl (fun acc i => (halves i).foldl (fun c (_, x, y) =>
  let a := rdg x
  let b := rdg y
  if (added a b).isSome || doomedS x || doomedS y then c else
  let k := ((List.range a.size).find? fun j => !(b[j]?.map (sameTok a[j]!)).getD false).getD a.size
  let n := b.size - a.size - 1
  let node (ts : Array PT) (from' to : Nat) : Bool := match checkN (ts.extract 0 to) (8 * ts.size + 8) .node from' with
    | .done j => j == to | .opn _ => true | .fail => false
  c.modify 0 (· + 1)
    |>.modify 1 (· + (!((phaseN (a.extract 0 k)) matches .opn _)).toNat)
    |>.modify 2 (· + ((List.range (b.size - k)).any fun d => !((phaseN (b.extract 0 (k + d + 1))) matches .opn _)).toNat)
    |>.modify 3 (· + (!node a k a.size).toNat)
    |>.modify 4 (· + (!node b (k + n) (b.size - 1)).toNat)) acc) (List.replicate 5 0)

/-- the block frames read off the array alone -/
def blockReplay (ts : Array PT) : List Bool := ts.foldl (fun st t => match t.val with
  | .blockSequenceStart => st ++ [true] | .blockMappingStart => st ++ [false] | .blockEnd => st.dropLast | _ => st) []
/-- open arrays, the reached readings and the control's open appends: [arrays, flow frames not `flowReplay`,
block frames not `blockReplay`] -/
def framesOf (l : List String) : List Nat := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut c := List.replicate 3 0
  let tally (c : List Nat) (ts : Array PT) : List Nat := match phaseN ts with
    | .opn sp => c.modify 0 (· + 1)
        |>.modify 1 (· + (flowFrames (.opn sp) != L4YAML.Proofs.FlowReplay.flowReplay ts).toNat)
        |>.modify 2 (· + (blockFrames (.opn sp) != blockReplay ts).toNat)
    | _ => c
  for (old, _) in reached l do
    let id := toString (repr old)
    if !seen.contains id then
      seen := seen.insert id
      c := tally c old
      let e := (old.back?.map (·.endPos)).getD default
      for v in kinds do
        for p in [e, { e with col := e.col + 1, offset := e.offset + 1 }, { e with line := e.line + 1, col := 0, offset := e.offset + 1 }] do
          c := tally c (old.push ⟨p, v, p⟩)
  return c
def all4 : List String := ins3 ++ piecesC4 ++ insD ++ insK
def expectedMoves : List (String × Nat) :=
  [("arm ! 0>0 +1", 8508), ("arm ! 0>1 +2", 48), ("arm ! 0>1 +3", 2174), ("arm ! 0>1 x", 1), 
   ("arm ! 0>3 +1", 24), ("arm ! 1>1 +1", 3), ("arm ! 2>2 +1", 4), ("arm ! 3>3 +1", 3), 
   ("arm % 0>0 +1", 2269), ("arm & 0>0 +1", 14826), ("arm & 0>1 +2", 3333), ("arm & 0>1 +3", 5218), 
   ("arm & 0>1 x", 1), ("arm & 0>3 +1", 574), ("arm & 1>1 +1", 69), ("arm & 2>2 +1", 431), 
   ("arm & 3>3 +1", 15), ("arm * 0>0 +1", 51), ("arm * 0>1 +2", 1), ("arm , 0>0 +1", 453), 
   ("arm , 2>2 +1", 103), ("arm , 3>3 +1", 1), ("arm - 0>0 +1", 83), ("arm - 0>0 +2", 13751), 
   ("arm --- 0>0 +1", 1372), ("arm --- 0>0 +2", 11), ("arm ... 0>0 +1", 1060), ("arm ... 0>0 +2", 10), 
   ("arm : 0>0 +1", 368), ("arm : 0>0 +2", 2330), ("arm : 0>0 +3", 9890), ("arm : 0>0 x", 8061), 
   ("arm : 1>0 +1", 1789), ("arm : 2>2 +2", 990), ("arm : 2>2 x", 560), ("arm : 3>3 +2", 38), 
   ("arm : 3>3 x", 24), ("arm ? 0>0 +1", 985), ("arm ? 0>0 +2", 6365), ("arm ? 2>2 +1", 4), 
   ("arm ? 3>3 +1", 2), ("arm [ 0>0 +1", 8025), ("arm [ 0>2 +2", 55), ("arm [ 0>3 +1", 27), 
   ("arm [ 1>2 +1", 1760), ("arm [ 2>2 +1", 455), ("arm [ 3>3 +1", 77), ("arm ] 0>0 +1", 492), 
   ("arm ] 2>0 x", 2), ("arm ] 2>1 +1", 135), ("arm ] 2>2 +1", 25), ("arm ] 3>0 +1", 1), ("arm ] 3>3 +1", 7), 
   ("arm scalar 0>0 +1", 27201), ("arm scalar 0>1 +2", 975), ("arm scalar 0>3 +1", 639), 
   ("arm scalar 1>1 +1", 624), ("arm scalar 2>2 +1", 1691), ("arm scalar 3>3 +1", 126), 
   ("arm { 0>0 +1", 8000), ("arm { 0>2 +2", 50), ("arm { 0>3 +1", 24), ("arm { 1>2 +1", 1756), 
   ("arm { 2>2 +1", 454), ("arm { 3>3 +1", 76), ("arm } 0>0 +1", 471), ("arm } 2>0 x", 2), 
   ("arm } 2>1 +1", 131), ("arm } 2>2 +1", 24), ("arm } 3>0 +1", 1), ("arm } 3>3 +1", 6), 
   ("pre ! 0>0 +0", 10749), ("pre ! 0>0 +1", 6), ("pre ! 1>1 +0", 3), ("pre ! 2>2 +0", 4), 
   ("pre ! 3>3 +0", 3), ("pre % 0>0 +0", 2269), ("pre & 0>0 +0", 23946), ("pre & 0>0 +1", 6), 
   ("pre & 1>1 +0", 69), ("pre & 2>2 +0", 431), ("pre & 3>3 +0", 15), ("pre * 0>0 +0", 52), 
   ("pre , 0>0 +0", 453), ("pre , 2>2 +0", 103), ("pre , 3>3 +0", 1), ("pre - 0>0 +0", 13831), 
   ("pre - 0>0 +1", 3), ("pre --- 0>0 +0", 1383), ("pre ... 0>0 +0", 1070), ("pre : 0>0 +0", 20646), 
   ("pre : 0>0 +1", 3), ("pre : 1>1 +0", 1789), ("pre : 2>2 +0", 1550), ("pre : 3>3 +0", 62), 
   ("pre ? 0>0 +0", 7347), ("pre ? 0>0 +1", 3), ("pre ? 2>2 +0", 4), ("pre ? 3>3 +0", 2), 
   ("pre [ 0>0 +0", 8101), ("pre [ 0>0 +1", 6), ("pre [ 1>1 +0", 1760), ("pre [ 2>2 +0", 455), 
   ("pre [ 3>3 +0", 77), ("pre ] 0>0 +0", 492), ("pre ] 2>2 +0", 162), ("pre ] 3>3 +0", 8), 
   ("pre scalar 0>0 +0", 28809), ("pre scalar 0>0 +1", 6), ("pre scalar 1>1 +0", 624), 
   ("pre scalar 2>2 +0", 1691), ("pre scalar 3>3 +0", 126), ("pre { 0>0 +0", 8068), ("pre { 0>0 +1", 6), 
   ("pre { 1>1 +0", 1756), ("pre { 2>2 +0", 454), ("pre { 3>3 +0", 76), ("pre } 0>0 +0", 471), 
   ("pre } 2>2 +0", 157), ("pre } 3>3 +0", 7)]
def expectedInserts : List (String × Nat) :=
  [
   ("arm ! 0>1 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 1 end #[L4YAML.YamlToken.tag \"!\" \"t\"]", 1), 
   ("arm & 0>1 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 1 end #[L4YAML.YamlToken.anchor \"a\"]", 1), 
   ("arm : 0>0 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 1 end #[L4YAML.YamlToken.value]", 7057), 
   ("arm : 0>0 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 2 end #[L4YAML.YamlToken.value]", 258), 
   ("arm : 0>0 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 3 end #[L4YAML.YamlToken.value]", 74), 
   ("arm : 0>0 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 4 end #[L4YAML.YamlToken.value]", 19), 
   ("arm : 0>0 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 5 end #[L4YAML.YamlToken.value]", 1), 
   ("arm : 0>0 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 6 end #[L4YAML.YamlToken.value]", 1), 
   ("arm : 0>0 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 7 end #[L4YAML.YamlToken.value]", 1), 
   ("arm : 0>0 in #[L4YAML.YamlToken.blockMappingStart, L4YAML.YamlToken.key] behind 8 end #[L4YAML.YamlToken.value]", 1), 
   ("arm : 0>0 in #[L4YAML.YamlToken.key] behind 1 end #[L4YAML.YamlToken.value]", 566), 
   ("arm : 0>0 in #[L4YAML.YamlToken.key] behind 2 end #[L4YAML.YamlToken.value]", 79), 
   ("arm : 0>0 in #[L4YAML.YamlToken.key] behind 3 end #[L4YAML.YamlToken.value]", 3), 
   ("arm : 0>0 in #[L4YAML.YamlToken.key] behind 6 end #[L4YAML.YamlToken.value]", 1), 
   ("arm : 2>2 in #[L4YAML.YamlToken.key] behind 1 end #[L4YAML.YamlToken.value]", 495), 
   ("arm : 2>2 in #[L4YAML.YamlToken.key] behind 2 end #[L4YAML.YamlToken.value]", 64), 
   ("arm : 2>2 in #[L4YAML.YamlToken.key] behind 3 end #[L4YAML.YamlToken.value]", 1), 
   ("arm : 3>3 in #[L4YAML.YamlToken.key] behind 1 end #[L4YAML.YamlToken.value]", 24), 
   ("arm ] 2>0 other", 2), ("arm } 2>0 other", 2)]
def expectedDeltas : List (String × Nat) :=
  [("alias = =", 45), ("anchor = =", 867), ("blockEnd = -1", 16), ("blockEntry = =", 142), 
   ("blockMappingStart = +m", 115), ("blockSequenceStart = +s", 109), ("documentEnd = =", 150), 
   ("documentStart = =", 206), ("flowEntry = =", 272), ("flowMappingEnd -1 =", 304), 
   ("flowMappingStart +m =", 868), ("flowSequenceEnd -1 =", 321), ("flowSequenceStart +s =", 876), 
   ("key = =", 885), ("scalar = =", 8512), ("tag = =", 591), ("tagDirective = =", 148), ("value = =", 1443), 
   ("versionDirective = =", 49)]
/-- Row A: per half, arm and class, how the reading taken moves. -/
def rowA : Bool := moves all4 == expectedMoves
/-- Row B: the halves that are not an append, and the `:` insertions as a replay from the part in front. -/
def rowB : Bool := inserts all4 == expectedInserts && replay all4 == [8627, 0, 0, 4, 0]
/-- Row C: the one-token appends the scanner makes, keyed; the frames' move by kind; the control. -/
def rowC : Bool :=
  appends ins3 == [2183, 0, 2164, 0, 8, 0, 0] && appends piecesC4 == [7509, 0, 7495, 0, 65, 0, 0] &&
  appends insD == [1066, 0, 1038, 0, 11, 0, 26] && appends insK == [6056, 0, 5770, 0, 0, 0, 0] &&
  deltas all4 == expectedDeltas && control all4 == [280440, 141468, 0]
/-- Row D: what decides that an arbitrary append is open. -/
def rowD : Bool := [1, 2, 3, 4, 0, 99].map (openBy · all4) == [45031, 23096, 19439, 18760, 17830, 0]
/-- Row E: the frames of an open array are read off the array alone. -/
def rowE : Bool := framesOf all4 == [146388, 0, 0]

/-- the rows; collected behind the chain's last link in `PhaseSpineRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1082 row A: between the states of the four sweeps, refused inputs included, a preprocessing adds 0 tokens to the reading taken (1 at 45) and an arm adds 1, 2 or 3 at its end, except 8,645 `:` arms with a saved key not taken, one `!`, one `&` and four closings" rowA
  check state "P1082 row B: every `:` that is not an append puts `key` or `blockMappingStart key` 1 to 8 tokens back and `value` at the end; replayed from the part in front, that part and every array of the replay is open: 0 exceptions of 8,627" rowB
  check state "P1082 row C: 16,814 one-token appends of the scanner: every intermediate array open, one phase for each indexed spine with two tokens a frame (0 differ; 84 without the tokens, the control); the frames move by the token's kind alone, and on 280,440 arbitrary appends the 141,468 open ones move the same way: 0 exceptions" rowC
  check state "P1082 row D: whether an arbitrary append is open is not read off the spine (17,830 of 280,440 differ with the whole spine, 45,031 with its innermost symbol) and is read off the indexed spine with two tokens a frame and the last token: 0 differ" rowD
  check state "P1082 row E: at 146,388 open arrays (the reached readings and the control's open appends) the flow frames are `flowReplay` of the array and the block frames are its block starts less its block ends: 0 exceptions" rowE

end Tests.AdversarialInstantiation.P1082
