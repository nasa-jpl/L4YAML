module

public import Tests.AdversarialInstantiation.PhaseSpineRows
public meta import Tests.AdversarialInstantiation.PhaseSpineRows

/-!
# Item 1083 — the invariant at flow level 0 behind "only properties between the pair and the opening", rows

Rows only; nothing here is proved against a `Prop`.  Capstone: `parse_iff_grammar`, leaves `shape.27`, `shape.30`,
`shape.36` of `Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1083
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.TokenGrammar
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1059 Tests.AdversarialInstantiation.P1060
open Tests.AdversarialInstantiation.P1062 Tests.AdversarialInstantiation.P1071 Tests.AdversarialInstantiation.P1081

/-- (a) every token behind the key's pair is a property -/
def propsBehind (s : ScannerState) : Bool := propsFrom s.tokens (s.simpleKey.tokenIndex + 2) s.tokens.size
/-- (c) from the cursor, past blanks, the line holds nothing, a comment or `:` -/
def lineDone (s : ScannerState) : Bool :=
  match ((s.input.toList.drop s.offset).dropWhile fun c => c == ' ' || c == '\t').head? with
  | none => true | some c => c == '\n' || c == '\r' || c == '#' || c == ':'
/-- `Level0` with the disjuncts `use` names (a, b, c) -/
def level0 (use : List Bool) (s : ScannerState) : Bool :=
  s.flowLevel != 0 || !s.simpleKey.possible || (use[0]! && propsBehind s) || (use[1]! && s.simpleKeyAllowed) ||
    (use[2]! && lineDone s)
/-- [states, at flow level 0 with a possible key, `Level0` fails, fails without (b), fails without (c)] -/
def holds (l : List String) : List Nat := l.foldl (fun acc i =>
  (P1071.states i).foldl (fun a (s, _) =>
    a.modify 0 (· + 1) |>.modify 1 (· + (s.flowLevel == 0 && s.simpleKey.possible).toNat)
      |>.modify 2 (· + (!level0 [true, true, true] s).toNat)
      |>.modify 3 (· + (!level0 [true, false, true] s).toNat)
      |>.modify 4 (· + (!level0 [true, true, false] s).toNat)) acc) (List.replicate 5 0)
/-- the step ends at flow level 0 where a possible key has a non-property behind its pair, by arm and by which of
(b) and (c) hold; and the openings from flow level 0 by the key in front: fresh, kept under (a), kept otherwise -/
def byArm (l : List String) : List (String × Nat) := Id.run do
  let mut m : Std.HashMap String Nat := {}
  let bump (m : Std.HashMap String Nat) (k : String) := m.insert k (m.getD k 0 + 1)
  for i in l do
    for (s, s') in (P930.steps i).1 do
      if s'.flowLevel == 0 && s'.simpleKey.possible && !propsBehind s' then
        m := bump m s!"behind {arm s'}: b {s'.simpleKeyAllowed}, c {lineDone s'}"
      match scanNextToken_preprocess s with
      | .ok (some (p, _)) =>
        if p.flowLevel == 0 && s'.flowLevel > 0 then
          let k := p.simpleKey
          m := bump m (s!"open {arm s'}: " ++ (if !k.possible then "no key" else
            if k.tokenIndex + 2 == p.tokens.size then "fresh" else if propsBehind p then "kept, properties" else
            "kept, other"))
      | _ => pure ()
  return m.toList.mergeSort (fun a b => a.1 ≤ b.1)
/-- the preprocessed states at flow level 0 with a possible key: [all, fresh, kept with properties only, neither
and the character in front is `:`, neither and it is not] -/
def preCount (l : List String) : List Nat := l.foldl (fun acc i =>
  (P930.steps i).1.foldl (fun a (s, _) => match scanNextToken_preprocess s with
    | .ok (some (p, c)) =>
      if p.flowLevel != 0 || !p.simpleKey.possible then a else
      let fresh := p.simpleKey.tokenIndex + 2 == p.tokens.size
      let a := a.modify 0 (· + 1)
      if fresh then a.modify 1 (· + 1) else if propsBehind p then a.modify 2 (· + 1) else
      if c == ':' then a.modify 3 (· + 1) else a.modify 4 (· + 1)
    | _ => a) acc) (List.replicate 5 0)
/-- the hunt: each of the four arms, then an opening on the same line or the next -/
def hunt : List String :=
  ["", "- ", "k: ", "- &a z\n- ", "? "].flatMap fun pre =>
  ["a", "\"a\"", "'a'", "*a", "-", "- a", "&x a", "!t \"a\"", "%TAG ! !", "%YAML 1.2", "|\n a", "a: \"b\"", "\"a\n b\""].flatMap fun h =>
  ["", " ", "\t", " #c\n", "\n", "\n ", " \n", "  "].flatMap fun sep =>
  ["[b]", "{b: c}", "[b]: c", "{", "["].map fun o => pre ++ h ++ sep ++ o
/-- [inputs, refused, refused with no opening scanned, scanned] -/
def huntCount (l : List String) : List Nat := l.foldl (fun a i =>
  let z := (P930.steps i).2
  let refused := !(scanFiltered i matches .ok _)
  let opened := z.tokens.any fun t => t.val == .flowSequenceStart || t.val == .flowMappingStart
  a.modify 0 (· + 1) |>.modify 1 (· + refused.toNat) |>.modify 2 (· + (refused && !opened).toNat)
    |>.modify 3 (· + (!refused).toNat)) (List.replicate 4 0)

/-- Row A: `Level0` at every state and preprocessed state; the two controls. -/
def rowA : Bool :=
  holds ins3 == [25992, 13747, 0, 398, 1830] && holds piecesC4 == [135353, 66671, 0, 2771, 5701] &&
  holds insD == [15965, 11230, 0, 0, 879] && holds insK == [220853, 146905, 0, 7372, 29943]
/-- Row B: which disjunct holds behind the arms that leave a non-property behind a kept key; the key at an opening. -/
def rowB : Bool := byArm P1082.all4 ==
  [("behind %: b true, c true", 2269), ("behind *: b false, c true", 24), ("behind -: b true, c false", 10541),
   ("behind -: b true, c true", 3293), ("behind ]: b false, c true", 527), ("behind scalar: b false, c true", 26908),
   ("behind }: b false, c true", 507), ("open [: fresh", 5756), ("open [: kept, properties", 2602),
   ("open {: fresh", 5717), ("open {: kept, properties", 2609)]
/-- Row C: the hunt. -/
def rowC : Bool := holds hunt == [21387, 14772, 0, 1780, 3908] && huntCount hunt == [2600, 2054, 1463, 546] &&
  byArm hunt ==
  [("behind %: b true, c true", 42), ("behind *: b false, c true", 20), ("behind -: b true, c false", 1780),
   ("behind -: b true, c true", 80), ("behind ]: b false, c true", 272), ("behind scalar: b false, c true", 2472),
   ("behind }: b false, c true", 136), ("open [: fresh", 408), ("open {: fresh", 272)]
/-- Row D: at a preprocessed state at flow level 0 a possible key is fresh, or kept with properties only, or `:` is in front. -/
def rowD : Bool := preCount P1082.all4 == [120717, 103688, 9102, 7927, 0] && preCount hunt == [7561, 5894, 820, 847, 0]

/-- the rows; collected behind the chain's last link in `Level0RowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1083 row A: at flow level 0 a possible key has only properties behind its pair, or `simpleKeyAllowed`, or the line is done (nothing, a comment or `:` past blanks): 0 exceptions at 398,163 states of the four sweeps; without `simpleKeyAllowed` 10,541 fail, without the line 38,353" rowA
  check state "P1083 row B: a non-property behind a kept key is left by a scalar, `*`, `]`, `}` with the line done and by `-`, `%` with `simpleKeyAllowed`; at 16,684 openings from flow level 0 the key is fresh (11,473) or kept with properties only (5,211), never kept with anything else" rowB
  check state "P1083 row C: the hunt, 2,600 inputs with an opening behind each of those arms on the same line or the next: `Level0` 0 exceptions of 21,387 states; 2,054 refused, 1,463 with no opening scanned; every opening scanned has a fresh key (680)" rowC
  check state "P1083 row D: at 120,717 preprocessed states at flow level 0 with a possible key (four sweeps; 7,561 in the hunt) the key is fresh (103,688), kept with properties only behind its pair (9,102), or `:` is the character in front (7,927): 0 others" rowD

end Tests.AdversarialInstantiation.P1083
