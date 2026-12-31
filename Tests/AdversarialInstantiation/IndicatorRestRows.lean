module

public import Tests.AdversarialInstantiation.OpenSidesPrice
public meta import Tests.AdversarialInstantiation.OpenSidesPrice
public import Tests.AdversarialInstantiation.RunFullMirror
public meta import Tests.AdversarialInstantiation.RunFullMirror

/-!
# Item 1067 — `indicatorRest` restated, rows and price; no proof

`SideIndicatorRest` is refuted as stated (`P1036.not_sides_propSeq`).  The candidate keeps the side's text
and drops `PropLast` from `SeqAtResidue`.  Rows only, on Boolean mirrors; nothing here is proved against
a `Prop`, and the library is not changed.  Capstone: `parse_iff_grammar`, leaf `trace` of
`Tests/Guards/Proofs/IffGapCensus.lean`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1067
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackCover
open Tests.AdversarialInstantiation

/-- `P287.owedClearB` with the `PropLast` disjunct of `SeqAtResidue` in three forms: 0 as it stands,
1 dropped (the candidate), 2 asked only on the indicator's own line. -/
def clearB (v : Nat) (sc p : ScannerState) (c : Char) : Bool :=
  if decide (p.currentIndent < (p.col : Int)) then P287.owedClearB sc p c else
    ((match levelsOf p with
        | l :: ks => l == ({ width := p.col, isSeq := c == '-' } : FrameLevel) ||
          (c == '?' && l == FrameLevel.seq p.col &&
            (match ks with | m :: _ => m == FrameLevel.map p.col | [] => false))
        | [] => false) &&
      (sc.col == 0 || p.col + sc.offset != sc.col + p.offset)) ||
    (c == '-' && decide (sc.currentIndent ≤ p.currentIndent) &&
      (match levelsOf p with | l :: _ => l == FrameLevel.map p.col | [] => false) &&
      !P269.nodeLastB sc &&
      (match v with | 0 => !P278.propB sc | 1 => true | _ => !(P278.propB sc && p.line == sc.line)) &&
      !P269.dashLeftB sc p.col &&
      (sc.col == 0 || p.col + sc.offset != sc.col + p.offset))

/-- the mirror of `StayProp` on the state (the content park's property-last half) -/
def stayPropB (s : ScannerState) : Bool :=
  P281.propLastB s && (danglingNodePos? s).isSome && !s.needIndentCheck && !s.simpleKeyAllowed

/-- the steps `indicatorRest` asks under form `v`: (asked at accepted, at refused inputs, stops at
accepted, at refused, stops with `stayPropB` at accepted, at refused) -/
def row (v : Nat) (rs : List String) : Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut aa := 0; let mut ar := 0; let mut sa := 0; let mut sr := 0; let mut ba := 0; let mut br := 0
  for r in rs do
    let acc := P869.cls r == 0
    let mut s := StreamBridge.scanSeed r
    let mut fuel := (r.utf8ByteSize + 1) * 4
    while fuel > 0 do
      fuel := fuel - 1
      match scanNextToken s with
      | .ok (some t) =>
        let p := P205.prepS s
        match scanNextToken_preprocess s with
        | .ok (some (_, c)) =>
          if s.flowLevel == 0 && t.flowLevel == 0 && (c == '-' || c == '?') && P287.indicatorArmB s c &&
              !P269.nodeLastB s then
            if acc then aa := aa + 1 else ar := ar + 1
            if !clearB v s p c then
              if acc then sa := sa + 1 else sr := sr + 1
              if stayPropB s && acc then ba := ba + 1
              if stayPropB s && !acc then br := br + 1
        | _ => pure ()
        s := t
      | _ => fuel := 0
  return (aa, ar, sa, sr, ba, br)

/-- a list aimed at the refuted step: a property run behind a head, then a separation, then an indicator -/
def fresh : List String :=
  ["a: ", "a:\n  b: ", "- a: ", "? ", "a: b\nc: ", "- ", "--- ", ": ", "&a a: ", "a:\n  ", "? a\n: ", "", "- - ",
   "a:\n- b\nc: ", "[a]: ", "? a\n: b\n? ", "- ? "].flatMap fun h =>
  ["&x", "!t", "&x !t", "&x\n  !t", "&x # c", "!", "&x  ", "&x\n", "&x\n # c", "&x\n  &z", "!t\n!u",
   "&x\t"].flatMap fun p =>
  ["\n", "\n ", "\n  ", " ", "\n\n", "\n# c\n", "\t", "\r\n"].flatMap fun s =>
  ["- b", "-", "- - b", "- b\n- c", "? b", "- b: c", "-\tb", "- &y b", "-\n", "- b\nc: d", "?", "- [a]"].map
    fun t => h ++ p ++ s ++ t

/-- item 1036's five populations -/
def pops : List (List String) :=
  [P957.shapes ++ P957.named ++ P957.opens, P918.pop2, P901.pop 5, P918.pop 3, P957.two]

/-- as the side stands: 879 stops at accepted inputs in item 1036's populations, none at a refused one -/
def rowStands : Bool :=
  pops.map (row 0) ==
    [(47, 16, 14, 0, 0, 0), (3053, 7141, 63, 0, 0, 0), (3980, 2603, 18, 0, 0, 0), (2629, 2039, 80, 0, 0, 0),
     (26656, 20192, 704, 0, 0, 0)]
/-- the candidate and the same-line form: no stop -/
def rowCandidate : Bool :=
  [1, 2].all fun v => pops.map (row v) ==
    [(47, 16, 0, 0, 0, 0), (3053, 7141, 0, 0, 0, 0), (3980, 2603, 0, 0, 0, 0), (2629, 2039, 0, 0, 0, 0),
     (26656, 20192, 0, 0, 0, 0)]
/-- the aimed list: 4,283 stops at accepted and 27 at refused inputs as it stands, none under the candidate -/
def rowFresh : Bool :=
  fresh.length == 19584 && row 0 fresh == (17394, 6129, 4283, 27, 0, 0) &&
    row 1 fresh == (17394, 6129, 0, 0, 0, 0) && row 2 fresh == (17394, 6129, 0, 0, 0, 0)
/-- item 1043's list asks the side and stops nowhere in any form: it tests nothing here -/
def rowAim : Bool :=
  [0, 1, 2].all fun v => row v P1043.aim == (1619, 4381, 0, 0, 0, 0)

/-- the rows; collected behind the chain's last link in `IndicatorRestRowsCollect` -/
def checks (state : IO.Ref Tests.TestCollector) : IO Unit := do
  check state "P1067 A `indicatorRest` as it stands stops at 14, 63, 18, 80 and 704 steps (879) of accepted inputs in item 1036's five populations, at no refused input, and at none of them is the park the content park behind a property (`stayPropB`)" rowStands
  check state "P1067 B with `PropLast` dropped from `SeqAtResidue`, and with it asked on the indicator's line only, the same populations have no stop" rowCandidate
  check state "P1067 C the aimed list (19,584): 4,283 stops at accepted and 27 at refused inputs as the side stands, none of them the content park behind a property; no stop under either candidate" rowFresh
  check state "P1067 D item 1043's list asks the side at 1,619 and 4,381 steps and stops at none in any form: it tests nothing here" rowAim

end Tests.AdversarialInstantiation.P1067
