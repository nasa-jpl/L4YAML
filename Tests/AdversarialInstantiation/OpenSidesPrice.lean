module

public import Tests.AdversarialInstantiation.SavedOnLineRows
public meta import Tests.AdversarialInstantiation.SavedOnLineRows
public import Tests.AdversarialInstantiation.ContentRest
public meta import Tests.AdversarialInstantiation.ContentRest
public import Tests.TraceEnum
public meta import Tests.TraceEnum

/-!
# Item 1036 — the two open sides priced: `indicatorRest` refuted, `closeKeyRest` owes `UnsavedOnLine`

`SideIndicatorRest` fails at accepted inputs: a `-` at its key's column, on a later line than a property
that is the last token, satisfies `IndicatorOwed` through `SeqAt ∧ SeqAtResidue` (`PropLast`), so such a
step of a scan prefix refutes `TraceSides` (through `P869.foldPrefix`, as item 874).  The stop classes and
the `UnsavedOnLine` rows are searches on Boolean mirrors, not proofs; nothing here is a payer.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1036
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackCover

/-! ### `SideIndicatorRest` refuted -/

/-- Step `k` is a block `-` behind a property (not a node), at or left of the level, the top level
a mapping at the `-`'s column. -/
def armB (r : String) (k : Nat) : Bool :=
  let sc := P874.st r k
  let p := P205.prepS sc
  (List.range (k + 1)).all (P874.stepB r) && sc.flowLevel == 0 && (P874.st r (k + 1)).flowLevel == 0 &&
    P287.indicatorArmB sc '-' && P287.okN (scanNextToken_dispatchStructural p '-') &&
    P287.okN (scanNextToken_dispatchFlowIndicators (adOf p) '-') && !P269.nodeLastB sc &&
    P281.propLastB sc && decide ((p.col : Int) ≤ p.currentIndent) &&
    decide (sc.currentIndent ≤ p.currentIndent) &&
    (match levelsOf p with | l :: _ => l == FrameLevel.map p.col | [] => false)

/-- Such a step refutes the sides at its input: `IndicatorOwed` holds there by `SeqAtResidue`'s
`PropLast` disjunct. -/
lemma not_sides_of_arm {r : String} {k : Nat} (h : armB r k = true) : ¬ TraceSides r := fun S => by
  simp only [armB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.not_eq_true',
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, h0⟩, h0'⟩, ha⟩, h1⟩, h2⟩, hnl⟩, hpl⟩, hle⟩, hk⟩, hl⟩ := h
  have h_ok := P874.step_of (hs k (by omega))
  have path := P874.prefix_of k fun j hj => hs j (by omega)
  obtain ⟨hp, hcs, -⟩ := P287.indicatorStep_of ha h_ok
  have g := (framesColonGap_of_sides S).framesKeyGap.framesFlowGap.framesGap.gap
  obtain ⟨-, -, hb, -⟩ := P869.foldPrefix _ _ r g _ path
  obtain ⟨hD, hT, hK, -⟩ := hb h0
  refine S.indicatorRest _ _ _ _ ⟨h_ok, h0, path, hD, hT, hK⟩ h0' hp
    ⟨P287.okN_eq h1, P287.okN_eq h2⟩ hcs (.inl rfl) (P269.not_nodeLast_of hnl)
    (.inr ⟨hle, .inr (.inr ⟨⟨rfl, hk, ?_⟩, .inr (.inl (P287.propLast_of_B hpl))⟩)⟩)
  split at hl
  · rename_i l ks hlv; exact ⟨ks, by rw [hlv]; simp at hl; rw [hl]⟩
  · cases hl

/-- The refuting inputs; all four parse. -/
def refuters : List String := ["a: &x !t\n- b", "a: &x\n  !t\n- b", ": !\n-", "&a a:\n  &a\n-"]

#guard refuters.map (fun r => (P737.parses r, (List.range 12).filter (armB r))) ==
  [(true, [4]), (true, [4]), (true, [2]), (true, [4])]

lemma not_sides_propSeq : ¬ TraceSides "a: &x !t\n- b" := not_sides_of_arm (k := 4) (by native_decide)
lemma not_sides_bareSeq : ¬ TraceSides ": !\n-" := not_sides_of_arm (k := 2) (by native_decide)

/-- The leaf's own reading at the refuters, by the trace enumerator (a search): (traces, each well
formed, the scan's events are the one trace, `wellFormedB`). -/
def leafRow (r : String) : Nat × List Bool × Option Bool × Bool :=
  let tr := Tests.TraceEnum.traces r
  let sc := match scan r with
    | .ok t => some (L4YAML.Proofs.Serialization.TokenEvents.tokenEvents t) | .error _ => none
  (tr.length, tr.map Tests.TraceEnum.wf, sc.map (fun e => tr == [e]),
    L4YAML.Proofs.Serialization.EventsOf.wellFormedB r)

-- One trace, well formed, equal to the scan's events: the falsity is the side's, not the leaf's.
#guard refuters.map leafRow == List.replicate 4 (1, [true], some true, true)

/-! ### The stops of `indicatorRest`, by class -/

/-- The mirror's stops of `indicatorRest` by the shape of the state: (class, accepted, refused). -/
def stopClasses (rs : List String) : List (String × Nat × Nat) := Id.run do
  let mut h : List (String × Nat × Nat) := []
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
              !P269.nodeLastB s && !P287.owedClearB s p c then
            let right := decide (p.currentIndent < (p.col : Int))
            let lv := match levelsOf p with
              | l :: _ => if l == FrameLevel.map p.col then "map@col"
                  else if l == FrameLevel.seq p.col then "seq@col" else "other"
              | [] => "none"
            let k := s!"c={c} right={right} propLast={P281.propLastB s} top={lv} keep={decide (s.currentIndent ≤ p.currentIndent)} sameLine={decide (p.line = s.line)} entryLast={P165.entryLastB s}"
            h := match h.find? (·.1 == k) with
              | some _ => h.map fun x =>
                  if x.1 == k then (x.1, if acc then x.2.1 + 1 else x.2.1, if acc then x.2.2 else x.2.2 + 1) else x
              | none => h ++ [(k, if acc then 1 else 0, if acc then 0 else 1)]
        | _ => pure ()
        s := t
      | _ => fuel := 0
  return h

def stopClass : String :=
  "c=- right=false propLast=true top=map@col keep=true sameLine=false entryLast=false"

-- One class, 879 stops at accepted inputs, none at a refused one: the refuting arm.
#guard [P957.shapes ++ P957.named ++ P957.opens, P918.pop2, P901.pop 5, P918.pop 3, P957.two].map stopClasses ==
  [14, 63, 18, 80, 704].map fun n => [(stopClass, n, 0)]

/-! ### `UnsavedOnLine`'s rows -/

/-- Per open that saved no key, off a value's line: (key possible, key on the open's line,
property last | what `ColonReads` reads). -/
def uRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      if s.flowLevel == 0 && t.flowLevel != 0 then
        if !p.simpleKeyAllowed && !(p.implicitValueLine == some p.line) && P287.nextFlag s b t then
          out := out ++ [s!"possible={p.simpleKey.possible} keyOnLine={p.simpleKey.pos.line == p.line} propLast={P281.propLastB s} | {SavedOnLineRows.colonReadsB r p}"]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

def uHist (rs : List String) : List (String × Nat × Nat) :=
  rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (uRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []

-- One class of open (behind a property whose key is possible on the line).  `ColonReads` holds by the
-- marker at every accepted row; where neither disjunct holds the input is refused.
#guard [P960.unsaved, P960.pop, P957.shapes ++ P957.named ++ P957.opens, P957.two].map uHist ==
  [[("possible=true keyOnLine=true propLast=true | NEITHER", 0, 1104),
    ("possible=true keyOnLine=true propLast=true | marker", 92, 460)],
   [],
   [("possible=true keyOnLine=true propLast=true | NEITHER", 0, 3),
    ("possible=true keyOnLine=true propLast=true | marker", 0, 1)],
   [("possible=true keyOnLine=true propLast=true | NEITHER", 0, 45)]]

end Tests.AdversarialInstantiation.P1036
