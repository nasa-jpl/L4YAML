module

public import Tests.AdversarialInstantiation.ContentRestClassesRows
public meta import Tests.AdversarialInstantiation.ContentRestClassesRows
public meta import Tests.AdversarialInstantiation.ContentRestClassesPrice

@[expose] public section

/-!
# Item 948, first step — `AboveLeft` PRICED: rows, the two missing facts, the route

`P945.AboveLeft` and the facts its route reads, at every state of every scan.  A search, not a proof.
-/

namespace Tests.AdversarialInstantiation.P948
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- Depth 3 and 4, runs of one to five properties, every dedent; then the same with CR and CRLF. -/
def deep : List String :=
  let runs := ["&x", "!t", "&x !t", "!t &x", "&x !t &y", "&x !t &y !u", "&x !t &y !u &z",
    "&x\n      !t", "&x\n      !t\n      &y\n      !u", "&x # c", "&x\n\n"]
  let heads := ["a:\n  b:\n    c: ", "a:\n  b:\n    c:\n      d: ", "- - - ", "- a:\n    - b:\n        c: ",
    "a:\n- b:\n  - c: ", "? a:\n    b: "]
  let tails := ["\ne", "\n  e", "\n    e", "\n      e", "\ne: f", "\n  e: f", "\n    e: f", "\n- e",
    "\n  - e", "\n&w e", "\n  !v e: f", "\n*x", "\n    *x", "\n"]
  let lf := heads.flatMap fun h => runs.flatMap fun r => tails.map fun t => h ++ r ++ t
  lf ++ lf.map (·.replace "\n" "\r") ++ lf.map (·.replace "\n" "\r\n")

structure Row where
  base : Bool
  flow : Bool
  left : Bool
  propLast : Bool
  realPrev : Bool
  above : Bool
  /-- Fact A: the park's last token is on the cursor's line, left of it; the level is left of it. -/
  tLine : Bool
  tCol : Bool
  lvl : Bool
  /-- Fact B: the preprocess never goes back a line; on its line it never goes left. -/
  lineGe : Bool
  sameRight : Bool
  crossed : Bool
  /-- Fact C: behind the preprocess the last real token is the park's last. -/
  prevIsLast : Bool
  depth : Nat
  props : Nat

/-- One row per state of the scan whose preprocess reads a character, the refusing state included. -/
def rows (r : String) : List Row := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    let nxt := scanNextToken s
    match scanNextToken_preprocess s with
    | .ok (some (q, _)) =>
      let t := s.tokens.back?
      out := out ++ [{
        base := (match nxt with | .ok (some _) => true | _ => false) && s.flowLevel == 0
        flow := s.flowLevel != 0, left := decide ((q.col : Int) ≤ q.currentIndent)
        propLast := t.any (·.val.isNodeProperty)
        realPrev := P287.realPrevB q, above := P287.propAboveB q
        tLine := t.any (·.pos.line == s.line), tCol := t.any (·.pos.col < s.col)
        lvl := decide (s.currentIndent < (s.col : Int))
        lineGe := s.line ≤ q.line, sameRight := q.line != s.line || s.col ≤ q.col
        crossed := s.line < q.line
        prevIsLast := prevRealIdx? q.tokens q.tokens.size == some (s.tokens.size - 1)
        depth := s.indents.size
        props := (s.tokens.toList.reverse.takeWhile fun m =>
          m.val.isNodeProperty || m.val == .placeholder).countP (·.val.isNodeProperty) }]
    | _ => pure ()
    match nxt with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- `AboveLeft`'s text at a state: at or left of the level, a property last, no `RealPrev`. -/
def T (x : Row) : Bool := x.left && x.propLast && !x.realPrev

def preds : List (Row → Bool) :=
  [ -- 0–1 `AboveLeft` at every state: reach, refuters; 2–3 at base steps
    T, fun x => T x && !x.above, fun x => x.base && T x, fun x => x.base && T x && !x.above,
    -- 4–7 the text by depth past 2 (three levels open and more) and by run length past three
    fun x => T x && x.depth ≥ 4, fun x => T x && x.depth ≥ 4 && !x.above,
    fun x => T x && x.props ≥ 4, fun x => T x && x.props ≥ 4 && !x.above,
    -- 8–11 fact A at every park that ends in a property: reach; off the line; not left; level not left
    fun x => x.propLast, fun x => x.propLast && !x.tLine, fun x => x.propLast && !x.tCol,
    fun x => x.propLast && !x.flow && !x.lvl,
    -- 12–14 fact B at every state: reach; back a line; left on its line
    fun _ => true, fun x => !x.lineGe, fun x => !x.sameRight,
    -- 15–17 fact C: the text; the last real token is not the park's; the landing did not cross
    T, fun x => T x && !x.prevIsLast, fun x => T x && !x.crossed,
    -- 18 fact A's level conjunct inside a flow collection
    fun x => x.propLast && x.flow && !x.lvl,
    -- 19–20 a park behind a run of three properties and more, of four and more: any state
    fun x => x.props ≥ 3, fun x => x.props ≥ 4 ]

def tally (rs : List String) : List (Nat × Nat) :=
  rs.foldl (fun acc r =>
    let xs := rows r
    let ok := P869.cls r == 0
    (acc.zip preds).map fun (a, f) => let n := (xs.filter f).length
      if ok then (a.1 + n, a.2) else (a.1, a.2 + n)) (preds.map fun _ => (0, 0))

#guard (deep.length, (deep.filter (P869.cls · == 0)).length) ==
  (2772, 666)

#guard tally P918.pop2 ==
  [(747, 2935), (0, 0), (747, 1368), (0, 0), (90, 526), (0, 0), (0, 0), (0, 0), (6463, 17441), (0, 0), (0, 0), (0, 0),
  (25989, 50898), (0, 0), (0, 0), (747, 2935), (0, 0), (0, 0), (0, 0), (144, 2688), (0, 0)]

#guard tally P926.pop ==
  [(3600, 9000), (0, 0), (3600, 3825), (0, 0), (1080, 3120), (0, 0), (0, 0), (0, 0), (32480, 62695), (0, 0), (0, 0),
  (0, 0), (124240, 179765), (0, 0), (0, 0), (3600, 9000), (0, 0), (0, 0), (0, 0), (4290, 10525), (1040, 200)]

#guard tally (P918.pop 3) ==
  [(276, 1278), (0, 0), (276, 690), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (13931, 17750), (0, 0), (0, 0), (0, 0),
  (36559, 50239), (0, 0), (0, 0), (276, 1278), (0, 0), (0, 0), (0, 0), (22, 209), (0, 0)]

#guard tally P931.extra ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (46, 30), (0, 0), (0, 0), (0, 0), (193, 115), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (9, 0), (1, 0)]

#guard tally P929.dedent ==
  [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 5), (0, 0), (0, 0), (0, 0), (24, 31), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (1, 0)]

#guard tally P928.flowPop ==
  [(0, 2700), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (3270, 28390), (0, 0), (0, 0), (0, 0),
  (12365, 94535), (0, 0), (0, 0), (0, 2700), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

#guard tally P945.extra ==
  [(3, 2), (0, 0), (3, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (38, 37), (0, 0), (0, 0), (0, 0), (169, 185), (0, 0),
  (0, 0), (3, 2), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

#guard tally deep ==
  [(63, 381), (0, 0), (63, 207), (0, 0), (63, 381), (0, 0), (0, 0), (0, 0), (915, 3903), (0, 0), (0, 0), (0, 0),
  (6681, 19407), (0, 0), (0, 0), (63, 381), (0, 0), (0, 0), (0, 0), (0, 168), (0, 0)]

#guard tally (deep.take 924) ==
  [(21, 127), (0, 0), (21, 69), (0, 0), (21, 127), (0, 0), (0, 0), (0, 0), (305, 1301), (0, 0), (0, 0), (0, 0),
  (2227, 6469), (0, 0), (0, 0), (21, 127), (0, 0), (0, 0), (0, 0), (0, 56), (0, 0)]

#guard tally ((deep.drop 924).take 924) ==
  [(21, 127), (0, 0), (21, 69), (0, 0), (21, 127), (0, 0), (0, 0), (0, 0), (305, 1301), (0, 0), (0, 0), (0, 0),
  (2227, 6469), (0, 0), (0, 0), (21, 127), (0, 0), (0, 0), (0, 0), (0, 56), (0, 0)]

#guard tally (deep.drop 1848) ==
  [(21, 127), (0, 0), (21, 69), (0, 0), (21, 127), (0, 0), (0, 0), (0, 0), (305, 1301), (0, 0), (0, 0), (0, 0),
  (2227, 6469), (0, 0), (0, 0), (21, 127), (0, 0), (0, 0), (0, 0), (0, 56), (0, 0)]

/-- The text by the length of the run behind the park: one, two, three and more properties.  Behind four
and more it is VACUOUS on every population (reading 6 of `preds`). -/
def byRun (rs : List String) : List (Nat × Nat) :=
  [1, 2, 3].map fun k => rs.foldl (fun a r =>
    let n := ((rows r).filter fun x => T x && (if k == 3 then x.props ≥ 3 else x.props == k)).length
    if P869.cls r == 0 then (a.1 + n, a.2) else (a.1, a.2 + n)) (0, 0)

#guard [P918.pop2, P926.pop, P918.pop 3, P928.flowPop, deep].map byRun ==
  [[(83, 243), (664, 1882), (0, 810)], [(400, 500), (3200, 5800), (0, 2700)], [(115, 473), (161, 749), (0, 56)],
  [(0, 300), (0, 2400), (0, 0)], [(36, 249), (27, 132), (0, 0)]]

/-! ## The two missing facts and the route

Fact B is on the tree for `skipToContent` and lifts to the preprocess here (route compiles, not a
payment).  Fact A along a scan and fact C stay OPEN, as hypotheses. -/

/-- Fact B: a preprocess that stays on its line does not go left.  Route compiles, not a payment. -/
lemma preprocess_col_ge_of_line_eq {sc p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (p, c))) (h_line : p.line = sc.line) :
    sc.col ≤ p.col := by
  obtain ⟨s_u, s_skip, h_skip, h_save, h_u⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have hl_u : s_u.line = s_skip.line := by
    rcases h_u with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _
  have hc_u : s_u.col = s_skip.col := by
    rcases h_u with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ColFloor.unwindIndents_col _ _
  have hl : s_skip.line = sc.line := by
    rw [← hl_u, ← h_line, h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have := L4YAML.Proofs.StaleCursorFloor.skipToContent_col_ge_of_line_eq h_skip hl
  rw [h_save, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_col,
    L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_col, hc_u]
  exact this

/-- The name walk never moves left (the library's copy is private). -/
lemma nameLoop_col_ge (fuel : Nat) : ∀ (s : ScannerState) (name : String),
    s.col ≤ (collectAnchorNameLoop s name fuel).2.col := by
  induction fuel with
  | zero => intro s name; exact Nat.le_refl _
  | succ fuel' ih =>
    intro s name
    unfold collectAnchorNameLoop
    split
    · rename_i c hpk
      split
      · rename_i hchar
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchar
        have := ih s.advance (name.push c)
        rw [L4YAML.Proofs.ScalarWalkColFloor.advance_col_succ_of_peek hpk hchar.1.1.2] at this
        omega
      · exact Nat.le_refl _
    · exact Nat.le_refl _

/-- Fact A, the anchor's half at one step: the scan moves the cursor strictly right.  Route compiles,
not a payment; the tag's half reads three private walks of `LineOpenGuard.lean` and is not built here. -/
lemma anchor_col_lt {s s' : ScannerState} {c : Char} {b : Bool}
    (hpk : s.peek? = some c) (hnb : CharPredicates.isLineBreakBool c = false)
    (hok : scanAnchorOrAlias s b = .ok s') : s.col < s'.col := by
  unfold scanAnchorOrAlias at hok
  simp only [] at hok
  split at hok
  · cases hok
  · injection hok with h_eq; subst h_eq
    have h1 := L4YAML.Proofs.ScalarWalkColFloor.advance_col_succ_of_peek hpk hnb
    have h2 := nameLoop_col_ge (s.inputEnd - s.advance.offset) s.advance ""
    show s.col < (collectAnchorNameLoop s.advance "" (s.inputEnd - s.advance.offset)).2.col
    omega

/-- OPEN, fact A along a scan: a park that ends in a property has it on the cursor's line, and the
cursor right of the level. -/
def PropPark (input : String) : Prop :=
  ∀ sc, ScanPrefix input sc → sc.flowLevel = 0 → ∀ t, sc.tokens.back? = some t →
    t.val.isNodeProperty = true → t.pos.line = sc.line ∧ sc.currentIndent < (sc.col : Int)

/-- OPEN, fact C: with no `RealPrev` behind the preprocess, its last real token is the park's last. -/
def PrevLast : Prop :=
  ∀ (sc p : ScannerState) (c : Char) t, scanNextToken_preprocess sc = .ok (some (p, c)) →
    sc.tokens.back? = some t → t.val.isNodeProperty = true → ¬ RealPrev p →
    ∃ i, prevRealIdx? p.tokens p.tokens.size = some i ∧ p.tokens[i]! = t

/-- `AboveLeft` off the two open goals: route, not a payment; `PropPark` and `PrevLast` are unproved. -/
lemma aboveLeft_of_goals {input : String} (hA : PropPark input) (hC : PrevLast) :
    P945.AboveLeft input := by
  intro sc s' p c A h_left ⟨t, hb, hp⟩ h_nr
  have h_pre := A.2.2.1
  have b := bundle_of_prefix A.1.2.2.1
  obtain ⟨h_tl, h_lvl⟩ := hA sc A.1.2.2.1 A.1.2.1 t hb hp
  have h_ci := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le h_pre b.mono b.base
  have h_ge := preprocess_line_ge h_pre
  have h_lt : sc.line < p.line := by
    rcases Nat.lt_or_ge sc.line p.line with h | h
    · exact h
    · have := preprocess_col_ge_of_line_eq h_pre (by omega)
      omega
  obtain ⟨i, h_i, h_t⟩ := hC sc p c t h_pre hb hp h_nr
  exact ⟨i, h_i, by rw [h_t]; exact hp, by rw [h_t, h_tl]; exact h_lt⟩

/-- The side off the two open goals, through item 947's library lemmas: route, not a payment. -/
lemma sides_of_goals {input : String} (hA : PropPark input) (hC : PrevLast) : SideContentRest input :=
  P947.sides_of_aboveLeft (aboveLeft_of_goals hA hC)

end Tests.AdversarialInstantiation.P948
