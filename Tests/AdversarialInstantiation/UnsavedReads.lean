module

public import Tests.AdversarialInstantiation.RunFullMirror
import all Tests.AdversarialInstantiation.RunFullMirror
public meta import Tests.AdversarialInstantiation.RunFullMirror

/-!
# Item 1044 — `UnsavedReads` and `SideCloseKeyRest` for every input, on the test tree

An open that saved no key while an older key is still possible on its line stands right behind a
property's step that is not clear, so `NoColon` holds there (`noColon_of_notClear`): the marker or the
tab (`ColonReads`, consumed by `colonRefused`) or a key at the top sequence level's column (`SeqKey`,
consumed by `seqKeyRefuses`).  The `SeqKey` rows are never at an accepted input.  Nothing here is a
payer: the chain behind `closeKeyRest_of_unsaved` is on the test tree.  The rows are Boolean mirrors
(`P281.propLastB` where the lemma reads `PropStep`), searches, not proofs.
-/

namespace Tests.AdversarialInstantiation.P1044
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.SavedOnLineRows
open Tests.AdversarialInstantiation.P957 Tests.AdversarialInstantiation.P960
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.Serialization.TraceOf.ContentTransports L4YAML.Proofs.Serialization.TraceOf.KeySide

/-- The saved key stands at the top sequence level's column. -/
def SeqKey (p : ScannerState) : Prop :=
  ∃ top, p.indents.back? = some top ∧ top.isSequence = true ∧ (p.simpleKey.pos.col : Int) = top.column

/-- What an open that saved no key reads when an older key is still possible on its line. -/
def UnsavedReads (input : String) : Prop :=
  ∀ p, Owed input p → p.simpleKeyAllowed = false → p.implicitValueLine ≠ some p.line →
    p.simpleKey.possible = true → p.simpleKey.pos.line = p.line → ColonReads input p ∨ SeqKey p

/-- A base open's step read no directive. -/
lemma open_directives {s p t : ScannerState} {c : Char} (h0 : s.flowLevel = 0) (h_ok : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h1 : 1 ≤ t.flowLevel) : s.directivesPresent = false := by
  obtain ⟨p', c', hp', hk⟩ := step_kind h_ok
  obtain ⟨rfl, rfl⟩ : p' = p ∧ c' = c := by simpa using hp'.symm.trans hp
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
  have hfa : (adOf p').flowLevel = s.flowLevel := by rw [adOf_flowLevel, hfl]
  rcases hk with ⟨-, -, -, hdir⟩ | hm | ⟨hf, -⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have := L4YAML.Proofs.ScannerCorrectness.scanDirective_preserves_flowLevel _ _ hdir; omega
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentStart_preserves_flowLevel p'; omega
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentEnd_preserves_flowLevel _ _ hm; omega
  · rw [← L4YAML.Proofs.ScanStrictCoupling.preprocess_some_directivesPresent hp]; exact hf
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    unfold adOf at hfa; omega
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    unfold adOf at hfa; omega

/-- A base open's landing character is a bracket. -/
lemma open_bracket {s p t : ScannerState} {c : Char} (h0 : s.flowLevel = 0) (h_ok : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h1 : 1 ≤ t.flowLevel) : c = '[' ∨ c = '{' :=
  flow_dispatch_bracket (P960.open_flow h_ok h0 h1 hp)
    (by rw [adOf_flowLevel, L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp, h0])

/-- L1: no base open lands on a node's line off the line's start. -/
lemma nodeLineOpen {input : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (h_ok : scanNextToken s = .ok (some t)) (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h1 : 1 ≤ t.flowLevel)
    (hN : NodeLast s) (hl : p.line = s.line) (hz : s.col ≠ 0) : False := by
  obtain ⟨a, ha⟩ := corr_of_prefix path
  obtain ⟨b, hb⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s a ha p c hp
  have hc := open_bracket h0 h_ok hp h1
  exact (((nodeRest_of_prefix path h0 hN ha).resolve_left (by rw [ha.col_eq]; exact hz)).across_whites
    (preLineWhites s p a b c hp ha hb hl hz)
    (L4YAML.Proofs.LineOpenGuard.head_of_peek hb (L4YAML.Proofs.StreamAccum.preprocess_some_peek hp))
    (by rcases hc with rfl | rfl <;> decide)).toNoOpenHead hc

/-- L2: an unsaved base open right behind a property's step: off its cursor, the key and the stack kept. -/
lemma propOpen {input : String} {r s p t : ScannerState} {c : Char} (hS : PropStep input r s) (h0 : s.flowLevel = 0)
    (h_ok : scanNextToken s = .ok (some t)) (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h1 : 1 ≤ t.flowLevel)
    (hu : p.simpleKeyAllowed = false) : s.col ≠ 0 ∧ p.offset ≠ s.offset ∧ p.simpleKey = s.simpleKey ∧ p.indents = s.indents ∧
      p.implicitValueLine = s.implicitValueLine ∧ p.docStartLine = s.docStartLine := by
  have hb := open_bracket h0 h_ok hp h1
  obtain ⟨pr, h, hr0, q, d, hq, hc, hdc⟩ := hS
  obtain ⟨-, -, hn, hk⟩ := prop_step hr0 hq hc hdc
  have hz := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hdc
    ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hc.2.2
  obtain ⟨a, hca⟩ := corr_of_prefix (pr.step h)
  obtain ⟨_, _, _, h | ⟨-, -, hi, h2, -⟩, -⟩ := L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s a p c hca hp
  · have := (h.2.2.2 (by rw [hca.col_eq]; omega) (by
      unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl)).2.2.1
    rw [hu] at this; cases this
  · refine ⟨by omega, ?_, (h2 hn hk).1, hi hn, L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp,
      L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine _ _ _ hp⟩
    intro ho
    obtain ⟨b, hcb⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s a hca p c hp
    have he : s.peek? = p.peek? := by
      unfold ScannerState.peek?; rw [hca.end_eq, hcb.end_eq, L4YAML.Proofs.TabIndentBridge.preprocess_input hp, ho]
    have hs : L4YAML.Proofs.StreamAccum.NextIsSep s := by
      rcases hdc with rfl | rfl
      · exact L4YAML.Proofs.StreamAccum.dispatchContent_anchor_next hc.2.2
      · exact L4YAML.Proofs.StreamAccum.dispatchContent_tag_next hc.2.2
    unfold L4YAML.Proofs.StreamAccum.NextIsSep at hs
    rw [he, L4YAML.Proofs.StreamAccum.preprocess_some_peek hp] at hs
    rcases hb with rfl | rfl <;> simp at hs <;> exact absurd hs (by decide)

/-- L3: a property's step that is not clear leaves `NoColon`. -/
lemma noColon_of_notClear {input : String} {r s : ScannerState} (hS : PropStep input r s)
    (hn : ¬ PropStepClear input s) : NoColon s := by
  obtain ⟨pr, h, hr0, q, d, hq, hs, hdc⟩ := hS
  by_cases hK : KeyOwed ⟨input.toList, 0⟩ r q s d
  · by_cases hR : PropStepClear input r → PropRunOwed r q d
    · exact noColon_of_owed pr hr0 h hq hs hdc hK hR
    · exact absurd (.more (Classical.not_imp.mp hR).1 pr h hr0 hq hs hdc (Classical.not_imp.mp hR).2) hn
  · exact absurd (.first pr h hr0 hq hs hdc hK) hn

/-- `UnsavedReads` for every input. -/
lemma unsavedReads (input : String) : UnsavedReads input := by
  intro p ⟨sc, c, path, h0, hp, hO, s1, hs1, h1⟩ hu hiv hposs hkl
  have hd := open_directives h0 hs1 hp h1
  have hl : p.line = sc.line := by
    by_cases hl : p.line = sc.line
    · exact hl
    · rw [preLineRearm sc p c hp h0 hl] at hu; cases hu
  have hsa : sc.simpleKeyAllowed = false := by rw [← preLineFlag sc p c hp h0 hl]; exact hu
  rcases stand path h0 hd with ⟨hN, hz⟩ | ⟨r, hS⟩ | ⟨-, h, -⟩
  · exact (nodeLineOpen path h0 hs1 hp h1 hN hl (fun h => by rw [hz h] at hsa; cases hsa)).elim
  · obtain ⟨hz, ho, hk, hi, hv, hds⟩ := propOpen hS h0 hs1 hp h1 hu
    have hn : ¬ PropStepClear input sc := by
      intro hc
      rcases hO with hO | ⟨-, hO⟩
      · rw [hd] at hO; cases hO
      · rcases hO hc with h | h | h | h
        · omega
        · exact hz h
        · exact ho h
        · exact h (by rw [← hk]; exact hkl)
    rcases noColon_of_notClear hS hn with h | h | h | h
    · exact absurd (by rw [hv, hl]; exact h) hiv
    · left; left; unfold ScannerState.markerOnLine; rw [hds, hl, h]; simp
    · right
      unfold SeqTopKey at h
      cases hb : sc.indents.back? with
      | none => rw [hb] at h; cases h
      | some top =>
        rw [hb] at h; simp at h
        exact ⟨top, by rw [hi]; exact hb, h.1, by rw [hk]; exact h.2.symm⟩
    · left; right; rw [hk, ← input_of_prefix path]; exact h
  · rw [h] at hsa; cases hsa

/-- The consumer of `SeqKey`: `:` refuses a key at the top sequence level's column. -/
lemma seqKeyRefuses : ∀ s : ScannerState, scanValueValidate s = .ok () → s.inFlow = false →
    s.simpleKey.possible = true → s.simpleKey.pos.line = s.line → ¬ SeqKey s := by
  intro s h hf hp hl ⟨top, ht, hts, htc⟩
  have hci : s.currentIndent = top.column := by unfold ScannerState.currentIndent; rw [ht]
  unfold scanValueValidate at h
  extract_lets a b c d e f g k at h
  iterate 8
    all_goals ((repeat' split at h) <;> first
      | (simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, reduceCtorEq] at h; done)
      | simp only [a] at h | simp only [b] at h | simp only [c] at h | simp only [d] at h
      | simp only [e] at h | simp only [f] at h | simp only [g] at h | simp only [k] at h | skip)
  all_goals (simp_all; try (simp only [f] at *; omega))

/-- `UnsavedOnLine` off the reads: the marker and the tab by `colonRefused`, the sequence's column by `seqKeyRefuses`. -/
lemma unsavedOnLine_of_reads {input : String} (h : UnsavedReads input) : UnsavedOnLine input := by
  intro p s' q s'' hO hP path' h0' he hiv hind hdoc hq hi hqk hposs h_cl h_kl h_kk
  have hpp : p.simpleKey.possible = true := by rw [← he, ← hqk]; exact hposs
  rcases h p hO hP.1 hP.2 hpp h_kl with hm | hs
  · exact colonRefused input p s' q s'' hm path' h0' he hdoc hq hi hqk hposs h_cl
      (by rw [hqk, he, h_kl, h_cl])
  · have hv := L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue hi.2
    generalize hq' : (if q.allowDirectives then
      { q with allowDirectives := false, documentEverStarted := true } else q) = q' at hv
    have hf : q'.inFlow = false := by
      have := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel s' q ':' hq
      subst hq'; unfold ScannerState.inFlow; split <;> simp <;> omega
    have hk : q'.simpleKey = q.simpleKey := by subst hq'; split <;> rfl
    have hl : q'.line = q.line := by subst hq'; split <;> rfl
    have hi' : q'.indents = q.indents := by subst hq'; split <;> rfl
    have hkk : KeyKept q' := by subst hq'; split <;> exact h_kk
    have hb := (bundle_of_prefix path').cf.key (by rw [he]; exact hpp)
    have h_ql := preprocess_line_ge hq
    have hsl : q.line = s'.line := by
      unfold L4YAML.Proofs.ColFloor.Behind at hb; rw [he, h_kl] at hb; omega
    obtain ⟨top, ht, hts, htc⟩ := hs
    have hci : s'.currentIndent ≤ (s'.col : Int) := by
      unfold L4YAML.Proofs.ColFloor.Behind at hb
      unfold ScannerState.currentIndent; rw [hind, ht]; rw [he, h_kl] at hb; simp only; omega
    have hqi := (preprocess_of_line_eq hq hsl).1 hci
    have := L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok hv
    rw [hkk.clearKey] at this
    exact seqKeyRefuses q' this hf (by rw [hk]; exact hposs) (by rw [hk, hqk, he, hl, h_kl, h_cl])
      ⟨top, by rw [hi', hqi, hind]; exact ht, hts, by rw [hk, hqk, he]; exact htc⟩

lemma closeKeyRest_of_reads {input : String} (h : UnsavedReads input) : SideCloseKeyRest input :=
  closeKeyRest_of_unsaved (unsavedOnLine_of_reads h)

/-- `SideCloseKeyRest` for every input, on the test tree: not a payer, `TraceSidesCensus` reads none of it. -/
lemma sideCloseKeyRest (input : String) : SideCloseKeyRest input := closeKeyRest_of_reads (unsavedReads input)

/-! ### Rows -/

public def seqKeyB (p : ScannerState) : Bool :=
  match p.indents.back? with | some t => t.isSequence && ((p.simpleKey.pos.col : Int) == t.column) | none => false

/-- `UnsavedReads`' rows: per open with its premises true, which disjunct holds. -/
public def rRows (r : String) : List String := Id.run do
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
        if !p.simpleKeyAllowed && !(p.implicitValueLine == some p.line) && P287.nextFlag s b t &&
            p.simpleKey.possible && p.simpleKey.pos.line == p.line then
          out := out ++ [s!"marker={p.markerOnLine} seqKey={seqKeyB p} topSeq={(p.indents.back?.map (·.isSequence)).getD false} keyCol-top={(p.simpleKey.pos.col : Int) - p.currentIndent} propLast={P281.propLastB s}"]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out
public def rH (rs : List String) : List (String × Nat × Nat) :=
  rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (rRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []

/-- Heads, property runs (three across a break), gaps (tab, comment, break, none), opens (unclosed, none). -/
public def aimed : List String :=
  ["", "a: ", "- ", "? ", "a:\n  ", "- a\n- ", "--- ", "a: &y\n", "- &y\n  ", "&y !u\n"].flatMap fun h =>
  ["&x", "!t", "!", "!!t", "!<t>", "&x !t", "&x\n!t", "&x !t\n&z", "&x\n&y !t", "&x\n\n!t &z"].flatMap fun p =>
  ["", " ", "\t", " \t ", "  ", " # c\n", "\n", "\n ", "\n  ", "\r\n", " \n\t", ":", ","].flatMap fun g =>
  ["[a]", "{a: b}", "[", "{", "[a]: b", "{a: b}: c", ""].map fun k => h ++ p ++ g ++ k

/-- L2's rows: per base open right behind a property, the facts `propOpen` concludes. -/
public def lRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      if s.flowLevel == 0 && t.flowLevel != 0 && P281.propLastB s then
        let same := p.line == s.line
        let ok := s.col != 0 && p.offset != s.offset && p.simpleKey.pos.offset == s.simpleKey.pos.offset &&
          p.simpleKey.possible == s.simpleKey.possible && p.simpleKey.pos.line == s.simpleKey.pos.line &&
          p.simpleKey.pos.col == s.simpleKey.pos.col &&
          p.indents.size == s.indents.size && p.implicitValueLine == s.implicitValueLine && p.docStartLine == s.docStartLine
        out := out ++ [s!"sameLine={same} holds={ok} col0={s.col == 0} offEq={p.offset == s.offset}"]
      s := t
    | _ => fuel := 0
  return out
public def lH (rs : List String) : List (String × Nat × Nat) :=
  rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (lRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e => if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []


public def pops : List String := P957.shapes ++ P957.named ++ P957.opens ++ P960.unsaved ++ P960.pop

-- `UnsavedReads`' asked rows: two classes, the `SeqKey` one never at an accepted input.
#guard rH P1043.aim ==
  [("marker=true seqKey=false topSeq=false keyCol-top=5 propLast=true", 18, 72),
   ("marker=false seqKey=true topSeq=true keyCol-top=0 propLast=true", 0, 810)]
#guard rH aimed ==
  [("marker=false seqKey=true topSeq=true keyCol-top=0 propLast=true", 0, 192),
   ("marker=true seqKey=false topSeq=false keyCol-top=5 propLast=true", 48, 96)]
#guard rH pops ==
  [("marker=false seqKey=true topSeq=true keyCol-top=0 propLast=true", 0, 1107),
   ("marker=true seqKey=false topSeq=false keyCol-top=5 propLast=true", 92, 461)]
-- `propOpen`'s facts at every base open behind a property.
#guard lH P1043.aim ==
  [("sameLine=true holds=true col0=false offEq=false", 2376, 1404),
   ("sameLine=false holds=false col0=false offEq=false", 786, 284)]
#guard (aimed.length, lH aimed) ==
  (9100, [("sameLine=true holds=true col0=false offEq=false", 928, 1184),
   ("sameLine=false holds=false col0=false offEq=false", 688, 836)])
#guard lH pops ==
  [("sameLine=true holds=true col0=false offEq=false", 352, 2426),
   ("sameLine=false holds=false col0=false offEq=false", 3, 0)]

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← [``unsavedReads, ``sideCloseKeyRest].mapM fun n => do
    return (n, (← Lean.collectAxioms n).toList)
  let other := fun (ax : List Lean.Name) => ax.filter fun a => !std.contains a && (a.toString.splitOn "_native").length == 1
  Lean.logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.length, other ax)}"
  unless l.all (fun (_, ax) => (other ax).isEmpty) do
    throwError "item 1044: an axiom outside the standard three and `native_decide`"

end Tests.AdversarialInstantiation.P1044
