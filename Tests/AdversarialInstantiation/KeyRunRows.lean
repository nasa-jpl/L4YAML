module

public import Tests.AdversarialInstantiation.HeadPeelBareRows
public import Tests.AdversarialInstantiation.TailPeelRows
public import Tests.AdversarialInstantiation.AheadRestCheck
public import Tests.TraceEnum.PerSite
import all Tests.AdversarialInstantiation.AheadRestCheck
public meta import Tests.AdversarialInstantiation.AheadRestCheck
public meta import Tests.TraceEnum.PerSite
public meta import Tests.AdversarialInstantiation.HeadPeelBareRows

/-!
# Item 975 — candidate B (`keyProps_of_props` on the key's own run): statement, rows, skeleton, model; no proof

`keyProps_of_props` leaves the key's state on `PropFull sc`, which reads the last two real tokens
wherever they stand: behind a value that carries a property, the key's first property makes it true
(item 961).  The candidate reads the key's own run instead: `KeyRunFull`, `PropFull` with its first
property at or behind the saved key.  `KeyPropsB` is the statement; nothing here proves it.

The rows walk every scan step of a directed population.  The premise `TKeyFramesOn true` is a grammar
existential, so a row is ASKED on its decidable conjuncts only (`keyNec`), and a row where no residue
holds is checked against the decidable conjuncts of the conclusion (`keptNec`).  A row that fails
there is a candidate refutation, to be checked at `Prop` level before any text calls it one.
-/

namespace Tests.AdversarialInstantiation.P975
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover
open Tests.AdversarialInstantiation.P961

/-- `PropFull` on the key's own run: its first property stands at or behind the saved key. -/
def KeyRunFull (sc : ScannerState) : Prop :=
  ∃ ts t₁ mid t₂, sc.tokens.toList = ts ++ t₁ :: (mid ++ [t₂]) ∧ t₁.val.isNodeProperty = true ∧
    t₂.val.isNodeProperty = true ∧ (∀ m ∈ mid, m.val = .placeholder) ∧
    sc.simpleKey.pos.offset ≤ t₁.pos.offset

/-- **Candidate B, stated**: `keyProps_of_props` with `KeyRunFull` for `PropFull`. -/
def KeyPropsB : Prop :=
  ∀ {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char} {ks : List FrameLevel},
    TKeyFramesOn true ks sp_start sc → sc.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c → c = '&' ∨ c = '!' →
    (∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e) →
    (TKeyFramesOn true ks sp_start s' ∧ s'.simpleKey.pos.col = sc.simpleKey.pos.col ∧
        levelsOf s' = levelsOf sc) ∨
      (∃ sp_scan sp_mid sp_prep, ScannerSurfCorr sc sp_scan ∧ SSLComments sp_scan sp_mid ∧ sp_mid.col = 0 ∧
        GStar SSWhite sp_mid sp_prep ∧ ScannerSurfCorr s_prep sp_prep) ∨
      (∃ sp_scan, ScannerSurfCorr sc sp_scan ∧ ScannerSurfCorr s_prep sp_scan) ∨
      KeyRunFull sc ∨ (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc)

/-! ## The skeleton: the candidate as a premise of the caller that loses the step -/

/-- `PropRunOwed` with the key's own run for `PropFull`. -/
def PropRunOwedB (sc s_prep : ScannerState) (c : Char) : Prop :=
  sc.line < s_prep.line ∨ sc.col = 0 ∨ s_prep.offset = sc.offset ∨
    KeyRunFull sc ∨ (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc)

/-- Restated (item 1010): the library's rest now reads `PropRunFull` (adjacent tokens), which the candidate's
run does not give — reservations may stand between its two properties — so the run is sent there by `hrun`.
DEAD (item 1010): no scanned state of six populations, read twice, has the run with a reservation inside it
(`P976.midRow`), so `hrun` is not justified by a counterexample; the lemma has no caller. -/
lemma PropRunOwedB.owed {sc s_prep : ScannerState} {c : Char} (hrun : KeyRunFull sc → PropRunFull sc)
    (h : PropRunOwedB sc s_prep c) : PropRunOwed sc s_prep c := by
  rcases h with h | h | h | ⟨ts, t₁, mid, t₂, h, h1, h2, hm, ho⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl (hrun ⟨ts, t₁, mid, t₂, h, h1, h2, hm, ho⟩))))
  · exact .inr (.inr (.inr (.inr h)))

/-- `propKey_of_propKey` off the candidate: the caller's proof, word for word, on the narrower rest. -/
lemma propKey_of_propKeyB (B : KeyPropsB) {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char}
    (hT : TFrames0 sp_start sc) (hK : PropKey sp_start sc) (h0 : sc.flowLevel = 0)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s')) (hc : c = '&' ∨ c = '!') :
    PropKey sp_start s' ∨ PropRunOwedB sc s_prep c := by
  have h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e := by
    obtain ⟨_, _, _, _, _, _, _, _, h_corr, _⟩ := id hT
    exact docFree_back h_corr h_ok h_pre h_c.not_boundary
  have hMc := (ContentStep.marksLe_prep h_c).trans (L4YAML.Proofs.PendingKeySound.preprocess_marksLe h_pre)
  have res : ∀ {ks}, TKeyFramesOn true ks sp_start sc →
      (TKeyFramesOn true ks sp_start s' ∧ s'.simpleKey.pos.col = sc.simpleKey.pos.col ∧
        levelsOf s' = levelsOf sc) ∨ PropRunOwedB sc s_prep c := fun hK => by
    rcases B hK h0 h_pre h_c hc h_back with h | hr | hr | hr
    · exact .inl h
    · rcases propLanding_sides h_pre (.inl hr) with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · rcases propLanding_sides h_pre (.inr hr) with h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr hr)))
  rcases hK with hK | ⟨ks, hK, hl⟩
  · rcases res hK.1 with ⟨hK', hcol, hlv⟩ | hr
    · exact .inl (.inl ⟨by rw [pendLevels_of_eq hlv]; exact hK'.remark hMc _, fun l ks hl => by
        rw [hlv] at hl; rw [hcol]; exact hK.2 l ks hl⟩)
    · exact .inr hr
  · rcases res hK with ⟨hK', hcol, hlv⟩ | hr
    · exact .inl (.inr ⟨ks, hK'.remark hMc _, by rw [hlv, hcol]; exact hl⟩)
    · exact .inr hr

#print axioms propKey_of_propKeyB

/-! ## The rows -/

/-- `KeyRunFull`, decided on the token list. -/
def keyFullB (s : ScannerState) : Bool :=
  match s.tokens.toList.reverse with
  | t₂ :: r => t₂.val.isNodeProperty &&
      (match r.dropWhile (fun t => isPh t.val) with
        | t₁ :: _ => t₁.val.isNodeProperty && decide (s.simpleKey.pos.offset ≤ t₁.pos.offset)
        | [] => false)
  | [] => false

def nextSepB (s : ScannerState) : Bool :=
  match s.peek? with
  | none => true
  | some ch => L4YAML.CharPredicates.isBlankBool ch || ch == ',' || ch == ']' || ch == '}' ||
      (ch == ':' && (match s.peekAt? 1 with
        | none => true
        | some n => L4YAML.CharPredicates.isBlankBool n || (s.inFlow && (n == ',' || n == ']' || n == '}'))))

/-- The decidable conjuncts of `TKeyFramesOn true`. -/
def keyNec (s : ScannerState) : Bool :=
  s.simpleKey.possible && lastProp s == some true && !s.allowDirectives && nextSepB s &&
    !s.needIndentCheck && !s.simpleKeyAllowed

def lastKind (s : ScannerState) : Option Bool := s.tokens.back?.map fun t => t.val.isAnchorProperty

/-- The scan's steps `(sc, s')`, in order. -/
def steps (input : String) : List (ScannerState × ScannerState) := Id.run do
  let mut s := scanSeed input
  let mut out := #[]
  for _ in [0:(input.utf8ByteSize + 1) * 4] do
    match scanNextToken s with
    | .ok (some s') => out := out.push (s, s'); s := s'
    | _ => break
  return out.toList

/-- `KeyRunFull` by the token index: the run's first property at or behind the saved key's slot. -/
def keyFullIxB (s : ScannerState) : Bool :=
  let ts := s.tokens.toList
  match ts.reverse with
  | t₂ :: r => t₂.val.isNodeProperty &&
      (match r.dropWhile (fun t => isPh t.val) with
        | t₁ :: r' => t₁.val.isNodeProperty && decide (s.simpleKey.tokenIndex ≤ r'.length)
        | [] => false)
  | [] => false

/-- The grammar half the step changes: `[96]` read by the twin from the saved key to `s'`'s cursor
(`TCNsProperties 0 .blockKey sp_key sp_scan` with `sp_key` at the saved key; a search, not a proof). -/
def gramB (input : String) (sc s' : ScannerState) : Bool :=
  let rest := (P944.posAt input s'.offset s'.col).chars.length
  (Tests.TraceEnum.tProperties 0 .blockKey
    (P944.posAt input sc.simpleKey.pos.offset sc.simpleKey.pos.col)).any
      fun (p, _) => p.chars.length == rest

/-- One row per asked step: `acc|ref`, the step's index, the class, and four marks.  `residue` = one
of the candidate's sides holds (the statement says nothing); `kept` = none holds and the conclusion's
decidable conjuncts hold; `REFUTE?` = none holds and one of them fails.  `gain` = `PropFull` holds
and `KeyRunFull` does not; `key` = the slot behind the saved one is a `key` token at the scan's end (else the
property is a value's own and the row is over-counted); `gram` = the grammar half by the twin;
`ix` = the offset and the index readings of `KeyRunFull` agree. -/
def rowsOf (input : String) (st : List (ScannerState × ScannerState)) : List String :=
  let acc := match parseYaml input with | .ok _ => "acc" | .error _ => "ref"
  let fin := (st.getLast?.map (·.2)).getD (scanSeed input)
  st.zipIdx.filterMap fun ((sc, s'), n) =>
    match scanNextToken_preprocess sc with
    | .ok (some (p, c)) =>
      let content := (match scanNextToken_dispatchFlowIndicators (adOf p) c with | .ok (some _) => false | _ => true) &&
        (match scanNextToken_dispatchBlockIndicators (adOf p) c with | .ok none => true | _ => false) &&
        !atDocumentStart p && !atDocumentEnd p
      if sc.flowLevel == 0 && (c == '&' || c == '!') && content && keyNec sc then
        let landing := decide (sc.line < p.line) || sc.col == 0 || p.offset == sc.offset
        let dup := (c == '&' && lastKind sc == some true) || (c == '!' && lastKind sc == some false)
        let old := landing || fullB sc.tokens.toList || dup
        let new := landing || keyFullB sc || dup
        let keptNec := keyNec s' && s'.simpleKey.pos.col == sc.simpleKey.pos.col && levelsOf s' == levelsOf sc
        let cls := if new then "residue" else if keptNec then "kept" else "REFUTE?"
        let isKey := (fin.tokens.toList[sc.simpleKey.tokenIndex + 1]?.map (·.val == .key)).getD false
        some s!"{acc} | {n} | {cls}{if old && !new then " gain" else ""}{if isKey then " key" else ""}{
          if gramB input sc s' then " gram" else ""}{if keyFullB sc == keyFullIxB sc then " ix" else ""}"
      else none
    | _ => none

def rows (input : String) : List String := rowsOf input (steps input)

def sp (n : Nat) : String := String.ofList (List.replicate n ' ')

/-- Directed: an opener, a previous node with or without properties (one, two, across a line), a gap
(a break, a blank line, a comment), then at column 0 or 2 a key behind a run of properties. -/
def pop : List String :=
  ["a: ", "- ", "a:\n  ", "? ", "- a: ", ""].flatMap fun o =>
  ["&x", "!t", "&x !t", "&x\n  !t", "b", "&x b", ""].flatMap fun v =>
  ["\n", "\n\n", " # c\n", "\n  # c\n"].flatMap fun g =>
  [0, 2].flatMap fun d =>
  ["&y !u b: c", "!u &y b: c", "&y  !u b: c", "&y\t!u b: c", "&y !u\n" ++ sp d ++ "b: c", "&y\n" ++ sp d ++ "!u b: c",
   "&y &z b: c", "!u !v b: c", "&y !u &z b: c", "&y !u : c", "&y !u [b]: c", "&y !u \"b\": c", "&y !u *x : c",
   "&y !u b", "&y !u", "&y b: c"].map fun k => o ++ v ++ g ++ sp d ++ k

/-- The classes with their counts: a row with its step index dropped. -/
def tally (ins : List String) : List (String × Nat) :=
  let all := ins.flatMap fun i => (rows i).map fun r =>
    match r.splitOn " | " with | [a, _, c] => a ++ " " ++ c | _ => r
  (all.eraseDups.mergeSort (· ≤ ·)).map fun k => (k, (all.filter (· == k)).length)

/-- The sweep's reading, by class: `acc|ref`, the class, the marks.  No `REFUTE?` class, every `kept`
row carries `gram`, every row `ix`; of the 3,596 rows at members 2,000 (392 kept, 1,608 residue)
carry no `key` — a value's own property, over-counted as asked. -/
def expected : List (String × Nat) :=
  [("acc kept gain key gram ix", 1092), ("acc kept gram ix", 392), ("acc kept key gram ix", 504),
   ("acc residue ix", 1608), ("ref kept gain gram ix", 972), ("ref kept gram ix", 1168), ("ref residue ix", 2152)]

-- Directed: both of item 961's inputs are in the population; step 5 is the step the caller loses.
#guard pop.contains in1 && pop.contains in2
#guard rows in1 == ["acc | 3 | residue ix", "acc | 4 | residue ix", "acc | 5 | kept gain key gram ix"]
#guard rows in2 == ["acc | 3 | kept gram ix", "acc | 4 | residue ix", "acc | 5 | kept gain key gram ix"]


/-! ## The counter-model attempt (ruling (b), stop 60 lines) -/

/-- A state no scan reaches: the scan of `⏎&y !u &z b: c` behind `!u`, its `&y` token moved to the
line above (offset 0, line 0), in front of the saved key. -/
def cm : ScannerState :=
  let s := stateAt "\n&y !u &z b: c" 2
  { s with tokens := s.tokens.modify 3 fun t => { t with pos := ⟨0, 0, 0⟩ } }

/-- What the real state and the model answer to the third property. -/
def third (s : ScannerState) : String :=
  match scanNextToken s with
  | .ok (some _) => "ok" | .ok none => "end" | .error _ => "refused"

-- The scanner refuses a third property on the real state and takes it on the model.
#guard third (stateAt "\n&y !u &z b: c" 2) == "refused"
#guard third cm == "ok"
-- The model: `PropFull`, not `KeyRunFull` (either reading), depth 0, the step asked.
#guard fullB cm.tokens.toList && !keyFullB cm && cm.flowLevel == 0
-- At the model the row is kept and gained with NO grammar mark, and the index reading of `KeyRunFull` holds.
#guard keyFullIxB cm
#guard (match scanNextToken cm with | .ok (some s) => rowsOf "\n&y !u &z b: c" [(cm, s)] | _ => []) == ["ref | 0 | kept gain"]

/-- The model's input, and what the first step of the library's chain to its key's state reads. -/
def cmIn : String := "\n&y !u &z b: c"

lemma cm_propKey1 : PropKey ⟨cmIn.toList, 0⟩ (stateAt cmIn 1) := by
  have hc : (pre cmIn 0).2 = '&' := by native_decide
  have hcs := content_step cmIn 0 (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by rw [hc]; decide)
  refine (propAhead_of_prop (scanSeed_frames0 cmIn) (by native_decide : (stateAt cmIn 0).flowLevel = 0)
    (pre_eq cmIn 0 (by native_decide)) hcs (step_eq cmIn 0 (by native_decide)) (.inl hc)).resolve_right ?_
  have hlv : levelsOf (pre cmIn 0).1 = [] := by native_decide
  have hci : ¬ (((pre cmIn 0).1.col : Int) ≤ (pre cmIn 0).1.currentIndent) := by native_decide
  have hw : ¬ KeyWhiteRun (stateAt cmIn 0) (pre cmIn 0).1 := by
    rintro ⟨sa, sb, sl, hc, -, -, ⟨rfl, h⟩ | ⟨-, hsuf, sa', sb', hg1, -, hhead, -⟩⟩
    · exact h (by rw [hc.col_eq]; native_decide)
    · obtain ⟨pr, he, -⟩ := hc.input_prefix
      have hm : '\t' ∈ sa'.chars := by
        cases hx : sa'.chars with
        | nil => rw [hx] at hhead; cases hhead
        | cons x xs => rw [hx] at hhead; simp at hhead; simp [hhead]
      have h3 : '\t' ∈ (stateAt cmIn 0).input.toList := by
        rw [he]; exact List.mem_append_right _ (((gstar_suffix hg1).trans hsuf).subset hm)
      exact absurd h3 (by native_decide)
  rintro (h | h | ⟨-, h | ⟨-, (⟨⟨ks, h⟩, -⟩ | ⟨-, -, h | h⟩ | ⟨⟨ks, h⟩, -⟩)⟩⟩)
  · exact absurd (hc.symm.trans h) (by decide)
  · exact absurd (hc.symm.trans h) (by decide)
  · exact h (by native_decide)
  · exact absurd (hlv.symm.trans h) (by simp)
  · rcases h with h | ⟨sp, -, -, h⟩ | ⟨h, -⟩ | ⟨-, -, ks, h⟩
    · obtain ⟨_, _, _, _, _, h, _⟩ := h; exact absurd h (by native_decide)
    · exact absurd h (by native_decide)
    · exact hw h
    · exact absurd (hlv.symm.trans h) (by simp)
  · exact hci h
  · exact absurd (hlv.symm.trans h) (by simp)

#print axioms cm_propKey1

open Tests

/-- item 962's rows and those before, then this item's sweep (executable-only) -/
public def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P971.collect
  let state ← IO.mkRef ({ category := "P975" } : Tests.TestCollector)
  check state "P975 B candidate B on 5,376 directed inputs (1,992 members), 7,888 asked steps: no decidable refutation; `[96]` read from the saved key at all 4,128 kept steps; 2,000 of 3,596 member steps are a value's own property" (pop.length == 5376 && tally pop == expected)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P975
