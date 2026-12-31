import Tests.Guards.Proofs.PlainKeyPieces
import Tests.Guards.Proofs.ValStartRight
import Tests.Guards.Proofs.OwedAliasStep
import Tests.AdversarialInstantiation.PlainHeadRows
/-! Item 1050: the bare plain walk with `MarkerSide`, the head and the saved key paid on the closed path.  Items
1029's and 1030's lemmas of the plain arm stand here (moved, statements unchanged).  `P1023R.AllowedPlain` is FALSE
as stated (`P1050`'s compiled witnesses, behind a property); `AllowedBare` is its restatement at a bare step.
`KeyStop`, `Pick`, `RouteA`, `BlankDone` stay open: `BareRest` is not the whole remainder. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf corr_of_prefix)
open L4YAML.Proofs.DirectiveRuns (vals toks)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.NodeWalkPrice L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainSidesCorrected
open L4YAML.Tests.Guards.PlainKeyShared L4YAML.Tests.Guards.PlainLoopFacts L4YAML.Tests.Guards.PlainKeyPieces
open L4YAML.Tests.Guards.OwedStepFacts
open Tests.AdversarialInstantiation.P1023H Tests.AdversarialInstantiation.P1023R
namespace L4YAML.Tests.Guards.PlainGlue
variable {i : String} {s s' p : ScannerState} {c : Char}

/-- where the plain arm takes a state the separations end at the content character, which may start a plain -/
lemma plain_land (path : ScanPrefix i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hat : Arm.plain.At p c s') :
    ∃ r0, skipSep (surf i s) = ⟨c :: r0, p.col⟩ ∧ ScannerSurfCorr p ⟨c :: r0, p.col⟩ ∧
      canStartPlainScalarBool c r0.head? (adOf p).inFlow = true := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨q, hq, hsk⟩ := land_skip hcorr hpre
  obtain ⟨r, rfl⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hq
    (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre)
  have hst := plain_start hat.2.1 hat.2.2
  rw [peekAt_of_corr (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq) 1] at hst
  have hst' : canStartPlainScalarBool c r.head? (adOf p).inFlow = true := by simpa [List.head?_eq_getElem?] using hst
  exact ⟨r, by rw [surf_of_corr (input_of_prefix path) hcorr, hsk, skipSep_stop (start_sepStop hst' _ _)], hq, hst'⟩

/-- a character that may start a plain is `PlainP`'s, in and out of flow -/
lemma plainP_of_start {r : List Char} {fl : Bool} (h : canStartPlainScalarBool c r.head? fl = true) : PlainP c r := by
  unfold canStartPlainScalarBool at h
  split at h
  · rename_i hc
    have hb : blankHead r = false := by
      cases r with
      | nil => simp at h
      | cons n r' =>
        simp only [List.head?_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
        have h1 := h.1.1.1.1; have h2 := h.1.1.1.2
        simp only [blankHead, List.head?_cons, Option.all_some]
        simp only [isWhiteSpaceBool, isSpaceBool, isTabBool, isLineBreakBool, isLineFeedBool, isCarriageReturnBool,
          Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h1 h2
        simp [h1.1, h1.2, h2.1, h2.2]
    rcases hc with rfl | rfl | rfl <;>
      exact ⟨⟨by decide, by decide, by decide, by decide, fun _ => hb⟩, by simp [PropP], by decide, by decide⟩
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at h
    obtain ⟨⟨⟨⟨hi, hw⟩, hl⟩, hpr⟩, hbom⟩ := h
    have hx : ∀ x : Char, isIndicatorBool x = true → c ≠ x := fun x hx e => by rw [e, hx] at hi; cases hi
    exact ⟨⟨⟨fun e => by simp [(isLineBreak_iff c).mpr e] at hl, fun e => by simp [(isWhiteSpace_iff c).mpr e] at hw,
      (isPrintable_iff c).mp hpr, hbom⟩, hx _ (by decide), hx _ (by decide), hx _ (by decide),
      fun e => (hc (by rcases e with e | e | e <;> simp [e])).elim⟩,
      by rintro (e | e) <;> exact hx _ (by decide) e, hbom, hx _ (by decide)⟩

/-- **`PlainHeadAt`, proved**, at every flow level -/
lemma plainHeadAt (i : String) : PlainHeadAt i := fun _ p c _ path hpre hat => by
  obtain ⟨r0, hsk, -, hst⟩ := plain_land path hpre hat
  exact ⟨c, r0, p.col, hsk, plainP_of_start hst⟩

/-- at a document marker the structural dispatcher does not fall through -/
lemma structural_at_marker {sp : SurfPos} (hcorr : ScannerSurfCorr p sp) (hm : SCForbidden sp) :
    scanNextToken_dispatchStructural p c ≠ .ok none := by
  have hk := fun n => peekAt_of_corr hcorr n
  have hcol : p.col = 0 := by rw [← hcorr.col_eq]; cases hm <;> rfl
  have hbl : ∀ (x : Char) (r : List Char), isMarkerFollower (x :: r) → isBlankBool x = true := fun x _ hf =>
    hf.elim (fun h => by simp [isBlankBool, (isWhiteSpace_iff x).mpr h])
      (fun h => by simp [isBlankBool, (isLineBreak_iff x).mpr h])
  have hb : atDocumentStart p = true ∨ atDocumentEnd p = true := by
    cases hm with
    | directivesEnd rest hf => left; cases rest with
      | nil => simp [atDocumentStart, hcol, hk]
      | cons x r => simp [atDocumentStart, hcol, hk, hbl x r hf]
    | documentEnd rest hf => right; cases rest with
      | nil => simp [atDocumentEnd, hcol, hk]
      | cons x r => simp [atDocumentEnd, hcol, hk, hbl x r hf]
  intro h
  unfold scanNextToken_dispatchStructural at h
  by_cases hfl : p.inFlow = true <;> rcases hb with hb | hb <;>
    simp [hcol, hfl, hb, bind, Except.bind, pure, Except.pure] at h <;> (repeat' split at h) <;> simp_all

/-- **`MarkerFreeAt`, proved**, for every input -/
lemma markerFreeAt (i : String) : MarkerFreeAt i := fun _ p c _ path hpre hat hm => by
  obtain ⟨r0, hsk, hq, -⟩ := plain_land path hpre hat
  exact structural_at_marker hq (hsk ▸ hm) hat.1

/-- the plain arm keeps the saved key: the dispatcher's last branch is `scanPlainScalar`, which keeps it (landed) -/
lemma kept_plain {p s' : ScannerState} {c : Char} (hat : Arm.plain.At p c s') : s'.simpleKey = p.simpleKey := by
  obtain ⟨-, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hc⟩ := hat
  have had : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  rw [← had]
  unfold scanNextToken_dispatchContent at hc
  simp only [beq_iff_eq, Bool.or_eq_true, h1, h2, h3, h4, h5, h6, h7, or_self, ↓reduceIte] at hc
  split at hc
  · exact L4YAML.Proofs.ScannerCorrectness.scanPlainScalar_preserves_simpleKey _ _ hc
  · simp at hc
/-- `PossiblePlain` at every step: the landed save `P1026L.atSave` cites (it takes no scan prefix), kept by the arm -/
lemma possiblePlain (s s' : ScannerState) : PossiblePlain s s' := fun p c hpre hat ha hfl => by
  rw [kept_plain hat]; exact (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_post ha hfl hpre).1

/-- `MarkerSide`, on the closed path -/
lemma markerSide : MarkerSide := fun i s s' p c path hpre hat => markerFreeAt i s p c s' path hpre hat

/-- the saved-key supplier at every `PlainP` head, `:` included -/
lemma content_allowed_hd {r : List Char} {col : Nat} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hdp : p.directivesPresent = false) (hland : surf i p = skipSep (surf i s))
    (hsk : skipSep (surf i s) = ⟨c :: r, col⟩) (hc : PlainP c r) : p.simpleKeyAllowed = true :=
  content_allowed_of path hf hp hC hpre hdp hland ⟨hc.1.1, hc.1.2.1⟩ fun _ => ⟨c, r, col, hsk, hc⟩

/-- `P1023R.AllowedPlain` restated: at a bare step of a scan prefix.  The steps behind a property are not covered. -/
def AllowedBare (i : String) (s s' : ScannerState) : Prop := ScanPrefix i s → Front.bare.At s → Cursor i s →
  scanNextToken s = .ok (some s') → ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → Arm.plain.At p c s' →
  p.simpleKeyAllowed = true

lemma allowedBare (i : String) (s s' : ScannerState) : AllowedBare i s s' := fun path hk hC hs p c hpre hat => by
  obtain ⟨r0, hsk, hq, hst⟩ := plain_land path hpre hat
  obtain ⟨-, -, -, -, -, -, hsc⟩ := plain_at path hk.1 hpre hat
  obtain ⟨str, htk⟩ := L4YAML.Proofs.StreamAccum.scanPlainScalar_tokens hsc
  refine content_allowed_hd path hk.1 hk.2 hC hpre (content_no_directive hs hpre ?_ fun t ht => ?_)
    (by rw [surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)) hq, hsk])
    hsk (plainP_of_start hst)
  · rintro rfl; simp only [canStartPlainScalarBool] at hst; simp at hst; exact absurd hst.1.1.1 (by decide)
  · obtain rfl : t = YamlToken.scalar str .plain := by simpa [vals, toks, htk] using ht.symm
    exact ⟨nofun, nofun⟩

/-- what this item leaves of `BareSides` beside `KeyStop` -/
def BareRest : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Front.bare.At s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → Arm.plain.At p c s' →
  Pick i s ∧ RouteA i s s' ∧ BlankDone i s'

/-- `KeyStop` at the bare plain steps: OPEN (item 1100) -/
def KeyStopBare : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Front.bare.At s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → Arm.plain.At p c s' →
  KeyStop i s s'

lemma bareSides_of (h : BareRest) (hK : KeyStopBare) : BareSides := fun i s s' p c m path hk hC hs hpre ha => by
  obtain ⟨h1, h2, h3⟩ := h i s s' p c m path hk hC hs hpre ha
  exact ⟨plainHeadAt i s p c s' path hpre ha, h1, h2, h3, hK i s s' p c m path hk hC hs hpre ha,
    keySavedE_of_possible path hs hk.1 hpre ha (allowedBare i s s' path hk hC hs) (possiblePlain s s')⟩

/-- the bare plain walk on `Pick`, `RouteA`, `BlankDone` and `KeyStop` -/
lemma walk_bare_plain_rest (h : BareRest) (hK : KeyStopBare) : WalkM .bare .plain :=
  walk_bare_plain_of (bareSides_of h hK) markerSide L4YAML.Tests.Guards.ValStartRight.valStartR

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← [``plain_land, ``plainP_of_start, ``plainHeadAt, ``structural_at_marker, ``markerFreeAt, ``kept_plain,
    ``possiblePlain, ``markerSide, ``content_allowed_of, ``content_allowed_ns, ``content_allowed_hd, ``allowedBare,
    ``bareSides_of, ``walk_bare_plain_rest].mapM fun n => do return (n, (← Lean.collectAxioms n).toList)
  Lean.logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.length, ax.filter (!std.contains ·))}"
  -- the walk inherits `walk_bare_plain_of`'s per-call-site `native_decide` axioms of the library's plain scan
  let native (a : Lean.Name) : Bool :=
    a.toString.startsWith "_private.L4YAML.Proofs." && (a.toString.splitOn "._native.native_decide.ax_").length == 2
  unless l.all (fun (n, ax) => ax.all fun a => std.contains a || (n == ``walk_bare_plain_rest && native a)) do
    throwError "item 1050: a declaration depends on an axiom outside the standard three"
  unless ((l.filter (·.1 == ``walk_bare_plain_rest)).all fun (_, ax) => (ax.filter (!std.contains ·)).length == 29) do
    throwError "item 1050: the inherited native_decide sites moved"
end L4YAML.Tests.Guards.PlainGlue
