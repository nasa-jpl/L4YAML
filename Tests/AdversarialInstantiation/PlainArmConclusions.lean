import Tests.AdversarialInstantiation.PlainPieceTie
/-! Item 1029: `P1023H.PlainHeadAt` and `P1023H.MarkerFreeAt`, proved as conclusions of `Arm.plain.At` at every state
of a scan prefix.  The head is `canStartPlainScalarBool`'s (the content dispatcher); no marker is the structural
conjunct's.  Neither reads the flow level. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf corr_of_prefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.PlainKeyShared L4YAML.Tests.Guards.PlainLoopFacts
open Tests.AdversarialInstantiation.P1023H
namespace Tests.AdversarialInstantiation.P1029P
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

/-- **`PlainHeadAt` outside flow** (the ruled scope): the flow level is the state's in front of the preprocess -/
lemma plainHeadAt_outside_flow (path : ScanPrefix i s) (_ : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s') : PlainHead i s :=
  plainHeadAt i s p c s' path hpre hat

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

/-- both, used at the plain arm of `step_arm`'s output -/
example (path : ScanPrefix i s) (h : scanNextToken s = .ok (some s')) :
    ∃ p c a, scanNextToken_preprocess s = .ok (some (p, c)) ∧ Arm.At a p c s' ∧
      (a = .plain → PlainHead i s ∧ MarkerFree i s) := by
  obtain ⟨p, c, a, hp, ha⟩ := step_arm h
  exact ⟨p, c, a, hp, ha, fun e => by
    subst e; exact ⟨plainHeadAt i s p c s' path hp ha, markerFreeAt i s p c s' path hp ha⟩⟩
/-- the ruled scope, at the same place -/
example (path : ScanPrefix i s) (hf : s.flowLevel = 0) (h : scanNextToken s = .ok (some s')) :
    ∃ p c a, scanNextToken_preprocess s = .ok (some (p, c)) ∧ Arm.At a p c s' ∧ (a = .plain → PlainHead i s) := by
  obtain ⟨p, c, a, hp, ha⟩ := step_arm h
  exact ⟨p, c, a, hp, ha, fun e => by subst e; exact plainHeadAt_outside_flow path hf hp ha⟩

/-- the axioms of every lemma of this file: the standard three, no `native_decide` site inherited -/
def lemmas : List Lean.Name := [``plain_land, ``plainP_of_start, ``plainHeadAt, ``plainHeadAt_outside_flow,
  ``structural_at_marker, ``markerFreeAt]
run_cmd Lean.Elab.Command.liftCoreM do
  for n in lemmas do
    let ax ← Lean.collectAxioms n
    unless ax.all [``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "{n} depends on {ax}"
end Tests.AdversarialInstantiation.P1029P
