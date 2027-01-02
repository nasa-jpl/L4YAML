module
public import L4YAML.Proofs.GrammarEquivalence.ContentComplete806

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.CloseKeyRoute
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.TraceSidesCensus
namespace L4YAML.Tests.Guards.KeyDemandFrontier

/-- The direct-content and property-lookahead origins share the same live-key
geometry. No block scalar, no line-crossing content, no implicit-value line. -/
lemma content_demand_same_line {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t) :
    c ≠ '|' ∧ c ≠ '>' ∧ p.line = t.line ∧
    p.simpleKey.pos.line = p.line ∧ p.simpleKey.possible = true ∧
    p.implicitValueLine ≠ some p.line ∧ p.markerOnLine = false := by
  have h := inherited_colon_same_line (path.step hs) h0 hd
  obtain ⟨ha, hposs, hline⟩ := h
  have hb : ¬ (c = '|' ∨ c = '>') := fun hb =>
    Bool.noConfusion ((dispatchContent_blockScalar_ska hb hc.2.2).symm.trans ha)
  have hpipe : c ≠ '|' := fun he => hb (.inl he)
  have hgt : c ≠ '>' := fun he => hb (.inr he)
  have hdispatch : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have hk : t.simpleKey.possible = p.simpleKey.possible ∧ t.simpleKey.pos = p.simpleKey.pos := by
    by_cases hAmp : c = '&'
    · subst c
      have hK := (dispatchContent_anchor_simpleKey hdispatch).1
      unfold adOf at hK
      split at hK <;> exact ⟨congrArg SimpleKeyState.possible hK,congrArg SimpleKeyState.pos hK⟩
    by_cases hBang : c = '!'
    · subst c
      have hK := (dispatchContent_tag_simpleKey hdispatch).1
      unfold adOf at hK
      split at hK <;> exact ⟨congrArg SimpleKeyState.possible hK,congrArg SimpleKeyState.pos hK⟩
    have hK := (dispatchContent_value_key_facts hdispatch hAmp hBang hpipe hgt).1
    unfold adOf at hK
    split at hK <;> exact ⟨hK.1,hK.2.2⟩
  have hpPoss : p.simpleKey.possible = true := hk.1.symm.trans hposs
  have hbnd := (L4YAML.Proofs.ColFloor.preprocess_colfloor hp (bundle_of_prefix path).cf
    (bundle_of_prefix path).base).key hpPoss
  unfold L4YAML.Proofs.ColFloor.Behind at hbnd
  obtain ⟨sp, hCorr⟩ := corr_of_prefix path
  obtain ⟨spP,hCorrP⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hCorr p c hp
  obtain ⟨spT,hCorrT⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr s sp hCorr t hs
  have hPeek := preprocess_some_peek hp
  have hOff := dispatchContent_offset_gt (adOf p) t c
    (L4YAML.Proofs.ScalarWalkColFloor.peek_some_lt (by rwa [adOf_peek]))
    (by rwa [adOf_peek])
    (by by_cases hCol : (adOf p).col = 0
        · simp [hc.2.1 hCol]
        · simp [hCol]) hdispatch
  have hOff' : p.offset ≤ t.offset := by
    unfold adOf at hOff
    split at hOff <;> exact Nat.le_of_lt hOff
  have hle := line_le_of_corr hCorrP hCorrT
    (by rw [scanNextToken_input hCorr hs,L4YAML.Proofs.TabIndentBridge.preprocess_input hp]) hOff'
  have hkeyLine : p.simpleKey.pos.line = t.line := by rw [← hk.2]; exact hline
  have hpl : p.line = t.line := by omega
  obtain ⟨hiv,hm⟩ := inherited_colon_gates (path.step hs) h0 hd
  have hv : t.implicitValueLine = p.implicitValueLine := by
    rw [dispatchContent_implicitValueLine hdispatch]; exact adOf_ivl p
  have hdoc : t.docStartLine = p.docStartLine := by
    rw [dispatchContent_docStartLine hdispatch]; unfold adOf; split <;> rfl
  refine ⟨hpipe,hgt,hpl,by omega,hpPoss,?_,?_⟩
  · rw [← hv,hpl]; exact hiv
  · unfold ScannerState.markerOnLine at hm ⊢
    rw [← hdoc,hpl]; exact hm

/-- Expels the block-scalar and crossed-body arms of the actual KeyOwed. -/
lemma key_owed_same_line {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c) :
    ((∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ KeyStayResidue s p) ∨
    ((¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ ¬ SeqTop p ∧
      (KeyResidue ⟨input.toList,0⟩ s p ∨ (p.col : Int) ≤ p.currentIndent)) ∨
    (SeqTop p ∧ KeyStayResidue s p) := by
  obtain ⟨ha,hb,hl, _⟩ := content_demand_same_line path hs hp hc h0 hd
  rcases ho with hc | hc | ⟨_, hcross | ⟨_,hrest⟩⟩
  · exact (ha hc).elim
  · exact (hb hc).elim
  · exact (hcross hl.symm).elim
  · exact hrest

/-- The opening cursor is earlier than the result of the same actual flow open. -/
lemma open_prep_line_le {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : scanNextToken s = .ok (some t))
    (h0 : s.flowLevel = 0) (h1 : 1 ≤ t.flowLevel)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) : p.line ≤ t.line := by
  obtain ⟨q,d,hq,_,hd⟩ := L4YAML.Proofs.FlowKeyRight.step_elim hs
  obtain ⟨rfl,rfl⟩ : q = p ∧ d = c := by simpa using hq.symm.trans hp
  have hfl : q.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ hp).trans h0
  rcases hd with hd | ⟨a,ha,hd⟩
  · have := dispatchStructural_preserves_flowLevel _ _ _ hd
    omega
  have haf : a.flowLevel = 0 := by rcases ha with rfl | rfl <;> exact hfl
  rcases hd with hd | hd | hd
  rotate_left
  · have := dispatchBlockIndicators_preserves_flowLevel _ _ _ hd; omega
  · have := dispatchContent_preserves_flowLevel _ _ _ hd; omega
  have hpk0 : q.peek? = some d := preprocess_some_peek hp
  have hpk : a.peek? = some d := by
    rcases ha with rfl | rfl <;> exact hpk0
  have hgt := dispatchFlowIndicators_offset_gt a t d
    (L4YAML.Proofs.ScalarWalkColFloor.peek_some_lt hpk) hd
  have hof : q.offset ≤ t.offset := by rcases ha with rfl | rfl <;> exact Nat.le_of_lt hgt
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨spP,hcorrP⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr q d hp
  obtain ⟨spT,hcorrT⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr s sp hcorr t hs
  exact line_le_of_corr hcorrP hcorrT
    (by rw [scanNextToken_input hcorr hs,L4YAML.Proofs.TabIndentBridge.preprocess_input hp]) hof

lemma step_line_le {input : String} {s t : ScannerState} (path : ScanPrefix input s)
    (hs : scanNextToken s = .ok (some t)) : s.line ≤ t.line := by
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨spT,hcorrT⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr s sp hcorr t hs
  exact line_le_of_corr hcorr hcorrT (scanNextToken_input hcorr hs)
    (Nat.le_of_lt (scanNextToken_progress s t hs))

/-- Retain the actual opening cursor, not an arbitrary earlier compatible one. -/
lemma open_path_landing {input : String} {s : ScannerState} {P : ScannerState → Prop}
    (h : KeyOpenPathOn P input s) :
    ∃ p, KeyOpenPathOn (fun q => q = p ∧ P q) input s ∧ p.line ≤ s.line := by
  induction h with
  | @opened a b p c path hs h0 h1 hp hr hP =>
    exact ⟨p,.opened path hs h0 h1 hp hr ⟨rfl,hP⟩,open_prep_line_le path hs h0 h1 hp⟩
  | @step a b h hs h1 h1' ih =>
    obtain ⟨p,hp,hline⟩ := ih
    exact ⟨p,hp.step hs h1 h1', by have := step_line_le h.base.1 hs; omega⟩


/-- The off-map residue cannot be the map-column property disjunct:
it is contradictory already in the original stated route. -/
def KeyRouteRest (sp : SurfPos) (s p : ScannerState) : Prop :=
  ((∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ KeyWhiteRun s p) ∨
  (SeqTop p ∧ KeyWhiteRun s p) ∨
  ((¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ ¬ SeqTop p ∧
    (OpenFinished sp s ∨
      (∃ sp_scan, ScannerSurfCorr s sp_scan ∧ sp_scan.col = 0 ∧ s.allowDirectives = false) ∨
      (KeyWhiteRun s p ∧ CompactGuard s p) ∨ (p.col : Int) ≤ p.currentIndent))

lemma key_owed_route_rest {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c) :
    KeyRouteRest ⟨input.toList,0⟩ s p := by
  unfold KeyRouteRest
  rcases key_owed_same_line path hs hp hc h0 hd ho with hmap | ⟨hn,hs',hr | hle⟩ | hseq
  · exact .inl hmap
  · right; right; refine ⟨hn,hs',?_⟩
    rcases hr with h | h | h | ⟨_,_,hmap⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact (hn hmap).elim
  · exact .inr (.inr ⟨hn,hs',.inr (.inr (.inr hle))⟩)
  · exact .inr (.inl hseq)

lemma open_route_rest {sp : SurfPos} {s p : ScannerState}
    (ho : KeyOpenResidue sp s p) : KeyRouteRest sp s p := by
  unfold KeyRouteRest
  rcases ho with ⟨hmap | hseq,hw⟩ | ⟨hn,hs',hr | hle⟩
  · exact .inl ⟨hmap,hw⟩
  · exact .inr (.inl ⟨hseq,hw⟩)
  · right; right; refine ⟨hn,hs',?_⟩
    rcases hr with h | h | h | ⟨_,_,hmap⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact (hn hmap).elim
  · exact .inr (.inr ⟨hn,hs',.inr (.inr (.inr hle))⟩)

/-- A key demand from any of the three original origins consists of the exact
original origin plus one shared scanner-local geometry. No key-carrier witness
or parse-acceptance oracle occurs in this projection. -/
inductive KeyRouteDemand (input : String) : ScannerState → Prop where
  | key {s p t c} :
      BaseStep input s t → t.flowLevel = 0 →
      scanNextToken_preprocess s = .ok (some (p,c)) → ContentStep p t c →
      t.simpleKeyAllowed = false → KeyOwed ⟨input.toList,0⟩ s p t c →
      (PropLast s → PropOwed s p t c) →
      (c = '&' ∨ c = '!' → PropStepClear input s → PropRunOwed s p c) →
      KeyRouteRest ⟨input.toList,0⟩ s p →
      p.line = t.line → p.simpleKey.pos.line = p.line →
      p.simpleKey.possible = true → p.implicitValueLine ≠ some p.line →
      p.markerOnLine = false → KeyRouteDemand input t
  | ahead {s u p c t} :
      BaseStep input s u → u.flowLevel = 0 → ¬ PropValueStep s u → ¬ PropSeqStep s u →
      (∀ q d, scanNextToken_preprocess s = .ok (some (q,d)) → ContentStep q u d →
        d = '&' ∨ d = '!' → KeyOwed ⟨input.toList,0⟩ s q u d ∧
        (PropStepClear input s → PropRunOwed s q d)) →
      scanNextToken_preprocess u = .ok (some (p,c)) → ContentStep p t c →
      scanNextToken u = .ok (some t) → t.simpleKeyAllowed = false → PropLast u →
      ¬ PropOwed u p t c →
      p.line = t.line → p.simpleKey.pos.line = p.line →
      p.simpleKey.possible = true → p.implicitValueLine ≠ some p.line →
      p.markerOnLine = false → KeyRouteDemand input t
  | close {s t p} :
      CloseStep input s t →
      KeyOpenPathOn (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input s →
      OpenProducer input (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) p →
      t.simpleKey = p.simpleKey → t.implicitValueLine = p.implicitValueLine →
      t.indents = p.indents → p.line = s.line → p.line = t.line →
      p.simpleKey.possible = true → p.simpleKey.pos.line = p.line →
      p.implicitValueLine ≠ some p.line → KeyRouteDemand input t

lemma KeyRouteDemand.origin {input : String} {t : ScannerState} (h : KeyRouteDemand input t) :
    KeyDemandOrigin input t := by
  cases h with
  | key B hz hp hc ha ho hpo hr => exact .key B hz hp hc ha ho hpo hr
  | ahead B hz hv hs hr hp hc ht ha hl ho => exact .ahead B hz hv hs hr hp hc ht ha hl ho
  | close C path => exact .close C path





end L4YAML.Tests.Guards.KeyDemandFrontier
