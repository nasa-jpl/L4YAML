import Tests.Guards.Proofs.TracePropertyFrames

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.CloseKeyRoute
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

/-- Every close making a genuine inherited-key demand restores a live
same-line key from an opening cursor on that very line, for arbitrary nesting. -/
lemma close_demand_landing {input : String} {s t : ScannerState} {P : ScannerState → Prop}
    (C : CloseStep input s t) (path : KeyOpenPathOn P input s) (hd : InheritedColon t) :
    ∃ p, OpenProducer input P p ∧ t.simpleKey = p.simpleKey ∧
      t.implicitValueLine = p.implicitValueLine ∧ t.indents = p.indents ∧
      p.line = s.line ∧ p.line = t.line ∧
      p.simpleKey.possible = true ∧ p.simpleKey.pos.line = p.line ∧
      p.implicitValueLine ≠ some p.line := by
  obtain ⟨p,hp,hline⟩ := open_path_landing (retain_open_producer path)
  obtain ⟨a,q,c,h0,hpre,⟨rfl,hP⟩,hk,hiv,hi⟩ := hp.close C.1 C.2.2.1
  obtain ⟨_,hposs,hkline⟩ := inherited_colon_same_line (C.2.2.2.1.step C.1) C.2.2.1 hd
  have hpossP : q.simpleKey.possible = true := by rw [← hk]; exact hposs
  have hCopy := hP
  obtain ⟨_,x,y,k,hreach,_,_,_,hpre',_,_⟩ := hP
  have hfloor := (L4YAML.Proofs.ColFloor.preprocess_colfloor hpre'
    (bundle_of_prefix hreach).cf (bundle_of_prefix hreach).base).key hpossP
  unfold L4YAML.Proofs.ColFloor.Behind at hfloor
  have hlineP : q.simpleKey.pos.line = t.line := by rw [← hk]; exact hkline
  have hle := step_line_le C.2.2.2.1 C.1
  have hpT : q.line = t.line := by omega
  have hps : q.line = s.line := by omega
  have ⟨hgv,_⟩ := inherited_colon_gates (C.2.2.2.1.step C.1) C.2.2.1 hd
  exact ⟨q,hCopy,hk,hiv,hi,hps,hpT,hpossP,by omega,by rw [← hiv,hpT]; exact hgv⟩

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

lemma route_demand_of_key_demand {input : String} {t : ScannerState}
    (ho : KeyDemandOrigin input t) (hd : InheritedColon t) : KeyRouteDemand input t := by
  have hz := ho.reached.2
  cases ho with
  | key B h0 hp hc ha hko hpo hr =>
    rcases content_demand_same_line B.2.2.1 B.1 hp hc h0 hd with ⟨_,_,hl,hkl,hposs,hiv,hm⟩
    exact .key B h0 hp hc ha hko hpo hr (key_owed_route_rest B.2.2.1 B.1 hp hc h0 hd hko) hl hkl hposs hiv hm
  | ahead B h0 hv hs hr hp hc ht ha hl ho =>
    rcases content_demand_same_line (B.2.2.1.step B.1) ht hp hc hz hd with ⟨_,_,he,hkl,hposs,hiv,hm⟩
    exact .ahead B h0 hv hs hr hp hc ht ha hl ho he hkl hposs hiv hm
  | close C path =>
    obtain ⟨p,hP,hk,hiv,hi,hps,hpt,hposs,hline,hgv⟩ := close_demand_landing C path hd
    exact .close C path hP hk hiv hi hps hpt hposs hline hgv

lemma remaining_key_demand_iff_route (input : String) :
    RemainingKeyDemand input ↔
      (∀ t, KeyRouteDemand input t → InheritedColon t → KeyCarrier ⟨input.toList,0⟩ t) := by
  constructor
  · intro h t hr hd; exact h t hr.origin hd
  · intro h t ho hd; exact h t (route_demand_of_key_demand ho hd) hd

end L4YAML.Tests.Guards.KeyDemandFrontier
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.KeyDemandFrontier
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
namespace L4YAML.Tests.Guards.KeySeqGate

/-- A key kept at the top sequence's column cannot be completed by a block
colon, independent of the original producer, including arbitrary flow closes. -/
lemma inherited_colon_no_seq_column {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s)
    {top : IndentEntry} (hb : s.indents.back? = some top) (hs : top.isSequence = true)
    (hcol : top.column = (s.simpleKey.pos.col : Int)) : False := by
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hr := inherited_colon_right path h0 hp hi hpos
  have hkeep := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 (hi.not_boundary hp)) hp).resolve_right (by omega)
  have hNf : p.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have hKey : p.simpleKey = s.simpleKey := by
    rcases preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have hKept : KeyKept p := by
    intro l hl
    by_cases h : l = p.line
    · exact .inl h
    · exact .inr ⟨hpos,fun hk => hex ⟨l,hl,h,hk⟩⟩
  have hPoss : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hNf hPoss hKept
  have hBack : p.indents.back? = some top := by rw [hkeep]; exact hb
  have hcolP : top.column = (p.simpleKey.pos.col : Int) := by rwa [hKey]
  have hmain : ∀ q : ScannerState, q.simpleKey = p.simpleKey → q.line = p.line →
      q.explicitKeyLine = p.explicitKeyLine → q.inFlow = false → q.offset = p.offset →
      q.indents = p.indents → scanNextToken_dispatchBlockIndicators q ':' = .ok (some t) → False := by
    intro q hk hl he hf ho hind hdisp
    have h := dispatchBlock_colon_scanValue hdisp
    have hid : scanValueClearKey q = q :=
      KeyKept.clearKey (fun l h => by rw [hk,hl,ho]; exact hKept l (by rwa [← he]))
    unfold scanValue at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i u hval
      rw [hid] at hval
      exact scanValueValidate_not_ok_of_seqCol hf (by rwa [hk]) (by rwa [hk,hl])
        (by rwa [hind]) hs (by rwa [hk]) u hval
  exact hmain _ (by split <;> rfl) (by split <;> rfl) (by split <;> rfl)
    (by unfold ScannerState.inFlow at hNf ⊢; split <;> exact hNf) (by split <;> rfl)
    (by split <;> rfl) hi.2


open L4YAML.Proofs.IndentStackCover (FrameLevel) in
/-- At or to the left of the current level, a demanded key must stand at
a mapping column (possibly with its sequence overlay). This eliminates the
shared off-map/off-sequence at-or-left residual for content and flow opens. -/
lemma demanded_landing_map_or_seq {input : String} {p t : ScannerState}
    (path : ScanPrefix input t) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hi : t.indents = p.indents) (hk : t.simpleKey.pos = p.simpleKey.pos)
    (hPoss : p.simpleKey.possible = true) (hpLine : p.simpleKey.pos.line = p.line)
    (hcf : L4YAML.Proofs.ColFloor.ColFloor p)
    (hleft : (p.col : Int) ≤ p.currentIndent) :
    (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p := by
  obtain ⟨_,hp,hl⟩ := inherited_colon_same_line path h0 hd
  have hbehind := hcf.key hPoss
  unfold L4YAML.Proofs.ColFloor.Behind at hbehind
  have hc := ((bundle_of_prefix path).lkt.1 hp hl).1
  change (match t.indents.back? with | some e => e.column | none => -1) ≤ _ at hc
  rw [hi,hk] at hc
  change p.currentIndent ≤ _ at hc
  have hcol : p.simpleKey.pos.col = p.col := by omega
  have hci : p.currentIndent = (p.col : Int) := by omega
  have hbase := (bundle_of_prefix path).base.of_indents_eq hi.symm
  have hsz : 1 < p.indents.size := by
    apply Classical.byContradiction
    intro hn
    have h := hbase.currentIndent_of_size_le_one (by omega)
    omega
  cases hb : p.indents.back? with
  | none =>
    unfold ScannerState.currentIndent at hci
    rw [hb] at hci
    simp at hci
  | some top =>
    have hctop : top.column = (p.col : Int) := by
      unfold ScannerState.currentIndent at hci
      rwa [hb] at hci
    have hnt : top.isSequence = false := by
      cases h : top.isSequence with
      | false => rfl
      | true =>
        exfalso
        apply inherited_colon_no_seq_column path h0 hd (by rw [hi]; exact hb) h
        rw [hk,hcol]; exact hctop
    obtain ⟨ks,hks⟩ := levelsOf_top hsz hb
    unfold frameOf at hks
    have he : FrameLevel.ofEntry top = FrameLevel.map p.col := by
      unfold FrameLevel.ofEntry
      simp [hnt,hctop]
    rw [he,hnt,hctop] at hks
    simp at hks
    split at hks
    · exact .inr ⟨ks,by simpa using hks⟩
    · exact .inl ⟨ks,by simpa using hks⟩


/-- The original content producer's stack and saved position are conserved,
also for a property or an alias. -/
lemma content_demand_left_map_or_seq {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (ht : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hle : (p.col : Int) ≤ p.currentIndent) :
    (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p := by
  obtain ⟨hpipe,hgt,_,hl,hPoss,_,_⟩ := content_demand_same_line path ht hp hc h0 hd
  have hi : t.indents = p.indents := by
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hc.2.2]
    split <;> rfl
  have hdisp : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have hk : t.simpleKey.pos = p.simpleKey.pos := by
    by_cases hAmp : c = '&'
    · subst c
      have hK := (dispatchContent_anchor_simpleKey hdisp).1
      unfold adOf at hK
      split at hK <;> exact congrArg SimpleKeyState.pos hK
    by_cases hBang : c = '!'
    · subst c
      have hK := (dispatchContent_tag_simpleKey hdisp).1
      unfold adOf at hK
      split at hK <;> exact congrArg SimpleKeyState.pos hK
    have hK := (dispatchContent_value_key_facts hdisp hAmp hBang hpipe hgt).1
    unfold adOf at hK
    split at hK <;> exact hK.2.2
  exact demanded_landing_map_or_seq (path.step ht) h0 hd hi hk hPoss hl
    (L4YAML.Proofs.ColFloor.preprocess_colfloor hp (bundle_of_prefix path).cf (bundle_of_prefix path).base) hle

/-- The same at-or-left exclusion applies to the actual opening of a demanded
flow key, no matter how many nested flow steps occurred before its close. -/
lemma close_demand_left_map_or_seq {input : String} {s t p : ScannerState} {P : ScannerState → Prop}
    (C : CloseStep input s t) (ho : OpenProducer input P p)
    (hk : t.simpleKey = p.simpleKey) (hi : t.indents = p.indents)
    (hpPoss : p.simpleKey.possible = true) (hpLine : p.simpleKey.pos.line = p.line)
    (hd : InheritedColon t) (hle : (p.col : Int) ≤ p.currentIndent) :
    (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p := by
  obtain ⟨_,a,b,c,path,_,_,_,hpre,_,_⟩ := ho
  exact demanded_landing_map_or_seq (C.2.2.2.1.step C.1) C.2.2.1 hd hi
    (congrArg SimpleKeyState.pos hk) hpPoss hpLine
    (L4YAML.Proofs.ColFloor.preprocess_colfloor hpre (bundle_of_prefix path).cf (bundle_of_prefix path).base) hle

/-- Both actual residual variants reduce to these three alternatives.
The at-or-left off-map/off-sequence class is impossible. -/
def KeyRouteReduced (sp : SurfPos) (s p : ScannerState) : Prop :=
  ((∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ KeyWhiteRun s p) ∨
  (SeqTop p ∧ KeyWhiteRun s p) ∨
  ((¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∧ ¬ SeqTop p ∧
    (OpenFinished sp s ∨
      (∃ sp_scan, ScannerSurfCorr s sp_scan ∧ sp_scan.col = 0 ∧ s.allowDirectives = false) ∨
      (KeyWhiteRun s p ∧ CompactGuard s p)))

lemma route_reduced {sp : SurfPos} {s p : ScannerState} (h : KeyRouteRest sp s p)
    (hm : (p.col : Int) ≤ p.currentIndent →
      (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p) : KeyRouteReduced sp s p := by
  unfold KeyRouteRest at h
  unfold KeyRouteReduced
  rcases h with h | h | ⟨hn,hs,hfin | hline | hw | hle⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨hn,hs,.inl hfin⟩)
  · exact .inr (.inr ⟨hn,hs,.inr (.inl hline)⟩)
  · exact .inr (.inr ⟨hn,hs,.inr (.inr hw)⟩)
  · exact ((hm hle).elim hn hs).elim

lemma content_demand_route_reduced {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (ht : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c) :
    KeyRouteReduced ⟨input.toList,0⟩ s p :=
  route_reduced (key_owed_route_rest path ht hp hc h0 hd ho)
    (content_demand_left_map_or_seq path ht hp hc h0 hd)

lemma close_demand_route_reduced {input : String} {s t : ScannerState} {P : ScannerState → Prop}
    (C : CloseStep input s t) (path : KeyOpenPathOn P input s) (hd : InheritedColon t) :
    ∃ a p b c, ScanPrefix input a ∧ scanNextToken a = .ok (some b) ∧
      scanNextToken_preprocess a = .ok (some (p,c)) ∧
      KeyRouteReduced ⟨input.toList,0⟩ a p ∧ t.simpleKey = p.simpleKey ∧ p.line = t.line := by
  obtain ⟨p,ho,hk,hiv,hi,_,hl,hposs,hline,_⟩ := close_demand_landing C path hd
  have hleft := close_demand_left_map_or_seq C ho hk hi hposs hline hd
  obtain ⟨_,a,b,c,ha,hb,_,_,hpre,hr,_⟩ := ho
  exact ⟨a,p,b,c,ha,hb,hpre,route_reduced (open_route_rest hr) hleft,hk,hl⟩

end L4YAML.Tests.Guards.KeySeqGate
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
namespace L4YAML.Tests.Guards.KeyWhiteGate

private lemma whites_chars {a b : SurfPos} (h : GStar SSWhite a b) :
    ∃ ws : List Char, a.chars = ws ++ b.chars ∧ ∀ x ∈ ws, x = ' ' ∨ x = '\t' := by
  induction h with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a b z hw _ ih =>
    obtain ⟨ws,hws,hwc⟩ := ih
    cases hw with
    | space cs k =>
      refine ⟨' ' :: ws,by simp at hws; simp [hws],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inl rfl
      · exact hwc x hm
    | tab cs k =>
      refine ⟨'\t' :: ws,by simp at hws; simp [hws],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inr rfl
      · exact hwc x hm

/-- The second white-run arm really reports a tab to the scanner's backward
whitespace walk. Not merely a tab somewhere in the column. -/
lemma key_white_run_geometry_or_tab {s p : ScannerState}
    (h : KeyWhiteRun s p) (hin : p.input = s.input) :
    (s.col ≠ 0 ∧ p.col + s.offset = s.col + p.offset) ∨ p.hasTabInPrecedingWhitespace = true := by
  obtain ⟨spS,spP,spL,hS,hP,hw,⟨rfl,hc⟩ | ⟨h0,⟨t,ht⟩,sa,sb,hw1,hs,hh,hw2⟩⟩ := h
  · exact .inl (stayRun_offsets ⟨_,_,hS,hP,hw,hc⟩ hin)
  · obtain ⟨w1,hw1c,hw1all⟩ := whites_chars hw1
    obtain ⟨w2,hw2c,hw2all⟩ := whites_chars hw2
    obtain ⟨pre,hpre,_⟩ := hS.input_prefix
    obtain ⟨pre',hpre',hb'⟩ := hP.input_prefix
    have hsa : sa.chars = '\t' :: sb.chars := by
      cases hs with
      | space rest col => simp at hh
      | tab rest col => rfl
    have hp : pre' = (pre ++ t) ++ (w1 ++ '\t' :: w2) := by
      apply List.append_cancel_right (bs := spP.chars)
      rw [← hpre',hin,hpre,← ht,hw1c,hsa,hw2c]; simp
    have hsplit : p.input.toList = (pre ++ t) ++ (w1 ++ '\t' :: w2) ++ spP.chars := by
      rw [← hp]; exact hpre'
    have hall : ∀ x ∈ w1 ++ '\t' :: w2, x = ' ' ∨ x = '\t' := by
      intro x hx
      rcases List.mem_append.mp hx with hm | hm
      · exact hw1all x hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact .inr rfl
        · exact hw2all x hm
    have hlen := L4YAML.Proofs.TabIndentBridge.listByteSize_length_le (w1 ++ '\t' :: w2)
    have hbytes : listByteSize ((pre ++ t) ++ (w1 ++ '\t' :: w2)) = p.offset := by rw [← hp]; exact hb'
    have hsize : (w1 ++ '\t' :: w2).length ≤ p.offset := by
      rw [← hbytes,listByteSize_append]; omega
    right
    unfold ScannerState.hasTabInPrecedingWhitespace
    rw [← hbytes]
    exact L4YAML.Proofs.TabIndentBridge.hasTabLoop_of_run p.input _ _ _ _ hsplit hall (by simp) (by rw [hbytes]; exact hsize)

/-- At a fresh key the tab branch is impossible for every inherited-colon
demand, including a flow close, because the colon checks the saved offset. -/
lemma demanded_white_run_fresh {input : String} {s p t : ScannerState}
    (path : ScanPrefix input t) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hw : KeyWhiteRun s p) (hin : p.input = s.input) (htin : t.input = p.input)
    (hoff : t.simpleKey.pos.offset = p.offset) :
    s.col ≠ 0 ∧ p.col + s.offset = s.col + p.offset := by
  rcases key_white_run_geometry_or_tab hw hin with h | h
  · exact h
  · have hno := inherited_colon_no_key_tab path h0 hd
    rw [htin,hoff] at hno
    unfold ScannerState.hasTabInPrecedingWhitespace at h
    rw [h] at hno
    cases hno

end L4YAML.Tests.Guards.KeyWhiteGate
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.KeySlot L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.KeyDemandFrontier L4YAML.Tests.Guards.KeySeqGate
open L4YAML.Tests.Guards.KeyWhiteGate
namespace L4YAML.Tests.Guards.FreshWhiteComplete
private lemma fresh_of_possible_offset {sc p : ScannerState} {c : Char}
    (B : KeysBehindCursor sc)
    (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hposs : p.simpleKey.possible = true)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    p.simpleKeyAllowed = true := by
  cases hfalse : p.simpleKeyAllowed with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
    have ha : u.simpleKeyAllowed = false := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        saveSimpleKey_allowed] at hfalse
      exact hfalse
    have hkey : p.simpleKey = sc.simpleKey := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
        (saveSimpleKey_stale ha).1]
      rcases hu with rfl | rfl
      · exact skipToContent_preserves_simpleKey _ _ hw
      · show (unwindIndents w w.col).simpleKey = sc.simpleKey
        rw [unwindIndents_preserves_simpleKey]
        exact skipToContent_preserves_simpleKey _ _ hw
    have hlt := B.1 (by rwa [← hkey] : sc.simpleKey.possible = true)
    have hle := preprocess_offset_ge sc p c hp
    rw [← hkey] at hlt
    omega


private lemma whites_preserve_lineBreaks {a z : SurfPos} (h : GStar SSWhite a z) :
    ∀ pre : List Char, ∃ w, a.chars = w ++ z.chars ∧ lineBreaks (pre ++ w) = lineBreaks pre := by
  induction h with
  | nil a => intro pre; exact ⟨[], rfl, by simp⟩
  | cons a b z hw hs ih =>
    cases hw with
    | space rest col =>
      intro pre
      obtain ⟨w, he, hl⟩ := ih (pre ++ [' '])
      refine ⟨' ' :: w, by simpa using he, ?_⟩
      have h := lineBreaks_snoc pre ' '
      rw [show pre ++ ' ' :: w = (pre ++ [' ']) ++ w by simp, hl, h]
      simp
    | tab rest col =>
      intro pre
      obtain ⟨w, he, hl⟩ := ih (pre ++ ['\t'])
      refine ⟨'\t' :: w, by simpa using he, ?_⟩
      have h := lineBreaks_snoc pre '\t'
      rw [show pre ++ '\t' :: w = (pre ++ ['\t']) ++ w by simp, hl, h]
      simp


private lemma white_line_eq {sc p : ScannerState} {a z : SurfPos}
    (ha : ScannerSurfCorr sc a) (hz : ScannerSurfCorr p z)
    (hi : p.input = sc.input) (hw : GStar SSWhite a z) : p.line = sc.line := by
  obtain ⟨pre, hp, -⟩ := ha.input_prefix
  obtain ⟨w, he, hl⟩ := whites_preserve_lineBreaks hw pre
  have h1 := (ha.line_col pre hp).2.2.2.1
  have hp' : p.input.toList = (pre ++ w) ++ z.chars := by rw [hi, hp, he, List.append_assoc]
  have h2 := (hz.line_col (pre ++ w) hp').2.2.2.1
  omega


private lemma preprocess_allowed_of_line_eq {sc p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hl : p.line = sc.line) :
    p.simpleKeyAllowed = sc.simpleKeyAllowed := by
  obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hlu : u.line = w.line := by
    rcases hu with rfl | rfl
    · rfl
    · exact unwindIndents_preserves_line _ _
  have hlw : w.line = sc.line := by
    rw [← hlu, ← hl, hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have haw : w.simpleKeyAllowed = sc.simpleKeyAllowed := by
    unfold skipToContent at hw
    exact skipToContentLoop_allowed_of_line_eq _ hw hlw
  rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_allowed]
  rcases hu with rfl | rfl
  · exact haw
  · show (unwindIndents w w.col).simpleKeyAllowed = sc.simpleKeyAllowed
    rw [L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed, haw]


private lemma content_flag_implies_blockScalar {sc s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent sc c = .ok s') (ha : s'.simpleKeyAllowed = true) :
    c = '|' ∨ c = '>' := by
  by_cases hbs : c = '|' ∨ c = '>'
  · exact hbs
  exfalso
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i t ht
        have he := Except.ok.inj h
        subst s'
        exact Bool.noConfusion ((L4YAML.Proofs.EntryBoundaryLayout.scanAnchorOrAlias_simpleKeyAllowed_false ht).symm.trans ha)
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i t ht
            split at h
            · cases h
            · have he := Except.ok.inj h
              subst s'
              exact Bool.noConfusion ((L4YAML.Proofs.EntryBoundaryLayout.scanAnchorOrAlias_simpleKeyAllowed_false ht).symm.trans ha)
    · split at h
      · split at h
        · cases h
        · exact Bool.noConfusion ((L4YAML.Proofs.EntryBoundaryLayout.scanTag_simpleKeyAllowed_false h).symm.trans ha)
      · split at h
        · rename_i hc
          exact hbs (by simpa using hc)
        · split at h
          · split at h
            · cases h
            · rename_i t ht
              split at h <;> (have he := Except.ok.inj h; subst s')
              all_goals exact Bool.noConfusion ((scanDoubleQuoted_simpleKeyAllowed_false ht).symm.trans ha)
          · split at h
            · split at h
              · cases h
              · rename_i t ht
                split at h <;> (have he := Except.ok.inj h; subst s')
                all_goals exact Bool.noConfusion ((scanSingleQuoted_simpleKeyAllowed_false ht).symm.trans ha)
            · split at h
              · exact Bool.noConfusion ((scanPlainScalar_simpleKeyAllowed_false h).symm.trans ha)
              · cases h


private lemma fresh_white_predecessor {input : String} {sc p : ScannerState} {ch : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ch)))
    (hflag : p.simpleKeyAllowed = true)
    (hndsl : sc.docStartLine ≠ some sc.line) (hdp : sc.directivesPresent = false)
    (hnw : ¬ (ch = ' ' ∨ ch = '\t')) (hnb : isLineBreakBool ch = false)
    (hnhash : ch ≠ '#') (hoff : ¬ L4YAML.Proofs.LineOpenGuard.OffLine ch)
    {a z : SurfPos} (ha : ScannerSurfCorr sc a) (hz : ScannerSurfCorr p z)
    (hw : GStar SSWhite a z) (hnz : a.col ≠ 0) :
    ∃ t, sc.tokens.back? = some t ∧ L4YAML.Proofs.StepFacts.blockInd t.val = true ∧
      L4YAML.Proofs.StepFacts.indicator t.val = some 1 ∧ sc.allowDirectives = false := by
  have hl := white_line_eq ha hz (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hw
  have hflagSc := (preprocess_allowed_of_line_eq hp hl).symm.trans hflag
  have hscnz : sc.col ≠ 0 := by rw [← ha.col_eq]; exact hnz
  cases path with
  | seed =>
    unfold scanSeed at hscnz
    split at hscnz
    · simp only [ScannerState.consumeBOM, ScannerState.advance] at hscnz
      repeat' split at hscnz
      all_goals simp at hscnz
    · simp [ScannerState.emit, ScannerState.mk'] at hscnz
  | step path hstep =>
    obtain ⟨q, c, hq, hk⟩ := step_kind hstep
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi0⟩ | ⟨-, -, hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
      cases hdp
    · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
      · exact (hndsl (scanDocumentStart_docStartLine _)).elim
      · exact (L4YAML.Proofs.LineOpenGuard.LineTailSuffix.no_content_across_whites
          ((L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_restTailSuffix ha.end_eq hm).to_surface ha)
          hw (L4YAML.Proofs.LineOpenGuard.head_of_peek hz (preprocess_some_peek hp))
          hnw hnb hnhash).elim
    · rcases L4YAML.Proofs.StepFacts.flow_elim hf with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, he⟩
      · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel (adOf q); omega
      · cases hflagSc
      · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel (adOf q); omega
      · cases hflagSc
      · have hfl := scanFlowEntry_preserves_flowLevel _ _ he
        have hfa := flow_dispatch_open hf (by omega : (adOf q).flowLevel = 0)
        omega
    · have hAd := (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives hi0.2).trans
        (allowDirectives_update_false q)
      rcases dispatchBlockIndicators_indicator_of_some hi0.2 with rfl | rfl | rfl
      · have ht := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ (dispatchBlock_dash_scanBlockEntry hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .blockEntry := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl,hAd⟩
      · have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ (dispatchBlock_question_scanKey hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .key := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl,hAd⟩
      · have ht := TPendingNode.scanValue_tokens _ _ (dispatchBlock_colon_scanValue hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .value := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl,hAd⟩
    · have hbs := content_flag_implies_blockScalar hc.2.2 hflagSc
      rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_blockScalar_restOffLine hbs ha.end_eq hc.2.2 with h | h
      · exact (hscnz h).elim
      · have hx := (h.to_surface ha).across_whites hw
          (L4YAML.Proofs.LineOpenGuard.head_of_peek hz (preprocess_some_peek hp)) hnw
        exact (hoff hx).elim



/-- At a fresh demanded key, a white-run residue must be the actual
same-line white span off column zero. The second branch is excluded by
the native saved-key tab check, not an assumption about whitespace. -/
lemma fresh_white_span {input : String} {s p t : ScannerState}
    (path : ScanPrefix input t) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hw : KeyWhiteRun s p) (hin : p.input = s.input) (htin : t.input = p.input)
    (hoff : t.simpleKey.pos.offset = p.offset) :
    ∃ a z, ScannerSurfCorr s a ∧ ScannerSurfCorr p z ∧ GStar SSWhite a z ∧ a.col ≠ 0 := by
  have hgeo := demanded_white_run_fresh path h0 hd hw hin htin hoff
  obtain ⟨a,z,l,ha,hz,hwhite,⟨rfl,hc⟩ | ⟨h0,⟨v,hv⟩,_⟩⟩ := hw
  · exact ⟨_,_,ha,hz,hwhite,hc⟩
  · have hle := LineStartLanding.offset_le ⟨a,z,l,ha,hz,h0,⟨v,hv⟩,hwhite⟩ hin
    omega

/-- A generic scanner gate, shared by both kinds of fresh key producer, for
a white-run landing at an existing mapping/sequence column. -/
lemma fresh_white_at_column_refuted {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (pathT : ScanPrefix input t) (ht : t.flowLevel = 0) (hd : InheritedColon t)
    (hoff : t.simpleKey.pos.offset = p.offset) (htin : t.input = p.input)
    (hPoss : p.simpleKey.possible = true) (hpFresh : p.simpleKey.pos.offset = p.offset)
    (hmarker : p.markerOnLine = false) (hdp : p.directivesPresent = false)
    (hnw : ¬ (c = ' ' ∨ c = '\t')) (hnb : isLineBreakBool c = false)
    (hnhash : c ≠ '#') (hoffline : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c)
    (hle : (p.col : Int) ≤ p.currentIndent) : ¬ KeyWhiteRun s p := by
  intro hw
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  obtain ⟨a,z,ha,hz,hws,hnz⟩ := fresh_white_span pathT ht hd hw hin htin hoff
  have b := bundle_of_prefix path
  have hpFlag := fresh_of_possible_offset b.kbc hp hPoss hpFresh
  have hl := white_line_eq ha hz hin hws
  have hdpS : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hdp
  have hdoc : s.docStartLine ≠ some s.line := by
    unfold ScannerState.markerOnLine at hmarker
    rw [preprocess_preserves_docStartLine _ _ _ hp,hl] at hmarker
    simpa using hmarker
  obtain ⟨tok,htok,hbi,hwd,_⟩ :=
    fresh_white_predecessor path hs hp hpFlag hdoc hdpS hnw hnb hnhash hoffline ha hz hws hnz
  have h1 := L4YAML.Proofs.StepFacts.atIndent_of_prefix path hs tok (by rw [htok]; simp) hbi
  have h2 := (L4YAML.Proofs.StepFacts.behind_of_prefix path).1 tok (by rw [htok]; simp) 1 (by rw [hwd]; simp)
  have hcol : s.col ≤ p.col := by rw [← ha.col_eq, ← hz.col_eq]; exact gstar_white_col_le hws
  have hind := preprocess_currentIndent_le hp b.mono b.base
  omega


/-- The actual key position survives all non-block-scalar content arms,
including tag, anchor and alias. -/
lemma content_demand_saved_pos {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (ht : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t) :
    t.simpleKey.pos = p.simpleKey.pos := by
  obtain ⟨hpipe,hgt,_,_,_,_,_⟩ := content_demand_same_line path ht hp hc h0 hd
  have hdisp : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  by_cases hAmp : c = '&'
  · subst c
    have hK := (dispatchContent_anchor_simpleKey hdisp).1
    unfold adOf at hK
    split at hK <;> exact congrArg SimpleKeyState.pos hK
  by_cases hBang : c = '!'
  · subst c
    have hK := (dispatchContent_tag_simpleKey hdisp).1
    unfold adOf at hK
    split at hK <;> exact congrArg SimpleKeyState.pos hK
  have hK := (dispatchContent_value_key_facts hdisp hAmp hBang hpipe hgt).1
  unfold adOf at hK
  split at hK <;> exact hK.2.2

/-- All content key demands at an existing indentation column have no
white-run residue; the original map or sequence overlay side is refuted. -/
lemma content_key_at_column_no_white {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hle : (p.col : Int) ≤ p.currentIndent) : ¬ KeyWhiteRun s p := by
  obtain ⟨_,_,_,_,hPoss,_,hmarker⟩ := content_demand_same_line B.2.2.1 B.1 hp hc h0 hd
  have hfresh := left_preprocess_fresh B.2.2.1 B.2.1 hp hle
  have hk := content_demand_saved_pos B.2.2.1 B.1 hp hc h0 hd
  have hoff : t.simpleKey.pos.offset = p.offset := by rw [hk,hfresh]; rfl
  have hOffP : p.simpleKey.pos.offset = p.offset := by rw [hfresh]; rfl
  obtain ⟨sp,hcS⟩ := corr_of_prefix B.2.2.1
  have htin : t.input = p.input := by rw [scanNextToken_input hcS B.1,L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
  have ⟨hnw,hstop⟩ := L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
  have hnb : isLineBreakBool c = false := by
    cases hb : isLineBreakBool c with
    | false => rfl
    | true =>
      have h := hstop (.inl (.inl (.inl hb)))
      subst c
      have hf : isLineBreakBool ':' = false := by decide
      rw [hf] at hb
      cases hb
  have hoffline : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c := by
    intro h
    have hcolon := hstop (.inr h)
    subst c
    exact (by unfold L4YAML.Proofs.LineOpenGuard.OffLine; decide : ¬ L4YAML.Proofs.LineOpenGuard.OffLine ':') h
  exact fresh_white_at_column_refuted B.2.2.1 B.2.1 hp (B.2.2.1.step B.1) h0 hd
    hoff htin hPoss hOffP hmarker hc.1 hnw hnb (content_ne_comment hc.2.2) hoffline hle

/-- The actual SideKey demand is now exclusively right of the top level.
The map/sequence-overlay stay routes, left off-level routes, block scalars
and multi-line key body routes are all absent. -/
lemma content_key_owed_right_only {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c) :
    p.currentIndent < (p.col : Int) ∧
    (OpenFinished ⟨input.toList,0⟩ s ∨
     (∃ sp_scan, ScannerSurfCorr s sp_scan ∧ sp_scan.col = 0 ∧ s.allowDirectives = false) ∨
     (KeyWhiteRun s p ∧ CompactGuard s p)) := by
  have hr := content_demand_route_reduced B.2.2.1 B.1 hp hc h0 hd ho
  have b := bundle_of_prefix B.2.2.1
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp b.base
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp b.mono
  have he : ∀ l ks, levelsOf p = l :: ks → (l.width : Int) = p.currentIndent :=
    fun _ _ => levelsOf_head_width hb hm
  have hNo : ∀ {ks}, levelsOf p = FrameLevel.map p.col :: ks → KeyWhiteRun s p → False := by
    intro ks hk hw
    have hci := he _ _ hk
    exact (content_key_at_column_no_white B hp hc h0 hd (by simpa using Int.le_of_eq hci)) hw
  rcases hr with ⟨⟨ks,hk⟩, hw⟩ | ⟨⟨ks,hk⟩,hw⟩ | ⟨hn,hs,ho⟩
  · exact (hNo hk hw).elim
  · have hci := he _ _ hk
    exact ((content_key_at_column_no_white B hp hc h0 hd (by simpa using Int.le_of_eq hci)) hw).elim
  · refine ⟨?_,ho⟩
    by_cases hr : p.currentIndent < (p.col : Int)
    · exact hr
    · exact ((content_demand_left_map_or_seq B.2.2.1 B.1 hp hc h0 hd (by omega)).elim hn hs).elim


private lemma equal_prefix_of_bytes {a b u v : List Char}
    (h : a ++ u = b ++ v) (hb : listByteSize a = listByteSize b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons x xs =>
      have hp := listByteSize_pos_of_ne_nil (l := x :: xs) (by simp)
      change 0 = listByteSize (x :: xs) at hb; omega
  | cons x xs ih =>
    cases b with
    | nil =>
      have hp := listByteSize_pos_of_ne_nil (l := x :: xs) (by simp)
      change listByteSize (x :: xs) = 0 at hb; omega
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      simp only [listByteSize] at hb
      exact congrArg (List.cons x) (ih h (by omega))

private lemma whites_chars {a b : SurfPos} (h : GStar SSWhite a b) :
    ∃ ws : List Char, a.chars = ws ++ b.chars ∧ ∀ x ∈ ws, x = ' ' ∨ x = '\t' := by
  induction h with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a b z hw _ ih =>
    obtain ⟨ws,hws,hwc⟩ := ih
    cases hw with
    | space cs k =>
      refine ⟨' ' :: ws,by simp at hws; simp [hws],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inl rfl
      · exact hwc x hm
    | tab cs k =>
      refine ⟨'\t' :: ws,by simp at hws; simp [hws],?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hm
      · exact .inr rfl
      · exact hwc x hm

/-- The exact byte-bounded RunTab between two cursors of a white span
is the very whitespace run walked backwards by the scanner. -/
lemma white_run_tab_reports {s p : ScannerState} {a z : SurfPos}
    (ha : ScannerSurfCorr s a) (hz : ScannerSurfCorr p z)
    (hws : GStar SSWhite a z) (hin : p.input = s.input)
    (hr : RunTab s p) : p.hasTabInPrecedingWhitespace = true := by
  obtain ⟨pre,hpre,hb⟩ := ha.input_prefix
  obtain ⟨post,hpost,hbp⟩ := hz.input_prefix
  obtain ⟨ws,hws',hwall⟩ := whites_chars hws
  have he : post = pre ++ ws := by
    apply List.append_cancel_right (bs := z.chars)
    rw [← hpost,hin,hpre,hws',List.append_assoc]
  obtain ⟨u,v,w,hsplit,hbu,hbv,htab⟩ := hr
  have hu : u = pre := equal_prefix_of_bytes
    (by rw [← List.append_assoc,← hsplit,hpre])
    (hbu.trans hb.symm)
  have hfull : u ++ v = post := equal_prefix_of_bytes
    (by rw [← hsplit,← hin,hpost])
    (hbv.trans hbp.symm)
  have hv : v = ws := by
    rw [hu,he] at hfull
    exact List.append_cancel_left hfull
  subst hu hv
  have hlen := L4YAML.Proofs.TabIndentBridge.listByteSize_length_le v
  have hn : v.length ≤ p.offset := by
    rw [he,listByteSize_append] at hbp; omega
  unfold ScannerState.hasTabInPrecedingWhitespace
  rw [← hbv]
  exact L4YAML.Proofs.TabIndentBridge.hasTabLoop_of_run p.input _ _ _ _
    (by rw [hin]; exact hsplit) hwall htab (by rw [hbv]; exact hn)

/-- A compact white-run residue cannot be the origin of a demanded fresh
key, at any column. The live colon rules out implicit values and document
markers, so the predecessor must be an explicit-entry indicator; its compact
guard would require a line break or a tab, both now refuted. -/
lemma fresh_white_compact_refuted {input : String} {s p t : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (pathT : ScanPrefix input t) (ht : t.flowLevel = 0) (hd : InheritedColon t)
    (hoff : t.simpleKey.pos.offset = p.offset) (htin : t.input = p.input)
    (hPoss : p.simpleKey.possible = true) (hpFresh : p.simpleKey.pos.offset = p.offset)
    (hmarker : p.markerOnLine = false) (hdp : p.directivesPresent = false)
    (hiv : p.implicitValueLine ≠ some p.line)
    (hnw : ¬ (c = ' ' ∨ c = '\t')) (hnb : isLineBreakBool c = false)
    (hnhash : c ≠ '#') (hoffline : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c)
    (hmap : ¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks) :
    ¬ (KeyWhiteRun s p ∧ CompactGuard s p) := by
  rintro ⟨hw,hguard⟩
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  obtain ⟨a,z,ha,hz,hws,hnz⟩ := fresh_white_span pathT ht hd hw hin htin hoff
  have hl := white_line_eq ha hz hin hws
  have hdpS : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hdp
  have hdoc : s.docStartLine ≠ some s.line := by
    unfold ScannerState.markerOnLine at hmarker
    rw [preprocess_preserves_docStartLine _ _ _ hp,hl] at hmarker
    simpa using hmarker
  have hivS : s.implicitValueLine ≠ some s.line := by
    rw [preprocess_preserves_implicitValueLine _ _ _ hp,hl] at hiv
    exact hiv
  have hFlag := fresh_of_possible_offset (bundle_of_prefix path).kbc hp hPoss hpFresh
  obtain ⟨tok,htok,hbi,_,had⟩ :=
    fresh_white_predecessor path hs hp hFlag hdoc hdpS hnw hnb hnhash hoffline ha hz hws hnz
  have hentry : EntryLast s := by
    refine ⟨tok,htok,?_⟩
    cases hv : tok.val <;> simp [L4YAML.Proofs.StepFacts.blockInd,hv] at hbi
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr ⟨rfl,hivS⟩)
  rcases hguard had hentry hmap with hcross | htab
  · omega
  · have h := white_run_tab_reports ha hz hws hin htab
    have hn := inherited_colon_no_key_tab pathT ht hd
    rw [htin,hoff] at hn
    unfold ScannerState.hasTabInPrecedingWhitespace at h
    rw [h] at hn
    cases hn



/-- With a fresh saved key, the direct-content owed class is now exactly
confined to finished parks and closed line starts; no whitespace residue
survives, at any indentation column. -/
lemma fresh_content_owed_only_park {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    OpenFinished ⟨input.toList,0⟩ s ∨
      (∃ sp_scan, ScannerSurfCorr s sp_scan ∧ sp_scan.col = 0 ∧ s.allowDirectives = false) := by
  obtain ⟨hr,hfin | hline | hw⟩ := content_key_owed_right_only B hp hc h0 hd ho
  · exact .inl hfin
  · exact .inr hline
  have hb := bundle_of_prefix B.2.2.1
  have hbase := L4YAML.Proofs.IndentStackBase.preprocess_base hp hb.base
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp hb.mono
  have hmap : ¬ ∃ ks, levelsOf p = FrameLevel.map p.col :: ks := by
    rintro ⟨ks,hk⟩
    have h := levelsOf_head_width hbase hm hk
    change (p.col : Int) = p.currentIndent at h
    omega
  obtain ⟨_,_,_,_,hPoss,hiv,hmarker⟩ := content_demand_same_line B.2.2.1 B.1 hp hc h0 hd
  have hk := content_demand_saved_pos B.2.2.1 B.1 hp hc h0 hd
  have hoff : t.simpleKey.pos.offset = p.offset := by rw [hk,hfresh]
  obtain ⟨sp,hcS⟩ := corr_of_prefix B.2.2.1
  have htin : t.input = p.input := by rw [scanNextToken_input hcS B.1,L4YAML.Proofs.TabIndentBridge.preprocess_input hp]
  have ⟨hnw,hstop⟩ := L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
  have hnb : isLineBreakBool c = false := by
    cases hb : isLineBreakBool c with
    | false => rfl
    | true =>
      have h := hstop (.inl (.inl (.inl hb)))
      subst c
      have hf : isLineBreakBool ':' = false := by decide
      rw [hf] at hb
      cases hb
  have hoffline : ¬ L4YAML.Proofs.LineOpenGuard.OffLine c := by
    intro h; have hcolon := hstop (.inr h); subst c
    exact (by unfold L4YAML.Proofs.LineOpenGuard.OffLine; decide : ¬ L4YAML.Proofs.LineOpenGuard.OffLine ':') h
  exact (fresh_white_compact_refuted B.2.2.1 B.2.1 hp (B.2.2.1.step B.1) h0 hd
    hoff htin hPoss hfresh hmarker hc.1 hiv hnw hnb (content_ne_comment hc.2.2) hoffline hmap hw).elim

end L4YAML.Tests.Guards.FreshWhiteComplete
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.KeyDemandFrontier
open L4YAML.Tests.Guards.FreshWhiteComplete
namespace L4YAML.Tests.Guards.FinishedParkGate

/-- A successful actual content step cannot have been a structural dispatch:
document markers contradict the content boundary, and a directive changes
the directive flag which content preserves. -/
lemma content_actual_structural_none {s p t : ScannerState} {c : Char}
    (hs : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : p.flowLevel = 0) :
    scanNextToken_dispatchStructural p c = .ok none := by
  obtain ⟨q,d,hq,⟨r,hr⟩,_⟩ := L4YAML.Proofs.FlowKeyRight.step_elim hs
  obtain ⟨rfl,rfl⟩ : q = p ∧ d = c := by simpa using hq.symm.trans hp
  cases r with
  | none => exact hr
  | some x =>
    have hx : x = t := by
      unfold scanNextToken at hs
      rw [hp] at hs
      simp only [bind, Except.bind, pure, Except.pure] at hs
      split at hs
      · cases hs
      · split at hs
        · cases hs
        · simpa [hr] using hs
    subst x
    have hz := structural_some_col hr
    have hbd : atDocumentBoundary q = false := by
      cases h : atDocumentBoundary q with
      | false => rfl
      | true => exact (notBoundary_of_col0 hc.not_boundary ⟨hz,h⟩).elim
    have hbS : atDocumentStart q = false ∧ atDocumentEnd q = false := by
      unfold atDocumentBoundary at hbd
      simpa using hbd
    have hnf : q.inFlow = false := by unfold ScannerState.inFlow; simp [h0]
    have hdir : t.directivesPresent = false := by
      rw [L4YAML.Proofs.ScannerDirectivesPresent.dispatchContent_preserves_directivesPresent _ _ _ hc.2.2]
      split <;> exact hc.1
    unfold scanNextToken_dispatchStructural at hr
    by_cases hpc : d = '%'
    · subst d
      simp [hnf,hz,hbS.1,hbS.2,bind,Except.bind,pure,Except.pure] at hr
      cases hScan : scanDirective q with
      | error e => simp [hScan] at hr
      | ok u =>
        simp [hScan] at hr
        subst hr
        rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hScan] at hdir
        cases hdir
    · simp [hnf,hz,hbS.1,hbS.2,hpc,pure,Except.pure] at hr

/-- The actual bare-document guard excludes a fresh key beyond the top after
a completed node, in the content and flow-open paths alike. -/
lemma fresh_right_completed_refuted {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hs : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hnb : ¬ (p.col = 0 ∧ atDocumentBoundary p = true))
    (hbare : scanNextToken_checkBareDocument p = .ok ())
    (hflag : p.simpleKeyAllowed = true) (hr : p.currentIndent < (p.col : Int))
    (hn : NodeLast s) : False := by
  have b := bundle_of_prefix path
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp,hs]; rfl
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp b.mono
  exact bareDocument_refutes_landing hbare hp hnb hnf hflag b.base
    (no_open_level_right_of_top hm hr) hn.completedTail.1

lemma fresh_flag_from_possible {s p : ScannerState} {c : Char}
    (hKBC : KeysBehindCursor s)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hposs : p.simpleKey.possible = true)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    p.simpleKeyAllowed = true := by
  cases hf : p.simpleKeyAllowed with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨u,w,hw,hs,hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
    have ha : u.simpleKeyAllowed = false := by
      rw [hs,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        saveSimpleKey_allowed] at hf; exact hf
    have hkey : p.simpleKey = s.simpleKey := by
      rw [hs,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,(saveSimpleKey_stale ha).1]
      rcases hu with rfl | rfl
      · exact skipToContent_preserves_simpleKey _ _ hw
      · show (unwindIndents w w.col).simpleKey = s.simpleKey
        rw [unwindIndents_preserves_simpleKey]
        exact skipToContent_preserves_simpleKey _ _ hw
    have ht := hKBC.1 (by rwa [← hkey] : s.simpleKey.possible = true)
    have hge := preprocess_offset_ge s p c hp
    rw [← hkey,hfresh] at ht
    omega

/-- The fresh-key branch with a genuine completed node is impossible. -/
lemma fresh_content_owed_not_node {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (ho : KeyOwed ⟨input.toList,0⟩ s p t c)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    ¬ NodeLast s := by
  intro hn
  have hr := (content_key_owed_right_only B hp hc h0 hd ho).1
  have h0p := (preprocess_preserves_flowLevel _ _ _ hp).trans B.2.1
  have hbare := block_step_bare B.1 hp (content_actual_structural_none B.1 hp hc h0p)
  have hFlag := fresh_flag_from_possible (bundle_of_prefix B.2.2.1).kbc hp
    (content_demand_same_line B.2.2.1 B.1 hp hc h0 hd).2.2.2.2.1 hfresh
  exact fresh_right_completed_refuted B.2.2.1 B.2.1 hp (notBoundary_of_col0 hc.not_boundary)
    hbare hFlag hr hn


/-- The closed line-start park cannot be a document marker, directive,
indicator or property. It necessarily ends a real node. -/
lemma closed_line_start_node {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hcol : s.col = 0) (hdir : s.allowDirectives = false)
    (hdp : s.directivesPresent = false) :
    NodeLast s := by
  cases path with
  | seed =>
    unfold scanSeed at hdir
    split at hdir
    · simp only [ScannerState.consumeBOM,ScannerState.advance] at hdir
      repeat' split at hdir
      all_goals simp [ScannerState.emit,ScannerState.mk'] at hdir
    · simp [ScannerState.emit,ScannerState.mk'] at hdir
  | @step prev s path hstep =>
    obtain ⟨q,c,hq,hkind⟩ := step_kind hstep
    have hfl := preprocess_preserves_flowLevel _ _ _ hq
    have hbehind := (L4YAML.Proofs.StepFacts.behind_of_prefix (path.step hstep)).1
    rcases hkind with ⟨_,_,_,hd⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
      cases hdp
    · exfalso
      rcases hm with ⟨_,rfl⟩ | ⟨_,hend⟩
      · obtain ⟨ends,ds,ht,_,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens q
        have ht' : (scanDocumentStart q).tokens = (q.tokens.toList ++ ends).toArray.push ds := by apply Array.ext'; simpa using ht
        have hb : (scanDocumentStart q).tokens.back? = some ds := by rw [ht',Array.back?_push]
        have h := hbehind ds (by rw [hb]; simp) 3 (by rw [hv]; rfl)
        omega
      · obtain ⟨ends,de,ht,_,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q s hend
        have ht' : s.tokens = (q.tokens.toList ++ ends).toArray.push de := by apply Array.ext'; simpa using ht
        have hb : s.tokens.back? = some de := by rw [ht',Array.back?_push]
        have h := hbehind de (by rw [hb]; simp) 3 (by rw [hv]; rfl)
        omega
    · rcases Nat.eq_zero_or_pos prev.flowLevel with hz | hz
      · have h := flow_dispatch_open hf (by rw [adOf_flowLevel,hfl]; exact hz)
        omega
      · exact nodeLast_of_flowClose hf (by rw [adOf_flowLevel,hfl]; exact hz) h0
    · exfalso
      rcases dispatchBlockIndicators_indicator_of_some hi.2 with rfl | rfl | rfl
      · have ht := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ (dispatchBlock_dash_scanBlockEntry hi.2)
        obtain ⟨t,hb,hv⟩ : ∃ t, s.tokens.back? = some t ∧ t.val = .blockEntry := by rw [ht]; simp [ScannerState.emit]
        have h := hbehind t (by rw [hb]; simp) 1 (by rw [hv]; rfl)
        omega
      · have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ (dispatchBlock_question_scanKey hi.2)
        obtain ⟨t,hb,hv⟩ : ∃ t, s.tokens.back? = some t ∧ t.val = .key := by rw [ht]; simp [ScannerState.emit]
        have h := hbehind t (by rw [hb]; simp) 1 (by rw [hv]; rfl)
        omega
      · have ht := TPendingNode.scanValue_tokens _ _ (dispatchBlock_colon_scanValue hi.2)
        obtain ⟨t,hb,hv⟩ : ∃ t, s.tokens.back? = some t ∧ t.val = .value := by rw [ht]; simp [ScannerState.emit]
        have h := hbehind t (by rw [hb]; simp) 1 (by rw [hv]; rfl)
        omega
    · by_cases hpr : c = '&' ∨ c = '!'
      · obtain ⟨_,ha⟩ := dispatchContent_prop_flags (by rw [adOf_peek]; exact preprocess_some_peek hq) hc.2.2 hpr
        have hfl' := dispatchContent_preserves_flowLevel _ _ _ hc.2.2
        have hprev : prev.flowLevel = 0 := by rw [← hfl,← adOf_flowLevel q]; exact hfl'.symm.trans h0
        have hflag := lineStart_of_content hprev hq hc hcol
        rw [ha] at hflag
        cases hflag
      · exact nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))

/-- The fresh-content origin has no KeyOwed residue at any reachable demand.
Both final parks have now been refuted on their actual scanner checks. -/
lemma fresh_content_demand_not_owed {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    ¬ KeyOwed ⟨input.toList,0⟩ s p t c := by
  intro ho
  have hn := fresh_content_owed_not_node B hp hc h0 hd ho hfresh
  obtain ⟨_,_,_,_,hPoss,_,_⟩ := content_demand_same_line B.2.2.1 B.1 hp hc h0 hd
  have hf := fresh_flag_from_possible (bundle_of_prefix B.2.2.1).kbc hp hPoss hfresh
  obtain ⟨_,_,sp,_,_,_,_,_,hcS,_,_,_,_,hls⟩ := id B.2.2.2.2.1
  rcases fresh_content_owed_only_park B hp hc h0 hd ho hfresh with hfin | ⟨z,hz,hcol,hdir⟩
  · obtain ⟨_,_,_,_,_,_,hlast⟩ := hfin
    have hstay := hlast.resolve_left hn
    have hOpen := propOpen_of_stayProp B.1 B.2.1 hp hcS hls hstay
    have hFalse := hOpen.2.1
    rw [hf] at hFalse
    exact Bool.noConfusion hFalse
  · have hcolS : s.col = 0 := by rw [← hz.col_eq]; exact hcol
    have hdpS : s.directivesPresent = false := by
      rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact hc.1
    exact hn (closed_line_start_node B.2.2.1 B.2.1 hcolS hdir hdpS)

/-- Actual grammar carrier at EVERY fresh content key demand, obtained from
the original frames producer, not inferred from scanner geometry. -/
lemma fresh_content_key_carrier {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (h0 : t.flowLevel = 0) (hd : InheritedColon t)
    (hfresh : p.simpleKey.pos.offset = p.offset) : KeyCarrier ⟨input.toList,0⟩ t := by
  have h := colonKey_of_content B.2.2.2.2.1 B.2.1 hp hc B.1
  exact colonKey_iff_demand.mp (h.resolve_right (fresh_content_demand_not_owed B hp hc h0 hd hfresh)) hd


end L4YAML.Tests.Guards.FinishedParkGate
end
