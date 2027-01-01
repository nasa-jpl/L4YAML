module
public import L4YAML.Proofs.GrammarEquivalence.ActualPropertySibling

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.PropertyOrder
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.DanglingStepCases
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.CompletedParkFacts
open L4YAML.Tests.Guards.CompletedGapRefutation
open L4YAML.Tests.Guards.FlowGapRefutation
open L4YAML.Tests.Guards.ActualSiblingPair
open L4YAML.Tests.Guards.PropertyParkRefutation
open L4YAML.Tests.Guards.DanglingFlowRelay
open L4YAML.Tests.Guards.ResolvedSiblingPair
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.ActualBlockTopLanding
open L4YAML.Tests.Guards.ActualBlockLineStart
open L4YAML.Proofs.PendingKeysStable
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Tests.Guards.FlowPropertyTransport (keep)
open L4YAML L4YAML.Surface
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Tests.Guards.RootAtomTransition
open L4YAML.Tests.Guards.ActualPropertySibling
open L4YAML.Tests.Guards.CompletedDanglingColon
namespace L4YAML.Tests.Guards.ActualFlowSibling
/-- A fresh reservation after a completed node preserves a real
non-property, non-offering predecessor, whether or not blocks unwind. -/
def NonOfferPrev (ts : Array PT) : Prop :=
  ∃ i, prevRealIdx? ts ts.size = some i ∧ ts[i]!.val.isNodeProperty = false ∧
    ts[i]!.val.offersNodeSlot = false

lemma nonOffer_push_real {ts : Array PT} {p : PT} (hph : p.val ≠ .placeholder)
    (hnp : p.val.isNodeProperty = false) (hno : p.val.offersNodeSlot = false) :
    NonOfferPrev (ts.push p) := by
  refine ⟨ts.size,?_ ,?_ ,?_⟩
  · rw [Array.size_push]; exact prevRealIdx?_push_top hph
  · rw [push_getElem!_top]; exact hnp
  · rw [push_getElem!_top]; exact hno

lemma nonOffer_push_ph {ts : Array PT} {p : PT} (hph : p.val = .placeholder)
    (h : NonOfferPrev ts) : NonOfferPrev (ts.push p) := by
  obtain ⟨i,hi,hp,ho⟩ := h
  have hlt := prevRealIdx?_lt hi
  exact ⟨i,(prevRealIdx?_push_placeholder_top hph).trans hi,
    by rwa [push_getElem!_below i hlt],by rwa [push_getElem!_below i hlt]⟩

lemma nodeLast_nonOffer {s : ScannerState} (hn : NodeLast s) : NonOfferPrev s.tokens := by
  obtain ⟨t,ht,hv⟩ := hn
  obtain ⟨a,b,he⟩ := Array.eq_push_of_size_ne_zero (xs := s.tokens) (by
    intro h; rw [Array.eq_empty_of_size_eq_zero h] at ht; cases ht)
  rw [he,Array.back?_push] at ht
  obtain rfl := Option.some.inj ht
  rw [he]
  apply nonOffer_push_real
  all_goals rcases hv with h | h | h <;> cases hv' : b.val <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty,YamlToken.offersNodeSlot]

lemma preprocess_nonOffer {s p : ScannerState} {c : Char} (hn : NonOfferPrev s.tokens)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) : NonOfferPrev p.tokens := by
  obtain ⟨u,w,hw,hs,hcases⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have htok := skipToContent_preserves_tokens s w hw
  have hu : NonOfferPrev u.tokens := by
    rcases hcases with rfl | rfl
    · rwa [htok]
    · change NonOfferPrev (unwindIndents w (w.col : Int)).tokens
      rcases unwindIndents_tokens_shape w (w.col : Int) with he | ⟨a,b,he,hb⟩
      · rwa [he,htok]
      · rw [he]; apply nonOffer_push_real <;> rw [hb] <;> decide
  rw [hs,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_tokens]
  rcases saveSimpleKey_tokens_shape u with he | ⟨t,ht,he⟩
  · rwa [he]
  · rw [he]; exact nonOffer_push_ph ht (nonOffer_push_ph ht hu)

lemma SlotHeld.dangling_no_offer {sc0 s_bc s_cl : ScannerState} {p : PT}
    (h : SlotHeld sc0 s_bc 0) (hn : NonOfferPrev sc0.tokens)
    (htok : s_cl.tokens = s_bc.tokens.push p) (hcl : p.val.isFlowClose = true)
    (hind : s_cl.indents = s_bc.indents) (hflow : s_cl.inFlow = false) :
    danglingNodePos? s_cl ≠ none := by
  obtain ⟨i,hi,hnp,hno⟩ := hn
  have hsz := h.1.toParkCore.size_le
  have hph : p.val ≠ .placeholder := by cases hv : p.val <;> simp_all [YamlToken.isFlowClose]
  have hpre : ∀ j, j < s_bc.tokens.size → s_cl.tokens[j]! = s_bc.tokens[j]! :=
    fun j hj => by rw [htok,push_getElem!_below j hj]
  have hlast : prevRealIdx? s_cl.tokens s_cl.tokens.size = some s_bc.tokens.size := by
    rw [htok,Array.size_push]; exact prevRealIdx?_push_top hph
  have hclose : s_cl.tokens[s_bc.tokens.size]!.val.isFlowClose = true := by
    rw [htok,push_getElem!_top]; exact hcl
  have hbelow : ∀ j, j < sc0.tokens.size → s_cl.tokens[j]! = sc0.tokens[j]! :=
    fun j hj => (hpre j (by omega)).trans (h.1.below j hj)
  have hprev := prevRealIdx?_congr_below hbelow sc0.tokens.size (Nat.le_refl _)
  rw [hi] at hprev
  have hilt := prevRealIdx?_lt hi
  have hst : propsRunStart s_cl.tokens sc0.tokens.size = sc0.tokens.size := by
    simp [propsRunStart,hprev,hbelow i hilt,hnp]
  have hh := h.1.dangling_fires hpre hind hflow hlast hclose hst (fun j hj => by
    have he := Option.some.inj (hprev.symm.trans hj)
    subst j
    rwa [hbelow i hilt])
  rw [hh]; simp

lemma slot_step_restore {input : String} {sc0 s q : ScannerState}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (h1 : 1 ≤ s.flowLevel) (had : s.allowDirectives = false)
    (hh : SlotHeld sc0 s (s.flowLevel - 1))
    (hn : NonOfferPrev sc0.tokens)
    (hkey : s.simpleKeyStack[0]? = some sc0.simpleKey) :
    (1 ≤ q.flowLevel → SlotHeld sc0 q (q.flowLevel-1) ∧
        q.simpleKeyStack[0]? = some sc0.simpleKey) ∧
      (q.flowLevel = 0 → danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey) := by
  have hkeep := slotHeld_of_flow_step hstep h1 had hh
  have hin : s.inFlow = true := by unfold ScannerState.inFlow; simp; omega
  obtain ⟨sp,c,hpre,hs,hdis⟩ := L4YAML.Proofs.FlowKeyRight.step_elim hstep
  have hfl := preprocess_preserves_flowLevel s sp c hpre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rwa [hfl]
  have hp := hh.preprocess hin hpre
  have hstack := preprocess_preserves_simpleKeyStack s sp c hpre
  rcases hdis with hstr | ⟨ad,had',hdisp⟩
  · exact absurd hstr (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
      sp q c hinp (by rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives s sp c hpre]; exact had))
  have hfa : ad.flowLevel = s.flowLevel := by rcases had' with rfl | rfl <;> exact hfl
  have hina : ad.inFlow = true := by rcases had' with rfl | rfl <;> exact hinp
  have hsk : ad.simpleKeyStack = s.simpleKeyStack := by rcases had' with rfl | rfl <;> exact hstack
  have ha : SlotHeld sc0 ad (ad.flowLevel-1) := by
    rw [hfa]; rcases had' with rfl | rfl
    · exact hp
    · exact hp.congr rfl rfl rfl rfl
  have hkeyad : ad.simpleKeyStack[0]? = some sc0.simpleKey := by rw [hsk]; exact hkey
  have hsync := (repInv_of_prefix path).2
  have hslen := hsync.2.trans hsync.1.symm
  have hadlen : ad.simpleKeyStack.size = ad.flowLevel := by rw [hsk,hfa,hslen]
  have keep (hfl' : q.flowLevel = ad.flowLevel) (hsks : q.simpleKeyStack = ad.simpleKeyStack) :
      (1 ≤ q.flowLevel → SlotHeld sc0 q (q.flowLevel-1) ∧ q.simpleKeyStack[0]? = some sc0.simpleKey) ∧
      (q.flowLevel = 0 → danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey) := by
    refine ⟨fun h => ⟨hkeep.1 h,by rw [hsks]; exact hkeyad⟩,?_⟩
    intro hz; omega
  have opn (hfl' : q.flowLevel = ad.flowLevel+1)
      (hsks : q.simpleKeyStack = ad.simpleKeyStack.push ad.simpleKey) :
      (1 ≤ q.flowLevel → SlotHeld sc0 q (q.flowLevel-1) ∧ q.simpleKeyStack[0]? = some sc0.simpleKey) ∧
      (q.flowLevel = 0 → danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey) := by
    refine ⟨fun h => ⟨hkeep.1 h,?_⟩,?_⟩
    · rw [hsks,Array.getElem?_push_lt (by omega)]; simpa [Array.getElem?_eq_getElem (by omega : 0 < ad.simpleKeyStack.size)] using hkeyad
    · intro hz; omega
  have cls {t : PT} (hfl' : q.flowLevel = ad.flowLevel-1)
      (htok : q.tokens = ad.tokens.push t) (ht : t.val.isFlowClose = true)
      (hind : q.indents = ad.indents)
      (hsks : q.simpleKeyStack = ad.simpleKeyStack.pop)
      (hrest : q.simpleKey = ad.simpleKeyStack.back?.getD {}) :
      (1 ≤ q.flowLevel → SlotHeld sc0 q (q.flowLevel-1) ∧ q.simpleKeyStack[0]? = some sc0.simpleKey) ∧
      (q.flowLevel = 0 → danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey) := by
    refine ⟨fun h => ⟨hkeep.1 h,?_⟩,?_⟩
    · have hsz : 0 < ad.simpleKeyStack.pop.size := by simp; omega
      rw [hsks,Array.getElem?_pop,if_pos (by omega)]; exact hkeyad
    · intro hz
      have hbase : ad.flowLevel = 1 := by omega
      have ha' : SlotHeld sc0 ad 0 := by rwa [show ad.flowLevel-1=0 by omega] at ha
      have hqf : q.inFlow = false := by unfold ScannerState.inFlow; rw [hz]; rfl
      refine ⟨SlotHeld.dangling_no_offer ha' hn htok ht hind hqf,?_⟩
      rw [hrest,Array.back?_eq_getElem?,show ad.simpleKeyStack.size-1=0 by omega,hkeyad]
      rfl
  rcases hdisp with hflow | hblock | hcontent
  · unfold scanNextToken_dispatchFlowIndicators at hflow
    simp only [bind,Except.bind,pure,Except.pure] at hflow
    split at hflow
    · cases hflow
    · repeat' split at hflow
      all_goals first | cases hflow | (simp only [Except.ok.injEq,Option.some.injEq] at hflow; subst hflow) | skip
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel ad)
          (scanFlowSequenceStart_stack_pushed ad)
      · exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos ad (by omega))
          (scanFlowSequenceEnd_tokens ad) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowSequenceEnd_preserves_indents ad)
          (scanFlowSequenceEnd_stack_popped ad) (scanFlowSequenceEnd_simpleKey_restored ad)
      · exact opn (L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel ad)
          (scanFlowMappingStart_stack_pushed ad)
      · exact cls (L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos ad (by omega))
          (scanFlowMappingEnd_tokens ad) rfl
          (L4YAML.Proofs.EmitterScannability.scanFlowMappingEnd_preserves_indents ad)
          (scanFlowMappingEnd_stack_popped ad) (scanFlowMappingEnd_simpleKey_restored ad)
      · rename_i hfe
        exact keep (scanFlowEntry_preserves_flowLevel _ _ hfe) (scanFlowEntry_preserves_simpleKeyStack _ _ hfe)
  · exact keep (dispatchBlockIndicators_preserves_flowLevel _ _ _ hblock)
      (dispatchBlockIndicators_preserves_simpleKeyStack _ _ _ hblock)
  · exact keep (dispatchContent_preserves_flowLevel _ _ _ hcontent) (dispatchContent_preserves_simpleKeyStack _ _ _ hcontent)

lemma slot_completed_park_indents {input : String} {sc0 s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (h1 : 1 ≤ s.flowLevel)
    (hh : SlotHeld sc0 s (s.flowLevel-1))
    (hn : NonOfferPrev sc0.tokens)
    (hkey : s.simpleKeyStack[0]? = some sc0.simpleKey)
    (hmark : NoMarkAt s sc0.simpleKey.pos.line)
    (fuel : Nat) (hs : scanLoop s fuel = .ok raw) :
    ∃ q, Tail s q ∧ ScanPrefix input q ∧ CompletedPark q ∧
      danglingNodePos? q ≠ none ∧ q.simpleKey = sc0.simpleKey ∧
      q.indents = sc0.indents ∧ NoMarkAt q sc0.simpleKey.pos.line ∧
      ∃ remaining, remaining < fuel ∧ scanLoop q remaining = .ok raw := by
  induction fuel generalizing s with
  | zero => simp [scanLoop] at hs
  | succ n ih =>
    cases ht : scanNextToken s with
    | error e => simp [scanLoop,ht] at hs
    | ok o =>
      cases o with
      | none => simp [scanLoop,ht,show 0 < s.flowLevel by omega] at hs
      | some t =>
        have htail : scanLoop t n = .ok raw := by simpa [scanLoop,ht] using hs
        have had : s.allowDirectives = false :=
          no_directive_in_flow_of_prefix path (by unfold ScannerState.inFlow; simp; omega)
        have hh' := slot_step_restore path ht h1 had hh hn hkey
        obtain ⟨p,c,hpre,_⟩ := step_arms ht
        have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
        have hmark' := hmark.transport (step_no_block_key_marks path ht hpre (by
          intro hf
          unfold ScannerState.inFlow at hf
          rw [hfl] at hf
          simp at hf; omega))
        by_cases hz : t.flowLevel = 0
        · obtain ⟨hd,hk⟩ := hh'.2 hz
          have hi := L4YAML.Proofs.FlowSync.scanNextToken_indents_of_inFlow s t
            (by unfold ScannerState.inFlow; simp; omega) ht
          exact ⟨t,.step .refl ht,.step path ht,close_completed_park path ht h1 hz,hd,hk,
            hi.trans hh.1.1.ind,hmark',n,by omega,htail⟩
        · have h1' : 1 ≤ t.flowLevel := by omega
          obtain ⟨hhold,hkey'⟩ := hh'.1 h1'
          obtain ⟨q,htq,hqpath,hqpark,hqd,hqk,hqi,hqm,m,hm,hqscan⟩ :=
            ih (.step path ht) h1' hhold hkey' hmark' htail
          have chain {x y z : ScannerState} (hxy : Tail x y) (hyz : Tail y z) : Tail x z := by
            induction hyz with
            | refl => exact hxy
            | step _ he ih' => exact .step ih' he
          exact ⟨q,chain (.step .refl ht) htq,hqpath,hqpark,hqd,hqk,hqi,hqm,m,by omega,hqscan⟩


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


lemma rearmed_step_off_line {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hf : s.flowLevel = 0)
    (hn : NodeLast s) (ha : p.simpleKeyAllowed = true) (hoff : ¬ OffLine c) : s.line < p.line ∨ s.col = 0 := by
  by_cases hline : s.line < p.line
  · exact .inl hline
  by_cases hzero : s.col = 0
  · exact .inr hzero
  exfalso
  have hbad : p.line ≤ s.line ∧ s.col ≠ 0 := ⟨by omega,hzero⟩
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hcol : sp.col ≠ 0 := by rw [hcorr.col_eq]; exact hbad.2
  obtain ⟨mid,ws,land,hcases,hws,hcom,hcp,hland,_⟩ := preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
  have hpk := preprocess_peek_eq s p c hpre
  have he : land = ws := hland.resolve_right (by rw [hpk]; simp)
  subst land
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hpre
  have hw : GStar SSWhite sp ws := by
    rcases hcases with ⟨hssl,_,_,_⟩ | ⟨rfl,_,_,_,_⟩
    · exfalso
      rcases hssl with hssl | ⟨_,a,b,hCT,hB,hstar⟩
      · exact (line_lt_of_crossed hcorr hcp hin hpk hssl hws).elim (fun h => by omega) hbad.2
      · have hsuf := (gstar_suffix (fun _ _ => sswhite_suffix) hws).trans
          (gstar_suffix (fun _ _ => slComment_suffix) hstar)
        have hbreak := breakOrEnd_extend_left (scNbCommentText_suffix hCT) (sbComment_breakOrEnd hB)
        rcases breakOrEnd_extend_right hsuf hbreak with hb | hend
        · exact not_breakBetween_of_line hcorr hcp hin hbad.1 hb
        · have hh := peek_eq_head_of_corr hcp
          change ws.chars = [] at hend
          rw [hpk,hend] at hh
          cases hh
    · exact hws
  have hline : p.line = s.line := by
    obtain ⟨pp,cc,n,hp,hP,_⟩ := actual_halves path hstep
    rw [hpre] at hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hp))
    have := hP.line
    omega
  have hflag := (preprocess_allowed_of_line_eq hpre hline).symm.trans ha
  have hpos : 0 < p.col := by
    obtain ⟨w,_,hcol',_⟩ := whites_bytes hw
    rw [←hcp.col_eq,hcol']; omega
  have hnw := nonstructural_no_ws hpre hstep hpos
  have hNW : ¬(c = ' ' ∨ c = '\t') := by rintro (rfl | rfl) <;> cases hnw
  have hhead := head_of_peek hcp hpk
  cases path with
  | seed =>
    obtain ⟨t,ht,hv⟩ := hn
    unfold scanSeed at ht
    split at ht
    · simp only [ScannerState.consumeBOM,ScannerState.advance] at ht
      repeat' split at ht
      all_goals
        simp [ScannerState.emit,ScannerState.mk'] at ht
        subst ht
        rcases hv with hv | hv | hv <;> cases hv
    · simp [ScannerState.emit,ScannerState.mk'] at ht
      subst ht
      rcases hv with hv | hv | hv <;> cases hv
  | @step prev s old hs =>
    obtain ⟨r,d,hpr,hkind⟩ := step_kind hs
    rcases hkind with ⟨_,_,_,hd⟩ | hm | ⟨_,hflow⟩ | ⟨_,hb⟩ | ⟨_,_,hc⟩
    · have hdp := L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd
      have hno := nodeLast_allow_false (.step old hs) hn
      have hh := (dirInv_of_prefix (.step old hs)).2.dpAD hdp
      rw [hno] at hh; cases hh
    · rcases hm with ⟨_,rfl⟩ | ⟨_,hd⟩
      · exact (not_nodeLast_docStart _ hn)
      · obtain ⟨t,ht,h⟩ := hn
        obtain ⟨E,de,htk,_,hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens r s hd
        have he : t = de := by
          have h2 : s.tokens.toList.getLast? = some de := by rw [htk]; simp
          have h3 : s.tokens.back? = s.tokens.toList.getLast? := by simp [Array.back?,List.getLast?_eq_getElem?]
          rw [h3,h2] at ht; exact (Option.some.inj ht).symm
        subst he
        rw [hde] at h
        rcases h with h | h | h <;> cases h
    · rcases L4YAML.Proofs.StepFacts.flow_elim hflow with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,he⟩
      · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel (adOf r); omega
      · cases hflag
      · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel (adOf r); omega
      · cases hflag
      · have hfl := scanFlowEntry_preserves_flowLevel _ _ he
        have hfa := flow_dispatch_open hflow (by omega : (adOf r).flowLevel = 0)
        omega
    · exact TPendingNode.not_nodeLast_dispatchBlock hb.2 hn
    · have hbs := content_flag_implies_blockScalar hc.2.2 hflag
      rcases dispatchContent_blockScalar_restOffLine hbs hcorr.end_eq hc.2.2 with hz | hr
      · exact hbad.2 hz
      · exact hoff ((hr.to_surface hcorr).across_whites hw hhead hNW)

/-- The bare flow open of a same-level sibling carries both its saved
key and its original non-offering predecessor until the real base close. -/
lemma rearmed_flow_pair {input : String} {raw : Array PT} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hS : scanNextToken_dispatchStructural p c = .ok none)
    (h : scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some q))
    (ha : p.simpleKeyAllowed = true) (hc : c = '[' ∨ c = '{') :
    raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  obtain ⟨hcol,hsize,hwidth,hposs,hkcol⟩ := topLanding_rearmed path hf hstep hpre hS hn ha
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre,hf]; rfl
  obtain ⟨h1,hkeyq⟩ := flow_open_key path hstep hpre hnf hc h
  have hprev := preprocess_nonOffer (nodeLast_nonOffer hn) hpre
  obtain ⟨i,hi,hnp,hno⟩ := hprev
  have hst : propsRunStart p.tokens p.tokens.size = p.tokens.size := by simp [propsRunStart,hi,hnp]
  have hon : (p.indents.any fun e => e.column == (p.col : Int)) = true := by
    rw [Array.any_eq_true]
    refine ⟨p.indents.size-1,by omega,?_⟩
    unfold ScannerState.currentIndent at hcol
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by omega)] at hcol
    simpa using hcol.symm
  have hopen := (open_step_parts hstep hf h1 hpre).2
  have hh := slotHeld_of_open hstep hf h1 hpre ⟨by rwa [hopen],.inl hst⟩
  obtain ⟨E,hT,hE,hk,hidx,hpos⟩ := fresh_block_slots hpre hnf ha
  have hmark : NoMarkAt q p.simpleKey.pos.line := by
    rw [hpos]
    change NoMarkAt q p.line
    have ht := step_no_block_key_marks path hstep hpre (by intro _ he; rcases hc with h | h <;> rw [h] at he <;> cases he)
    have hoff : ¬ OffLine c := by rcases hc with rfl | rfl <;> unfold OffLine <;> decide
    rcases rearmed_step_off_line path hpre hstep hf hn ha hoff with hl | hzero
    · exact (no_future_mark path hl).transport ht
    · by_cases hl : s.line < p.line
      · exact (no_future_mark path hl).transport ht
      · obtain ⟨pp,cc,n,hp,hP,_⟩ := actual_halves path hstep
        rw [hpre] at hp
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hp))
        have hline : p.line = s.line := by have := hP.line; omega
        have hM : NoMarkAt s p.line := by rw [hline]; exact no_mark_current_line_at_zero path hzero
        exact hM.transport ht
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  obtain ⟨r,htail,hrpath,hrpark,hrdang,hrkey,hrind,hrmark,_,_,_⟩ :=
    slot_completed_park_indents hqpath h1 hh ⟨i,hi,hnp,hno⟩ hkeyq hmark fuel hscan
  have hrposs : r.simpleKey.possible = true := by rwa [hrkey]
  have hbound := ((fn_inv_of_prefix hrpath).2.2.1 hrposs).2.1
  have hlev : (r.simpleKey.pos.col : Int) ≤ r.currentIndent := by
    have he : r.currentIndent = p.currentIndent := by unfold ScannerState.currentIndent; rw [hrind]
    rw [hrkey,hkcol,he,hcol]; omega
  have hoff : r.simpleKey.pos.offset < r.offset := by
    rw [hrkey,hpos]
    change p.offset < r.offset
    have hadO : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
    have hadE : (adOf p).inputEnd = p.inputEnd := by unfold adOf; split <;> rfl
    have hOp := dispatchFlowIndicators_offset_gt _ _ _ (by rw [hadO,hadE]; exact preprocess_hasMore _ _ _ hpre) h
    rw [hadO] at hOp
    have := tail_offset_le htail
    omega
  have he := completed_gap_is_pair hrpath hraw hrpark hrdang hrposs hoff (by rwa [hrkey]) hbound hlev
  rwa [hrkey] at he

lemma actual_flow_sibling_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hS : scanNextToken_dispatchStructural p c = .ok none)
    (h : scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some q))
    (ha : p.simpleKeyAllowed = true) (hc : c = '[' ∨ c = '{') :
    let f := L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep s.tokens.size)
    f = some .blockEnd ∨ f = some .key := by
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre,hf]
    rfl
  obtain ⟨E,hT,hE,hposs,hidx,hpos⟩ := fresh_block_slots hpre hnf ha
  cases E with
  | nil =>
    simp at hidx
    have hpair := rearmed_flow_pair path hraw hf hn hpre hstep hS h ha hc
    rw [hidx] at hpair
    have hk : raw[s.tokens.size+1]?.any (·.val = .key) = true := by simp [hpair.2]
    have he := filter_kept_at hk (by decide)
    rw [filter_skip_placeholder hpair.1] at he
    exact .inr he
  | cons e E =>
    have hsize := congrArg List.length hT
    simp at hsize
    have hi : s.tokens.size < p.tokens.size := by omega
    have hslots := prepared_final_slots path hraw hpre hstep
    have hir : s.tokens.size < raw.size := by have := hslots.1; omega
    have ht : p.tokens[s.tokens.size]? = some e := by
      rw [←Array.getElem?_toList,hT,List.append_assoc,List.getElem?_append_right (by simp)]
      simp
    rw [Array.getElem?_eq_getElem hi] at ht
    have hv : p.tokens[s.tokens.size].val = .blockEnd := by rw [Option.some.inj ht]; exact hE e (by simp)
    have hr : raw[s.tokens.size].val = .blockEnd := by
      rcases hslots.2 s.tokens.size hi with he | ⟨hph,_⟩
      · rw [he,hv]
      · rw [hv] at hph; cases hph
    exact .inl (filter_kept_at (by rw [Array.getElem?_eq_getElem hir]; simp [hr]) (by decide))

end L4YAML.Tests.Guards.ActualFlowSibling
