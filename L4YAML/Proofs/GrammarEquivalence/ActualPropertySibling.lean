module
public import L4YAML.Proofs.GrammarEquivalence.ActualSiblingPair
public import L4YAML.Proofs.GrammarEquivalence.PropertyParkRefutation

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
namespace L4YAML.Tests.Guards.ActualPropertySibling
lemma flow_completed_park_indents {input : String} {sc0 s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (h1 : 1 ≤ s.flowLevel)
    (hh : AnchorHeld sc0 s (s.flowLevel-1))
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
        have hh' := anchor_step_restore path ht h1 had hh hkey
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

lemma property_flow_resolves_pair {input : String} {s p q : ScannerState} {c : Char} {raw : Array PT}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (h : scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some q))
    (hc : c = '[' ∨ c = '{')
    (hf : s.inFlow = false) (hcol : 0 < s.col)
    (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false)
    (hr : L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens)
    (hprop : PropLast s) (hd : danglingNodePos? s ≠ none)
    (hkey : s.simpleKey.possible = true)
    (hoff : s.simpleKey.pos.offset < s.offset)
    (hmark : NoMarkAt s s.simpleKey.pos.line)
    (hbound : s.simpleKey.tokenIndex+1 < s.tokens.size)
    (hlevel : (s.simpleKey.pos.col : Int) ≤ s.currentIndent)
    (hs : scan input = .ok raw) :
    raw[s.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[s.simpleKey.tokenIndex+1]? = some ⟨s.simpleKey.pos,.key,s.simpleKey.pos⟩ := by
  obtain ⟨hline,hc0,htok,hind,hsk,hpf⟩ := dangling_stale_landing path hstep hpre hf hcol hnic hska hr hd
  have h0 : s.flowLevel = 0 := (L4YAML.Proofs.PendingKeySound.inFlow_false_iff s).mp hf
  obtain ⟨h1,hkeyq⟩ := flow_open_key path hstep hpre hpf hc h
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hpropOpen := propOpen_of_stayProp hstep h0 hpre hcorr (by omega) ⟨hprop,hd,hnic,hska⟩
  have hheld := anchorHeld_of_open hstep h0 h1 hpre hpropOpen
  have hm := hmark.transport (step_no_block_key_marks path hstep hpre (by
    intro _ he; rcases hc with hc | hc <;> rw [hc] at he <;> cases he))
  rw [←hsk] at hm
  have hqpath : ScanPrefix input q := .step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hs
  obtain ⟨r,htail,hrpath,hrpark,hrdang,hrkey,hrind,hrmark,_,_,_⟩ :=
    flow_completed_park_indents hqpath h1 hheld hkeyq hm fuel hscan
  rw [hsk] at hrkey hrmark
  rw [←hrkey] at hkey hoff hbound hrmark
  have hsize := (tail_depth hqpath htail).2.1
  have hsiz := (step_depth path hstep).1
  have hpast := scanNextToken_progress s q hstep
  have hle := tail_offset_le htail
  have hlev : (r.simpleKey.pos.col : Int) ≤ r.currentIndent := by
    rw [hrkey]
    unfold ScannerState.currentIndent at *
    rw [hrind,hind]
    exact hlevel
  have hh := completed_gap_is_pair hrpath hs hrpark hrdang hkey (by omega) hrmark (by omega) hlev
  rwa [hrkey] at hh

lemma property_park_resolves_pair {input : String} {raw : Array PT} {s : ScannerState}
    (path : ScanPrefix input s) (hpark : PropertyPark s) (hd : danglingNodePos? s ≠ none)
    (hkey : s.simpleKey.possible = true) (hoff : s.simpleKey.pos.offset < s.offset)
    (hmark : NoMarkAt s s.simpleKey.pos.line)
    (hbound : s.simpleKey.tokenIndex+1 < s.tokens.size)
    (hlevel : (s.simpleKey.pos.col : Int) ≤ s.currentIndent)
    (hfull : scan input = .ok raw)
    (fuel : Nat) (hs : scanLoop s fuel = .ok raw) :
    raw[s.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[s.simpleKey.tokenIndex+1]? = some ⟨s.simpleKey.pos,.key,s.simpleKey.pos⟩ := by
  induction fuel generalizing s with
  | zero => simp [scanLoop] at hs
  | succ n ih =>
    obtain ⟨hf,hcol,hnic,hska,hr,hprop,⟨t,ht,htp,htl⟩⟩ := hpark
    cases hstep : scanNextToken s with
    | error e => simp [scanLoop,hstep] at hs
    | ok o =>
      cases o with
      | none => exact (dangling_no_final_scan hd hstep hs).elim
      | some q =>
        have htail : scanLoop q n = .ok raw := by simpa [scanLoop,hstep] using hs
        obtain ⟨p,c,hpre,_⟩ := step_arms hstep
        obtain ⟨hline,hc,htok,hind,hsk,hpf⟩ :=
          dangling_stale_landing path hstep hpre hf hcol hnic hska hr hd
        have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
        have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
        have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
        have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hpf
        have hpcol : 0 < p.col := by omega
        have hqpath : ScanPrefix input q := .step path hstep
        have hpLast : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line = true := by
          rw [hadtok,htok,hadline,hline]
          exact L4YAML.Proofs.PropsRunLineCoupling.lastTokenIsNodePropertyOnLine_of_last ht htp htl
        have hmarkq := hmark.transport (step_marks_without_block_key path hstep hpre (by
          intro _ r h
          have hh := scanKey_ok_sameLine_false h hadf
          simp [hpLast] at hh))
        have hposp : p.simpleKey.pos.offset < p.offset := by
          rw [hsk]; have := preprocess_offset_ge s p c hpre; omega
        rcases dangling_property_next_cases path hstep hpre hf hcol hnic hska hr hd ht htp htl with hccontent | ⟨hbr,hflow⟩ | ⟨rfl,hval⟩
        · have hci : q.currentIndent = s.currentIndent := by
            unfold ScannerState.currentIndent
            have ha : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
            rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hccontent,ha,hind]
          have hprev : ∃ k, prevRealIdx? s.tokens s.tokens.size = some k ∧ s.tokens[k]!.val.isNodeProperty = true := by
            obtain ⟨v,hv,hvp⟩ := hprop
            obtain ⟨ts,v',he⟩ := Array.eq_push_of_size_ne_zero (xs:=s.tokens) (by
              intro hh; rw [Array.eq_empty_of_size_eq_zero hh] at hv; cases hv)
            rw [he,Array.back?_push] at hv
            obtain rfl := Option.some.inj hv
            have hne : v'.val ≠ .placeholder := by intro e; rw [e] at hvp; cases hvp
            exact ⟨ts.size,by rw [he,Array.size_push]; exact prevRealIdx?_push_top hne,
              by rw [he,push_getElem!_top]; exact hvp⟩
          have hdq := dangling_property_content path hstep hpre hccontent hf hcol hnic hska hprev hd
          by_cases hp : c = '&' ∨ c = '!'
          · have hqpark := property_park_actual path hstep hpre hpf hp hccontent
            have hqkey : q.simpleKey = s.simpleKey := by
              rcases hp with rfl | rfl
              · exact (dispatchContent_anchor_simpleKey hccontent).1.trans (hadsk.trans hsk)
              · exact (dispatchContent_tag_simpleKey hccontent).1.trans (hadsk.trans hsk)
            have hsz := (step_depth path hstep).1
            rw [←hqkey] at hkey hmarkq hbound hoff
            have hoff' : q.simpleKey.pos.offset < q.offset := by have := scanNextToken_progress _ _ hstep; omega
            have hlev : (q.simpleKey.pos.col : Int) ≤ q.currentIndent := by rwa [hqkey,hci]
            have hh := ih hqpath hqpark hdq hkey hoff' hmarkq (by omega) hlev htail
            rwa [hqkey] at hh
          · have hnicp : p.needIndentCheck = false := by
              exact L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false hf hpre
            obtain ⟨hqpark,hqpos,hqidx,hqposs⟩ :=
              body_completed_park path hstep hpre hccontent hpf hpcol hnicp
                (fun e => hp (.inl e)) (fun e => hp (.inr e)) hfull hdq
            rw [hsk] at hqpos hqidx hqposs
            have hqkey : q.simpleKey.possible = true := hqposs.trans hkey
            have hoff' : q.simpleKey.pos.offset < q.offset := by
              rw [hqpos]; have := scanNextToken_progress _ _ hstep; omega
            have hqmark : NoMarkAt q q.simpleKey.pos.line := by rw [hqpos]; exact hmarkq
            have hqbound : q.simpleKey.tokenIndex+1 < q.tokens.size := by
              rw [hqidx]; have := (step_depth path hstep).1; omega
            have hlev : (q.simpleKey.pos.col : Int) ≤ q.currentIndent := by rwa [hqpos,hci]
            have hh := completed_gap_is_pair hqpath hfull hqpark hdq hqkey hoff' hqmark hqbound hlev
            rwa [hqidx,hqpos] at hh
        · exact property_flow_resolves_pair path hstep hpre hflow hbr hf hcol hnic hska hr hprop hd hkey hoff hmark hbound hlevel hfull
        · have hposs : (adOf p).simpleKey.possible = true := by rw [hadsk,hsk]; exact hkey
          have hado : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
          have hpo : (adOf p).simpleKey.pos.offset < (adOf p).offset := by rw [hadsk,hado]; exact hposp
          have hpm := ready_no_mark_explicit path hpre hpf hmark
          have hadek : (adOf p).explicitKeyLine = p.explicitKeyLine := by unfold adOf; split <;> rfl
          have hmark' : (adOf p).explicitKeyLine ≠ some (adOf p).simpleKey.pos.line := by rw [hadek,hadsk,hsk]; exact hpm
          have hclear := no_mark_clear_keeps hposs hpo hmark'
          have hb : (adOf p).simpleKey.tokenIndex+1 < (adOf p).tokens.size := by rw [hadsk,hsk,hadtok,htok]; exact hbound
          have hpc : (adOf p).currentIndent = s.currentIndent := by
            unfold ScannerState.currentIndent
            have he : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
            rw [he,hind]
          have hlev : ((adOf p).simpleKey.pos.col : Int) ≤ (adOf p).currentIndent := by
            rw [hadsk,hsk,hpc]; exact hlevel
          have hpp : SimpleKeyPlaceholderInv (adOf p) := by
            have hp := (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre (fn_inv_of_prefix path).2.2).1
            unfold adOf; split <;> exact hp
          obtain ⟨hi,_,hph,_⟩ := hpp hposs
          have hph' : (adOf p).tokens[(adOf p).simpleKey.tokenIndex]?.any (·.val = .placeholder) = true := by
            rw [Array.getElem?_eq_getElem hi]
            simp [hph hi]
          have hF := L4YAML.Proofs.FlowSync.FlowSync_preprocess _ _ _ hpre
            (L4YAML.Proofs.IndentReplay.repInv_of_prefix path).2
          have hstack : (adOf p).simpleKeyStack = #[] := by
            have h := L4YAML.Proofs.BlockBalance.stack_empty hF hpf
            unfold adOf; split <;> exact Array.eq_empty_of_size_eq_zero h
          have hh := final_same_level_pair hqpath htail hval hadf hstack hclear hlev hb hph'
          rwa [hadsk,hsk] at hh

/-- An actual first property at a completed block node's sibling
landing is a dangling candidate; the scanner's successful continuation
must resolve both reservation slots at the existing level. -/
lemma rearmed_property_pair {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hc : c = '&' ∨ c = '!') :
    raw[p.simpleKey.tokenIndex]?.any (·.val = .placeholder) = true ∧
    raw[p.simpleKey.tokenIndex+1]? = some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  obtain ⟨hcol,hsize,hwidth,hposs,hkcol⟩ := topLanding_rearmed path hf hstep hpre hG.1 hn ha
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre,hf]
    rfl
  have hon : (p.indents.any fun e => e.column == (p.col : Int)) = true := by
    rw [Array.any_eq_true]
    refine ⟨p.indents.size-1,by omega,?_⟩
    unfold ScannerState.currentIndent at hcol
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by omega)] at hcol
    simpa using hcol.symm
  obtain ⟨i,hi,hv⟩ := preprocess_realPrev hn.completedTail.2.prev hpre
  have hnp : ∀ j, prevRealIdx? p.tokens p.tokens.size = some j →
      p.tokens[j]!.val.isNodeProperty = false := by
    intro j hj
    have he : i = j := Option.some.inj (hi.symm.trans hj)
    subst j; exact hv
  have hd := dispatch_first_property_guard hC.2.2 hc hnf hnp hon
  have hpark := property_park_actual path hstep hpre hnf hc hC.2.2
  have hsk : q.simpleKey = p.simpleKey := by
    have had : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
    rcases hc with rfl | rfl
    · exact (dispatchContent_anchor_simpleKey hC.2.2).1.trans had
    · exact (dispatchContent_tag_simpleKey hC.2.2).1.trans had
  have hci : q.currentIndent = p.currentIndent := by
    have had : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
    unfold ScannerState.currentIndent
    rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hC.2.2,had]
  have hlev : (q.simpleKey.pos.col : Int) ≤ q.currentIndent := by
    rw [hsk,hkcol,hci,hcol]; omega
  have hqposs : q.simpleKey.possible = true := by rwa [hsk]
  have hqbound := ((fn_inv_of_prefix (.step path hstep)).2.2.1 hqposs).2.1
  obtain ⟨E,hT,hE,hk,hidx,hpos⟩ := fresh_block_slots hpre hnf ha
  have hoff : q.simpleKey.pos.offset < q.offset := by
    rw [hsk,hpos]
    change p.offset < q.offset
    exact property_offset hpre hc hC.2.2
  have hmark : NoMarkAt q q.simpleKey.pos.line := by
    rw [hsk,hpos]
    change NoMarkAt q p.line
    have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
    have htransport := (content_marks hC.2.2).trans (had.trans (preprocess_marks hpre))
    rcases rearmed_content_off_line path hpre hstep hf hn ha hG hC with hl | hzero
    · exact (no_future_mark path hl).transport htransport
    · by_cases hl : s.line < p.line
      · exact (no_future_mark path hl).transport htransport
      · obtain ⟨pp,cc,n,hp,hP,_⟩ := actual_halves path hstep
        rw [hpre] at hp
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hp))
        have hline : p.line = s.line := by have := hP.line; omega
        have hM : NoMarkAt s p.line := by rw [hline]; exact no_mark_current_line_at_zero path hzero
        exact hM.transport htransport
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  have hh := property_park_resolves_pair hqpath hpark hd hqposs hoff hmark hqbound hlev hraw fuel hscan
  rwa [hsk] at hh

/-- All property-headed sibling landings, including property-only nodes,
scalar nodes and nested flow collections, now have a real parser-facing
key or block close. -/
lemma actual_property_sibling_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true)
    (hc : c = '&' ∨ c = '!') :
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
    have hpair := rearmed_property_pair path hraw hf hn hpre hstep hG hC ha hc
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

/-- Both ordinary and property contents at an actual rearmed sibling
landing have the same parser-facing follower; no content-character
exception or grammar hypothesis remains. -/
lemma actual_content_sibling_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0) (hn : NodeLast s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hG : BlockGate p c)
    (hC : ContentStep p q c) (ha : p.simpleKeyAllowed = true) :
    let f := L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep s.tokens.size)
    f = some .blockEnd ∨ f = some .key := by
  by_cases hc : c = '&' ∨ c = '!'
  · exact actual_property_sibling_follower path hraw hf hn hpre hstep hG hC ha hc
  · exact actual_ordinary_sibling_follower path hraw hf hn hpre hstep hG hC ha
      (fun h => hc (.inl h)) (fun h => hc (.inr h))

end L4YAML.Tests.Guards.ActualPropertySibling
