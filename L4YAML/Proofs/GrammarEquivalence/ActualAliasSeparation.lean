module
public import L4YAML.Proofs.GrammarEquivalence.ActualPropertyFrontier

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Proofs.StaleCursorFloor
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.RootPropertyRun
open L4YAML.Tests.Guards.RootAliasPredecessor
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ActualBlockTopLanding
open L4YAML.Tests.Guards.RawAliasOrigin
open L4YAML.Tests.Guards.AliasDispatchColon
open L4YAML.Tests.Guards.AliasColonContinuation
open L4YAML.Tests.Guards.RootAliasClosure
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.RootAtomProducer
open L4YAML.Tests.Guards.RawRootAtomFollower
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.CompletedParkFacts
open L4YAML.Tests.Guards.CompletedDanglingColon
open L4YAML.Tests.Guards.CompletedGapRefutation
open L4YAML.Tests.Guards.ActualIndicatorSibling
open L4YAML.Tests.Guards.ActualRearmedBodyMarker
open L4YAML.Tests.Guards.AllBlockTop
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.RootPropertyParserDepth
open L4YAML.Tests.Guards.RootSavedGap
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.IndentReplay
namespace L4YAML.Tests.Guards.ActualAliasSeparation
set_option maxHeartbeats 4000000
lemma previous_property_reader_exact {a : Array PT} {j : Nat} (hj : j < a.size)
    (hprop : a[j].val.isNodeProperty = true)
    (hsize : a.size = j+1 ∨ a.size = j+3)
    (hgap : ∀ k, j < k → k < a.size → a[k]!.val = .placeholder) :
    lastRealTokenBefore? a a.size = some a[j] := by
  have hn : a[j]!.val ≠ .placeholder := by
    rw [getElem!_pos a j hj]
    intro he; rw [he] at hprop; cases hprop
  unfold lastRealTokenBefore?
  rcases hsize with hs | hs
  · have hne : a[j].val ≠ .placeholder := by rwa [getElem!_pos a j hj] at hn
    simp [hs,show j+1-1=j by omega,getElem!_pos a j hj,hne]
  · have h1 := hgap (j+1) (by omega) (by omega)
    have h2 := hgap (j+2) (by omega) (by omega)
    simp only [hs,show j+3>0 by omega,↓reduceIte,show j+3-1=j+2 by omega,h2,
      beq_self_eq_true,Bool.true_and,show j+2>0 by omega,
      show j+2-1=j+1 by omega,h1,show j+2>1 by omega,
      show j+2-2=j by omega,getElem!_pos a j hj]
    simp


lemma property_prev_exact {input : String} {s p q end_ : ScannerState} {c : Char} {raw : Array PT}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (htail : Tail q end_)
    (hpref : end_.tokens.toList <+: raw.toList)
    {j k : Nat} (hj : j < raw.size) (hjk : k = p.tokens.size)
    (hgap : Gap raw j k) (hprop : raw[j].val.isNodeProperty = true) (hd : p.directivesPresent = false) :
    s.tokens.size = j+1 ∧ PropLast s ∧
      lastRealToken? s.tokens = some raw[j] ∧ lastRealToken? (adOf p).tokens = some raw[j] := by
  have hpj : j < p.tokens.size := by have := hgap.1; omega
  have hslots := exact_slots_at_property path hstep hpre htail hpref
  have hpropP : p.tokens[j].val.isNodeProperty = true := by
    rw [property_exact_back hslots hpj hj hprop]; exact hprop
  have hp_gap : ∀ l, j < l → l < p.tokens.size → p.tokens[l]!.val = .placeholder := by
    intro l h1 h2; exact exact_gap_placeholder hslots hgap (by omega) l h1 (by omega)
  obtain ⟨p',c,n,hpre',hP,hD⟩ := actual_halves path hstep
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  have hsj : j < s.tokens.size := by
    by_cases he : j < s.tokens.size
    · exact he
    obtain ⟨t,hget,hv,_⟩ := hP.mid (by omega) hpj
    rw [Array.getElem?_eq_getElem hpj] at hget
    rw [Option.some.inj hget] at hpropP
    rcases hv with he | he <;> rw [he] at hpropP <;> cases hpropP
  have hds : s.directivesPresent = false := by
    rwa [←preprocess_preserves_directivesPresent s p c hpre]
  have hreal := lastReal_of_prefix path hds
  have hjs : s.tokens.size = j+1 := by
    by_cases he : s.tokens.size = j+1
    · exact he
    have hl : j < s.tokens.size-1 := by omega
    have hsz := hP.size_le
    have hlt : s.tokens.size-1 < s.tokens.size := by omega
    have hlp : s.tokens.size-1 < p.tokens.size := by omega
    have hph := hp_gap (s.tokens.size-1) hl hlp
    have heq := hP.old (s.tokens.size-1) hlt
    rw [Array.getElem?_eq_getElem hlp,Array.getElem?_eq_getElem hlt] at heq
    rw [getElem!_pos p.tokens (s.tokens.size-1) hlp,Option.some.inj heq,←getElem!_pos s.tokens (s.tokens.size-1) hlt] at hph
    exact (hreal.2 hph).elim
  obtain ⟨E,P,hE,hEb,hPp⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_preExt hpre
  have hE0 : E = [] := by
    cases he : E with
    | nil => rfl
    | cons x xs =>
      have hsize := congrArg List.length hE
      simp [vals,toks,he] at hsize
      have hidx : s.tokens.size < p.tokens.size := by omega
      have hph := hp_gap s.tokens.size (by omega) hidx
      have hx := hEb x (by simp [he])
      have hEa := hE
      rw [List.append_assoc] at hEa
      have hget := congrArg (fun l : List YamlToken => l[s.tokens.size]?) hEa
      rw [List.getElem?_append_right (by simp [vals,toks])] at hget
      simp only [vals,toks,List.getElem?_map,Array.getElem?_toList,
        Array.getElem?_eq_getElem hidx,Option.map_some,List.length_map,Array.length_toList] at hget
      rw [show s.tokens.size-s.tokens.size=0 by omega,he] at hget
      simp at hget
      rw [getElem!_pos p.tokens s.tokens.size hidx,hget,hx] at hph
      cases hph
  have hsize := congrArg List.length hE
  simp [vals,toks,hE0,hjs] at hsize
  have hlen : p.tokens.size = j+1 ∨ p.tokens.size = j+3 := by
    rcases hPp with rfl | rfl <;> simp_all
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hsval : s.tokens[j] = raw[j] := by
    have he := hP.old j hsj
    rw [Array.getElem?_eq_getElem hpj,Array.getElem?_eq_getElem hsj] at he
    exact (Option.some.inj he).symm.trans (property_exact_back hslots hpj hj hprop)
  have hslast : s.tokens.back? = some raw[j] := by
    unfold Array.back?
    simp [hjs,Array.getElem?_eq_getElem hsj,hsval]
  have hsp : lastRealToken? s.tokens = some raw[j] := by
    unfold lastRealToken?
    have hne : raw[j].val ≠ .placeholder := by intro e; rw [e] at hprop; cases hprop
    simp [hjs,getElem!_pos s.tokens j hsj,hsval,hne]
  have hpp : lastRealToken? (adOf p).tokens = some raw[j] := by
    change lastRealTokenBefore? (adOf p).tokens (adOf p).tokens.size = _
    rw [hadt,previous_property_reader_exact hpj hpropP hlen hp_gap,property_exact_back hslots hpj hj hprop]
  exact ⟨hjs,⟨raw[j],hslast,hprop⟩,hsp,hpp⟩


lemma property_step_of_prefix {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hdp : sc.directivesPresent = false) (hpl : PropLast sc) :
    ∃ prev p c, ScanPrefix input prev ∧ prev.flowLevel = 0 ∧
      scanNextToken_preprocess prev = .ok (some (p,c)) ∧
      scanNextToken prev = .ok (some sc) ∧ ContentStep p sc c ∧ (c = '&' ∨ c = '!') := by
  cases path with
  | seed =>
    obtain ⟨tok, ht, hv⟩ := hpl
    have htok : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
      unfold scanSeed
      split
      · exact consumeBOM_preserves_tokens _
      · rfl
    rw [htok] at ht
    simp only [ScannerState.emit,Array.back?_push,Option.some.injEq] at ht
    subst ht
    cases hv
  | @step prev sc path hok =>
    obtain ⟨q,c,hq,hk⟩ := step_kind hok
    have hfl := preprocess_preserves_flowLevel _ _ _ hq
    rcases hk with ⟨_,_,_,hd⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
      cases hdp
    · exfalso
      rcases hm with ⟨_,rfl⟩ | ⟨_,hd⟩
      · exact not_propLast_docStart q hpl
      · obtain ⟨ends,de,htk,_,hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens q sc hd
        obtain ⟨t,ht,hv⟩ := hpl
        have htoks : sc.tokens = (q.tokens.toList ++ ends).toArray.push de := by
          apply Array.ext'
          simpa using htk
        rw [htoks,Array.back?_push] at ht
        obtain rfl := Option.some.inj ht
        rw [hde] at hv
        cases hv
    · exfalso
      rcases Nat.eq_zero_or_pos prev.flowLevel with hz | hz
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel,hfl]; exact hz)
        omega
      · exact (nodeLast_of_flowClose hf (by rw [adOf_flowLevel,hfl]; exact hz) h0).not_propLast hpl
    · exact (TPendingNode.not_propLast_dispatchBlock hi.2 hpl).elim
    · by_cases hpr : c = '&' ∨ c = '!'
      · have hfc := dispatchContent_preserves_flowLevel _ _ _ hc.2.2
        have hprev : prev.flowLevel = 0 := by rw [← hfl,← adOf_flowLevel q]; exact hfc.symm.trans h0
        exact ⟨prev,q,c,path,hprev,hq,hok,hc,hpr⟩
      · exact ((nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))).not_propLast hpl).elim

open L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.FlowAdjacency in
lemma property_last_on_line {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hdp : sc.directivesPresent = false) (hpl : PropLast sc) :
    lastTokenIsNodePropertyOnLine sc.tokens sc.line = true := by
  obtain ⟨prev,p,c,_,_,hp,_,hc,hcr⟩ := property_step_of_prefix path h0 hdp hpl
  obtain ⟨tok,ht,hpush⟩ := dispatchContent_tokens_push_prop hc.2.2 hcr
  have hph : tok ≠ .placeholder := by intro h; rw [h] at ht; cases ht
  have hl : sc.line = (adOf p).line := by
    have hpeek : (adOf p).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hp
    rcases hcr with rfl | rfl
    · exact (dispatchContent_anchor_line_nic hpeek hc.2.2).1
    · exact (dispatchContent_tag_line_nic hpeek hc.2.2).1
  rw [hpush]
  exact lastTokenIsNodePropertyOnLine_of_last (lastRealToken_push hph) ht hl.symm

lemma alias_guard_not_property_line {p q : ScannerState}
    (h : scanNextToken_dispatchContent p '*' = .ok q) : lastTokenIsNodePropertyOnLine p.tokens p.line = false := by
  have he := lastTokenIsNodeProperty_false_of_dispatch h
  unfold lastTokenIsNodeProperty at he
  simp at he
  exact he.2

lemma preprocess_armed_later {s p : ScannerState} {c : Char}
    (h : scanNextToken_preprocess s = .ok (some (p,c))) (hf : s.inFlow = false)
    (hline : s.line < p.line) : p.simpleKeyAllowed = true := by
  obtain ⟨u,w,hw,hu,hcases⟩ := preprocess_save_elim h
  have hwu : u.line = w.line := by rcases hcases with rfl | rfl <;> first | rfl | exact unwindIndents_preserves_line _ _
  have hwp : w.line = p.line := by rw [hu,closeStaleExplicitKey_line,L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line,hwu]
  have hwa := skipToContent_allowed_of_line_ne hw hf (by omega : w.line ≠ s.line)
  rw [hu,closeStaleExplicitKey_simpleKeyAllowed,saveSimpleKey_allowed]
  rcases hcases with rfl | rfl
  · exact hwa
  · rw [unwindIndents_preserves_simpleKeyAllowed]; exact hwa

/-- An actual successful alias whose validator sees a colon must resolve
its saved key, if no explicit key owns its line. Unlike the dangling-body
lemma, this uses the validator's exact colon rather than a dangling premise. -/
lemma verified_colon_resolves {input : String} {q : ScannerState} {raw : Array PT}
    (path : ScanPrefix input q) (hraw : scan input = .ok raw)
    (hf : q.flowLevel = 0) (hn : NodeLast q) (hnic : q.needIndentCheck = false)
    (ha : q.simpleKeyAllowed = false) (hk : q.simpleKey.possible = true)
    (hoff : q.simpleKey.pos.offset < q.offset) (hmark : NoMarkAt q q.simpleKey.pos.line)
    (hc : (skipTrailingSpaces q (q.inputEnd - q.offset + 1)).peek? = some ':') :
    raw[q.simpleKey.tokenIndex+1]!.val = .key := by
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix path hraw
  cases fuel with
  | zero => simp [scanLoop] at hscan
  | succ n =>
    cases hstep : scanNextToken q with
    | error e => simp [scanLoop,hstep] at hscan
    | ok o =>
      cases o with
      | none => exact (colon_no_eof hnic hc hstep).elim
      | some r =>
        have hscan' : scanLoop r n = .ok raw := by simpa [scanLoop,hstep] using hscan
        let p := closeStaleExplicitKey (saveSimpleKey (skipWhitespace q))
        have hpre : scanNextToken_preprocess q = .ok (some (p,':')) := colon_preprocess hnic hc
        have hpa : p.simpleKeyAllowed = false := by
          unfold p
          rw [closeStaleExplicitKey_simpleKeyAllowed,saveSimpleKey_allowed,skipWhitespace_preserves_simpleKeyAllowed,ha]
        have hsk : p.simpleKey = q.simpleKey := by
          unfold p
          rw [closeStaleExplicitKey_simpleKey]
          unfold saveSimpleKey
          have he := skipWhitespace_preserves_simpleKeyAllowed q
          rw [ha] at he
          split <;> simp [he,skipWhitespace_preserves_simpleKey]
        obtain ⟨_,hval,hind,htok⟩ := unarmed_node_colon_actual path hpre hstep hf hn hpa
        have hpf : p.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hpre,hf]; rfl
        have hpm := ready_no_mark_explicit path hpre hpf hmark
        have hadsk : (adOf p).simpleKey = q.simpleKey := by unfold adOf; split <;> exact hsk
        have hadek : (adOf p).explicitKeyLine = p.explicitKeyLine := by unfold adOf; split <;> rfl
        have hado : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
        have hadtok : (adOf p).tokens = q.tokens := by unfold adOf; split <;> exact htok
        have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hpf
        have hposs : (adOf p).simpleKey.possible = true := by rwa [hadsk]
        have ho : (adOf p).simpleKey.pos.offset < (adOf p).offset := by
          rw [hadsk,hado]; have := preprocess_offset_ge q p ':' hpre; omega
        have hm : (adOf p).explicitKeyLine ≠ some (adOf p).simpleKey.pos.line := by rwa [hadek,hadsk]
        have hclear := no_mark_clear_keeps hposs ho hm
        have hbound := ((AllBlockTop.fn_inv_of_prefix path).2.2.1 hk).2.1
        have hb : (adOf p).simpleKey.tokenIndex+1 < (adOf p).tokens.size := by rwa [hadsk,hadtok]
        have hresolved := resolved_key_token hval hadf hclear hb
        rw [hadsk] at hresolved
        have hrpath : ScanPrefix input r := .step path hstep
        obtain ⟨end_,E,hpath,hnstep,hsuffix,hE⟩ := scanLoop_end _ _ _ hrpath hscan'
        have hprefix' : end_.tokens.toList <+: raw.toList := ⟨E,hsuffix.symm⟩
        have htail : Tail r end_ := by
          rcases prefix_comparable hrpath hpath with he | he
          · exact he.tail
          · cases he with
            | refl => exact .refl
            | cons he _ => rw [hnstep] at he; cases he
        have he := exact_trans (tail_exact hrpath htail).2 (prefix_exact hprefix')
        let i := q.simpleKey.tokenIndex+1
        have hi : i < r.tokens.size := by
          by_cases hh : i < r.tokens.size
          · exact hh
          · rw [Array.getElem?_eq_none (by omega : r.tokens.size ≤ q.simpleKey.tokenIndex+1)] at hresolved
            cases hresolved
        have hir : i < raw.size := by obtain ⟨hsize,_⟩ := he; omega
        have hv : r.tokens[i].val = .key := by
          change r.tokens[i]? = _ at hresolved
          rw [Array.getElem?_eq_getElem hi] at hresolved
          rw [Option.some.inj hresolved]
        change raw[i]!.val = .key
        rw [getElem!_pos raw i hir]
        rcases he.2 i hi with hsame | ⟨hph,_⟩
        · rw [hsame]; exact hv
        · rw [hv] at hph; cases hph

/-- A genuine property/alias adjacency in the final raw stream would
have to retain both new reservation slots as placeholders. The same-line
guard, later-line save and actual resolving colon exclude this. -/
lemma raw_no_prop_alias {input : String} {raw : Array PT}
    (hraw : scan input = .ok raw) {j k : Nat} (hj : j < raw.size) (hk : k < raw.size)
    (hgap : Gap raw j k) (hp : raw[j].val.isNodeProperty = true)
    (ha : isAlias raw[k].val = true) (hf : flowNesting raw (k+1) = 0) : False := by
  obtain ⟨end_,⟨s,p,q,path,step,hpre,hdis,hsize,hget,htail⟩,_,hpref,_⟩ :=
    raw_alias_origin hraw (Array.getElem?_eq_getElem hk) ha
  have hqpath : ScanPrefix input q := .step path step
  have hdepth := depth_trans (tail_depth hqpath htail).2 (prefix_depth hpref)
  have hflow : q.flowLevel = 0 := by
    have he := (AllBlockTop.fn_inv_of_prefix hqpath).2.1
    unfold FlowNestingInv at he
    rw [←hsize,←depth_kept hdepth (k+1) (by omega),hf] at he
    exact he.symm
  have hqin : q.inFlow = false := by simp [ScannerState.inFlow,hflow]
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  obtain ⟨t,ht,_⟩ := dispatchContent_pushPlain (adOf p) '*' q hdis
  have hsz := congrArg List.length ht
  simp [vals,toks,hadtok] at hsz
  have hkP : k = p.tokens.size := by omega
  have hc := alias_dispatch_colon hdis (alias_prev_reader path hpre step htail hpref hj hkP hgap hp) hqin
  have hflP : p.flowLevel = 0 := by
    have he := dispatchContent_preserves_flowLevel _ _ _ hdis
    have had : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
    rw [had,hflow] at he; exact he.symm
  have hpf : p.inFlow = false := by simp [ScannerState.inFlow,hflP]
  have hslev : s.flowLevel = 0 := by rwa [←L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hpre]
  have hsf : s.inFlow = false := by simp [ScannerState.inFlow,hslev]
  have hd := star_step_directives_false hpre step
  obtain ⟨hjs,hpl,hprevS,hprevP⟩ := property_prev_exact path hpre step htail hpref hj hkP hgap hp hd
  have hds : s.directivesPresent = false := by rwa [←preprocess_preserves_directivesPresent s p '*' hpre]
  have hlineS := property_last_on_line path hslev hds hpl
  have hlineP := alias_guard_not_property_line hdis
  unfold lastTokenIsNodePropertyOnLine at hlineS hlineP
  simp only [hprevS,hp,Bool.true_and] at hlineS
  simp only [hprevP,hp,Bool.true_and] at hlineP
  have hPL : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  rw [hPL] at hlineP
  have hline : s.line < p.line := by
    have hge := preprocess_line_ge hpre
    have hsames : raw[j].pos.line = s.line := eq_of_beq hlineS
    have hneq : raw[j].pos.line ≠ p.line := by simpa using hlineP
    omega
  have hpa := preprocess_armed_later hpre hsf hline
  obtain ⟨E,hT,hE,hposs,hidx,hpos⟩ := fresh_block_slots hpre hpf hpa
  have hlen := congrArg List.length hT
  simp at hlen
  have hgapidx : j < p.simpleKey.tokenIndex+1 ∧ p.simpleKey.tokenIndex+1 < k := by omega
  have hkey := dispatchContent_alias_simpleKey hdis
  have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  rw [hadsk] at hkey
  have hmark : NoMarkAt q p.line := (no_future_mark path hline).transport (step_no_block_key_marks path step hpre (by intro _; decide))
  have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false hsf hpre
  have hadnic : (adOf p).needIndentCheck = false := by unfold adOf; split <;> exact hnic
  have hqnic := dispatchContent_needIndentCheck_false hdis (by decide) (by decide) (by decide) (by decide) hadnic
  have hki : k < q.tokens.size := by omega
  have hcomp : q.tokens[k].val.completesFlowValue = true := by
    rw [Array.getElem?_eq_getElem hki] at hget
    rw [Option.some.inj hget]
    cases hv : raw[k].val <;> simp_all [isAlias,YamlToken.completesFlowValue]
  have hnode := atom_last_node hki hcomp hsize
  have hqo : q.simpleKey.pos.offset < q.offset := (scanBundle_of_prefix hqpath).kbc.1 (by rwa [hkey.1])
  have hqmark : NoMarkAt q q.simpleKey.pos.line := by rw [hkey.1,hpos]; exact hmark
  have hqposs : q.simpleKey.possible = true := by rwa [hkey.1]
  have hkeyFinal := verified_colon_resolves hqpath hraw hflow hnode hqnic hkey.2 hqposs hqo hqmark hc
  rw [hkey.1] at hkeyFinal
  have hph := hgap.2 (p.simpleKey.tokenIndex+1) hgapidx.1 hgapidx.2
  rw [hkeyFinal] at hph; cases hph

lemma filtered_no_prop_alias {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i+1 < ts.size)
    (hf : flowNesting ts i = 0)
    (hp : (ts[i]'(by omega)).val.isNodeProperty = true)
    (ha : isAlias ts[i+1].val = true) : False := by
  have hi0 : i < ts.size := by omega
  have hf1 := prop_preserves_flow hi0 hp
  have hf2 : flowNesting ts (i+2) = 0 := by
    rw [show i+2=i+1+1 by omega]
    have hstep := L4YAML.Tests.Guards.TypedDepthBridge.depth_step (i+1) hi
    rw [hf1,hf] at hstep
    cases ht : ts[i+1].val <;> simp_all [isAlias,depthStep]
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change i < (raw.filter keep).size at hi0
    change i+1 < (raw.filter keep).size at hi
    change (raw.filter keep)[i].val.isNodeProperty = true at hp
    change isAlias (raw.filter keep)[i+1].val = true at ha
    change flowNesting (raw.filter keep) (i+2) = 0 at hf2
    obtain ⟨j,hj⟩ := filter_site raw i hi0
    obtain ⟨k,hk⟩ := filter_site raw (i+1) hi
    have hgap := filter_gap hj hk
    have hpropJ : (raw[j]'hj.1).val.isNodeProperty = true := by
      have he := hj.2.1
      rw [getElem!_pos (raw.filter keep) _ hi0,getElem!_pos raw _ hj.1] at he
      rwa [he] at hp
    have haliasK : isAlias (raw[k]'hk.1).val = true := by
      have he := hk.2.1
      rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hk.1] at he
      rwa [he] at ha
    have hfraw : flowNesting raw (k+1) = 0 := by
      have hstep := L4YAML.Tests.Guards.TypedDepthBridge.depth_step k hk.1
      have hfilt := L4YAML.Tests.Guards.TypedDepthBridge.depth_step (i+1) hi
      rw [hk.2.2.2.2] at hfilt
      have he := hk.2.1
      rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hk.1] at he
      rw [he] at hfilt
      change flowNesting (raw.filter keep) (i+1+1) = _ at hfilt
      rw [hf2] at hfilt
      exact hstep.trans hfilt.symm
    exact raw_no_prop_alias hraw hj.1 hk.1 hgap hpropJ haliasK hfraw
  · cases hs

end L4YAML.Tests.Guards.ActualAliasSeparation
