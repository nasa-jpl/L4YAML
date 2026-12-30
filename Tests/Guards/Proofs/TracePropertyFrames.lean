import Tests.Guards.Proofs.TraceKeyOrigins

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.PropertyOriginFold
namespace L4YAML.Tests.Guards.IndicatorKindClosure
set_option maxHeartbeats 4000000

/-- A pop produces a real block-end; any subsequently reserved key placeholders
cannot turn that token into an open node slot. -/
lemma nodeSlotAwaited_false_of_pop {sc p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hne : p.indents ≠ sc.indents) : nodeSlotAwaited p.tokens = false := by
  obtain ⟨u, sk, hsk, hsave, hcases⟩ := preprocess_save_elim hp
  have his := skipToContent_preserves_indents sc sk hsk
  obtain ⟨ts,t,ht,hv⟩ : ∃ (ts : Array (Positioned YamlToken)) (t : Positioned YamlToken), u.tokens = ts.push t ∧ t.val = .blockEnd := by
    rcases hcases with rfl | rfl
    · exact (hne (by rw [hsave,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents,his])).elim
    · rcases unwindIndents_eq_or_blockEnd sk (sk.col : Int) with h | h
      · exact (hne (by rw [hsave,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]; rw [h,his])).elim
      · exact h
  have htn : t.val ≠ .placeholder := by rw [hv]; decide
  have noSlot {a : Array (Positioned YamlToken)} {i : Nat}
      (hr : prevRealIdx? a a.size = some i) (hv' : a[i]!.val = .blockEnd) : nodeSlotAwaited a = false := by
    unfold nodeSlotAwaited slotHolderIdx?
    rw [hr]
    simp [hv',YamlToken.isNodeProperty,YamlToken.offersNodeSlot]
  rw [hsave,closeStaleExplicitKey_tokens]
  rcases saveSimpleKey_tokens_shape u with hq | ⟨q,hqp,hq⟩
  · rw [hq,ht]
    apply noSlot (i := ts.size)
    · rw [Array.size_push]
      exact prevRealIdx?_push_top htn
    · rw [push_getElem!_top]; exact hv
  · rw [hq]
    apply noSlot (i := ts.size)
    · rw [prevRealIdx?_push_placeholder_top hqp,prevRealIdx?_push_placeholder_top hqp,ht,Array.size_push]
      exact prevRealIdx?_push_top htn
    · have hs : u.tokens.size = ts.size + 1 := by rw [ht,Array.size_push]
      rw [push_getElem!_below _ (by rw [Array.size_push,hs]; omega),
        push_getElem!_below _ (by omega),ht,push_getElem!_top]
      exact hv

/-- The frame stack has exactly the top entry's frame(s), before the outer suffix. -/
lemma frame_top_decomp {p : ScannerState} (hne : levelsOf p ≠ []) :
    ∃ e ks, p.indents.back? = some e ∧ levelsOf p = frameOf p.tokens e ++ ks := by
  have hd : p.indents.toList.drop 1 ≠ [] := fun h => hne (levelsOf_eq_nil_iff.mpr h)
  let e := (p.indents.toList.drop 1).getLast hd
  have hb : p.indents.back? = some e := by
    dsimp [e]
    rw [Array.back?_eq_getElem?, ← Array.getElem?_toList, List.getLast_eq_getElem]
    simp only [List.getElem_drop,List.length_drop,Array.length_toList]
    have hsz : 1 < p.indents.size := by
      apply Classical.byContradiction
      intro h
      exact hd (List.drop_eq_nil_of_le (by simpa using (show p.indents.size ≤ 1 by omega)))
    rw [List.getElem?_eq_getElem (by simp; omega)]
    congr 2; omega
  refine ⟨e,((p.indents.toList.drop 1).dropLast).reverse.flatMap (frameOf p.tokens),hb,?_⟩
  unfold levelsOf
  have h := congrArg (fun xs : List IndentEntry => xs.reverse.flatMap (frameOf p.tokens)) (List.dropLast_concat_getLast hd)
  simpa [e,List.reverse_append] using h.symm

/-- A successful indicator at or left of the top cannot land at a missing kind.
The scanner already provides the dichotomy: an existing kind at that column,
or a dash opening an unpopped map's zero-indented sequence. -/
lemma left_indicator_has_kind {input : String} {sc p t : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?')
    (hle : (p.col : Int) ≤ p.currentIndent) :
    (∃ ks, StayTop p c ks) ∨ SeqAt sc p c := by
  have b := bundle_of_prefix path
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have hfloor := L4YAML.Proofs.ColFloor.preprocessFloor b.cf b.base p c hp hnf
  have heq : p.currentIndent = (p.col : Int) := by omega
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp b.base
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp b.mono
  have hne : levelsOf p ≠ [] := by
    intro h
    have hdrop := levelsOf_eq_nil_iff.mp h
    have hsz : p.indents.size ≤ 1 := by
      have hlen := congrArg List.length hdrop
      simp at hlen; omega
    have hh := hb.currentIndent_of_size_le_one hsz
    omega
  obtain ⟨e,ks,htop,hlev⟩ := frame_top_decomp hne
  have hcol : e.column = (p.col : Int) := by
    have hcur : p.currentIndent = e.column := by simp [ScannerState.currentIndent,htop]
    omega
  have hwidth : e.column.toNat = p.col := by omega
  have hadnf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hadtop : (adOf p).indents.back? = some e := by unfold adOf; split <;> exact htop
  have hadcol : ((adOf p).col : Int) = e.column := by unfold adOf; split <;> exact hcol.symm
  rcases hc with rfl | rfl
  · by_cases hseq : e.isSequence = true
    · left
      refine ⟨ks,.inl ?_⟩
      simpa [frameOf,hseq,FrameLevel.ofEntry,hwidth] using hlev
    · have hseq0 : e.isSequence = false := by simpa using hseq
      by_cases hw : sameIndentSequenceOpen p.tokens e.column = true
      · left
        refine ⟨FrameLevel.map p.col :: ks,.inl ?_⟩
        simpa [frameOf,hseq0,hw,FrameLevel.ofEntry,hwidth] using hlev
      · right
        have hmap : atMappingIndent (adOf p) = true := by
          unfold atMappingIndent
          rw [hadtop]
          simp [hseq0,hadcol]
        have hkeep : sc.currentIndent ≤ p.currentIndent := by
          apply Classical.byContradiction
          intro h
          have hind : p.indents ≠ sc.indents := by
            intro h'
            exact h (by rw [currentIndent_of_indents_eq h']; exact Int.le_refl _)
          have hslot := nodeSlotAwaited_false_of_pop hp hind
          have hslot' : nodeSlotAwaited (adOf p).tokens = false := by unfold adOf; split <;> exact hslot
          have hwalk := dispatchBlockEntry_sameIndentSeq hi.2 hadnf hslot' hmap
          have hwalk' : sameIndentSequenceOpen p.tokens e.column = true := by
            rw [← hadcol]
            have htok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
            rwa [htok] at hwalk
          exact hw hwalk'
        exact ⟨rfl,hkeep,ks,by simpa [frameOf,hseq0,hw,FrameLevel.ofEntry,hwidth] using hlev⟩
  · have hseq := scanKey_top_not_sequence (dispatchBlock_question_scanKey hi.2) hadnf hadtop hadcol
    left
    refine ⟨ks,?_⟩
    by_cases hw : sameIndentSequenceOpen p.tokens e.column = true
    · exact .inr ⟨rfl,by simpa [frameOf,hseq,hw,FrameLevel.ofEntry,hwidth] using hlev⟩
    · exact .inl (by simpa [frameOf,hseq,hw,FrameLevel.ofEntry,hwidth] using hlev)

/-- The missing-kind arm is impossible throughout the actual scanner walk. -/
lemma left_missing_kind_refuted {input : String} {sc p t : ScannerState} {c : Char}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?')
    (hle : (p.col : Int) ≤ p.currentIndent) :
    ¬ ((¬ ∃ ks, StayTop p c ks) ∧ ¬ SeqAt sc p c) := by
  intro h
  exact (left_indicator_has_kind B.2.2.1 B.2.1 hp hi hc hle).elim h.1 h.2

/-- A final property at block depth is the last actual successful tag/anchor
dispatch; no marker, flow close or indicator can counterfeit that origin. -/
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

/-- A dangling property cannot precede a successful block indicator: crossing
a line triggers the dangling check, while staying on its line triggers the
indicator's same-line property refusal. -/
lemma stayProp_indicator_refuted {input : String} {sc p t : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hok : scanNextToken sc = .ok (some t))
    (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?') :
    ¬ StayProp sc := by
  intro h
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
  obtain ⟨sp,hcor⟩ := corr_of_prefix path
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have hnfad : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hcol : sp.col ≠ 0 := by
    intro hz
    have he : sc.col = 0 := hcor.col_eq.symm.trans hz
    obtain ⟨u,q,k,_,hu,hq,_,hcs,_⟩ := property_step_of_prefix path h0 hdp h.1
    have he' := lineStart_of_content hu hq hcs he
    rw [h.2.2.2] at he'
    cases he'
  obtain ⟨_,_,_,hd,_,_,_,_,_⟩ := preprocess_some_ssl_comments_anyCol sc sp p c hcor hp
  rcases hd with ⟨_,_,_,hsave⟩ | ⟨_,hpay,_,_,_⟩
  · exact (h.2.1 ((dangling_none_of_step hok hp (hsave hcol hnf).2.2.1).1)).elim
  · have hr : L4YAML.Proofs.FlowAdjacency.LastTokenReal sc.tokens := by
      obtain ⟨a,ha,hv⟩ := h.1
      obtain ⟨ts,b,hts⟩ := Array.eq_push_of_size_ne_zero (xs := sc.tokens) (by
        intro h; rw [Array.eq_empty_of_size_eq_zero h] at ha; cases ha)
      rw [hts,Array.back?_push] at ha
      obtain rfl := Option.some.inj ha
      rw [hts]
      exact L4YAML.Proofs.FlowAdjacency.lastTokenReal_push (by intro h; rw [h] at hv; cases hv)
    have hf := property_last_on_line path h0 hdp h.1
    have hbad := dispatch_refutes_sameLine h.2.2.1 hr
      (.inr (.inr ⟨hf,by rcases hc with rfl | rfl <;> decide⟩))
      (preprocess_preserves_implicitValueLine _ _ _ hp)
      (preprocess_preserves_docStartLine _ _ _ hp) hnfad hpay hi.2
    exact hbad

lemma openFinished_indicator_refuted {input : String} {sc p t : ScannerState} {c : Char}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?') (hn : ¬ NodeLast sc) :
    ¬ OpenFinished ⟨input.toList,0⟩ sc := by
  rintro ⟨_,_,_,_,_,_,h⟩
  exact h.elim hn (stayProp_indicator_refuted B.2.2.1 B.2.1 B.1 hp hi hc)


open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.CursorReplay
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


/-- A property cannot be followed by a block indicator across whitespace on its
own line. Uses the actual last-token position and the scanner's refusal. -/
lemma same_line_property_indicator_refuted {input : String} {sc p t : ScannerState} {c : Char}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?') (hpl : PropLast sc)
    {a z : SurfPos} (ha : ScannerSurfCorr sc a) (hz : ScannerSurfCorr p z)
    (hw : GStar SSWhite a z) : False := by
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
  have hline := white_line_eq ha hz (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hw
  obtain ⟨prev,q,k,path,h0,hq,hok,hcs,hkind⟩ :=
    property_step_of_prefix B.2.2.1 B.2.1 hdp hpl
  have hcf := (bundle_of_prefix B.2.2.1).cf
  have hnic : sc.needIndentCheck = false := by
    have hnfq : q.inFlow = false := by
      unfold ScannerState.inFlow
      rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
    have hnicq := preprocess_nic_false_of_noflow prev q k hq hnfq
    have hpk : (adOf q).peek? = some k := by rw [adOf_peek]; exact preprocess_some_peek hq
    have he := (dispatchContent_prop_flags hpk hcs.2.2 hkind).1
    rw [he]
    unfold adOf; split <;> exact hnicq
  have hind := (preprocess_of_line_eq hp hline).1 (hcf.floor hnic)
  have hreal := lastReal_of_step hok hdp
  have hlast : lastRealToken? p.tokens = lastRealToken? sc.tokens := by
    rcases preprocess_tokens_of_indents_eq hp hind with he | ⟨q,hq,he⟩
    · rw [he]
    · rw [he]
      exact L4YAML.Proofs.PropsRunLineCoupling.lastRealToken_push_two_ph_of_real hq hq hreal
  have hnfp : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp,B.2.1]; rfl
  have hnfad : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnfp
  have bad := (dispatchBlock_ok_sameLine_false hi.2 hnfad).2.2 (by rcases hc with rfl | rfl <;> decide)
  have same : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line = true := by
    have h := property_last_on_line B.2.2.1 B.2.1 hdp hpl
    unfold adOf
    split <;> change lastTokenIsNodePropertyOnLine p.tokens p.line = true
    all_goals
      unfold lastTokenIsNodePropertyOnLine at h ⊢
      rw [hlast,hline]
      exact h
  rw [same] at bad
  cases bad

/-- The entire right owed arm is a non-property intermediate park on its own
line. Finished nodes and property runs cannot be responsible for it. -/
lemma right_indicator_residue_not_property {input : String} {sc p t : ScannerState} {c : Char}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?') (hn : ¬ NodeLast sc)
    (R : IndicatorOpenResidue ⟨input.toList,0⟩ sc p c) :
    (¬ PropLast sc) ∧ ¬ OpenFinished ⟨input.toList,0⟩ sc := by
  have hfin := openFinished_indicator_refuted B hp hi hc hn
  refine ⟨?_,hfin⟩
  intro hpl
  obtain ⟨_,_,_,a,z,ha,hz,hw,_⟩ := R.resolve_left hfin
  exact same_line_property_indicator_refuted B hp hi hc hpl ha hz hw


/-- At an open block level, a state that ends neither a node nor a property
must end an actual block indicator. The seed, markers and directives are
excluded by the actual stack and directive facts, not by a corpus. -/
lemma last_block_indicator_at_open_level {input : String} {sc : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hdp : sc.directivesPresent = false) (htop : 0 ≤ sc.currentIndent)
    (hn : ¬ NodeLast sc) (hpr : ¬ PropLast sc) :
    ∃ tok, sc.tokens.back? = some tok ∧ (tok.val = .blockEntry ∨ tok.val = .key ∨ tok.val = .value) := by
  cases path with
  | seed =>
    exfalso
    unfold scanSeed at htop
    split at htop
    · simp only [ScannerState.consumeBOM,ScannerState.advance] at htop
      repeat' split at htop
      all_goals simp [ScannerState.currentIndent,ScannerState.emit,ScannerState.mk'] at htop
    · simp [ScannerState.currentIndent,ScannerState.emit,ScannerState.mk'] at htop
  | @step prev sc path hok =>
    obtain ⟨q,c,hq,hk⟩ := step_kind hok
    have hfl := preprocess_preserves_flowLevel _ _ _ hq
    rcases hk with ⟨_,_,_,hd⟩ | hm | ⟨_,hf⟩ | ⟨_,hi⟩ | ⟨_,_,hcs⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
      cases hdp
    · exfalso
      have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hq (base_of_prefix path)
      rcases hm with ⟨_,rfl⟩ | ⟨_,he⟩
      · have := L4YAML.Proofs.ColFloor.scanDocumentStart_currentIndent_neg hb
        omega
      · have := L4YAML.Proofs.ColFloor.scanDocumentEnd_currentIndent_neg he hb
        omega
    · exfalso
      rcases Nat.eq_zero_or_pos prev.flowLevel with hz | hz
      · have := flow_dispatch_open hf (by rw [adOf_flowLevel,hfl]; exact hz)
        omega
      · exact hn (nodeLast_of_flowClose hf (by rw [adOf_flowLevel,hfl]; exact hz) h0)
    · rcases hi.char with rfl | rfl | rfl
      · have ht := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ (dispatchBlock_dash_scanBlockEntry hi.2)
        obtain ⟨t,hb,hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .blockEntry := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t,hb,.inl hv⟩
      · have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ (dispatchBlock_question_scanKey hi.2)
        obtain ⟨t,hb,hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .key := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t,hb,.inr (.inl hv)⟩
      · have ht := TPendingNode.scanValue_tokens _ _ (dispatchBlock_colon_scanValue hi.2)
        obtain ⟨t,hb,hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .value := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t,hb,.inr (.inr hv)⟩
    · by_cases h : c = '&' ∨ c = '!'
      · exact (hpr (propLast_of_prop hcs.2.2 h)).elim
      · exact (hn (nodeLast_of_content hcs.2.2 (fun he => h (.inl he)) (fun he => h (.inr he)))).elim

/-- The entire RIGHT indicator residual was a stale overapproximation.
An accepted same-line non-property park at an open level has an indicator
last. If it is not EntryLast, it can only be an implicit colon on this same
line. The scanner forbids both block indicators there. -/
lemma right_indicator_residue_refuted {input : String} {sc p t : ScannerState} {c : Char}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?') (hn : ¬ NodeLast sc) :
    ¬ IndicatorOpenResidue ⟨input.toList,0⟩ sc p c := by
  intro R
  obtain ⟨hpr,hfin⟩ := right_indicator_residue_not_property B hp hi hc hn R
  obtain ⟨_,he,hmin,a,z,ha,hz,hw,_⟩ := R.resolve_left hfin
  have htop : 0 ≤ sc.currentIndent := by
    have h := hmin.resolve_right hpr
    unfold minContentIndentOf at h
    omega
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
  obtain ⟨tok,ht,hval⟩ := last_block_indicator_at_open_level B.2.2.1 B.2.1 hdp htop hn hpr
  obtain hv | hv | hv := hval
  · exact he ⟨tok,ht,.inl hv⟩
  · exact he ⟨tok,ht,.inr (.inl hv)⟩
  · have hivl : sc.implicitValueLine = some sc.line := by
      apply Classical.byContradiction
      intro h
      exact he ⟨tok,ht,.inr (.inr ⟨hv,h⟩)⟩
    have hline := white_line_eq ha hz (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hw
    have hnf : (adOf p).inFlow = false := by
      have h : p.inFlow = false := by
        unfold ScannerState.inFlow
        rw [preprocess_preserves_flowLevel _ _ _ hp,B.2.1]; rfl
      unfold adOf; split <;> exact h
    have hbad := (dispatchBlock_ok_sameLine_false hi.2 hnf).1
    have hpivl := preprocess_preserves_implicitValueLine _ _ _ hp
    unfold adOf at hbad
    split at hbad <;> change (p.implicitValueLine == some p.line) = false at hbad
    all_goals
      rw [hpivl,hivl,hline] at hbad
      simp at hbad


/-- Every successful block indicator off a non-node, non-property state is
already covered by native producers. This pays all its owed arms. -/
lemma indicator_nonproperty_owed_false {input : String} {sc p t : ScannerState} {c : Char}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?')
    (hn : ¬ NodeLast sc) (hpr : ¬ PropLast sc) :
    ¬ IndicatorOwed ⟨input.toList,0⟩ sc p c := by
  rintro (⟨_,hr⟩ | ⟨hle, hbad | hstay | ⟨hseq,hres⟩⟩)
  · exact right_indicator_residue_refuted B hp hi hc hn hr
  · exact left_missing_kind_refuted B hp hi hc hle hbad
  · exact left_indicator_no_stay B.2.2.1 B.2.1 hp hi (hc.elim Or.inl (fun h => .inr (.inl h))) hle hstay.2
  · have h := hseq.1
    subst c
    exact hpr (seqAtResidue_only_prop B hp hi hle hn hres)

/-- Therefore this class really produces the next native frame state, with no
false refutation-only hypothesis. -/
lemma indicator_nonproperty_frames {input : String} {sc p t : ScannerState} {c : Char}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?')
    (hn : ¬ NodeLast sc) (hpr : ¬ PropLast sc) :
    TFrames0 ⟨input.toList,0⟩ t :=
  ((indicator_of_frames0 B.2.2.2.2.1 B.2.1 hp hi hc (dangling_none_of_step B.1 hp)).resolve_right
    (indicator_nonproperty_owed_false B hp hi hc hn hpr)).back_step
    B.2.2.2.2.1 B.1 hp (hi.not_boundary hp)


/-- A new same-indent sequence owes a genuine offered slot, and preprocessing
cannot have popped any level: a pop leaves a block-end, never a node offer. -/
lemma seqAt_has_live_slot {input : String} {sc p t : ScannerState}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') {ks : List FrameLevel}
    (hlev : levelsOf p = FrameLevel.map p.col :: ks) :
    nodeSlotAwaited p.tokens = true ∧ p.indents = sc.indents := by
  have b := bundle_of_prefix path
  have hbase := L4YAML.Proofs.IndentStackBase.preprocess_base hp b.base
  have hmono := L4YAML.Proofs.IndentStackMono.preprocess_mono hp b.mono
  have heq := levelsOf_head_width hbase hmono hlev
  obtain ⟨e,_,hback,hhead⟩ := levelsOf_head hlev
  have hcur : p.currentIndent = e.column := by simp [ScannerState.currentIndent,hback]
  have hcol : e.column = (p.col : Int) := by
    simp at heq
    omega
  have hseq : e.isSequence = false := by
    by_cases h : e.isSequence = true
    · exfalso
      simp [frameOf,h,FrameLevel.ofEntry] at hhead
    · simpa using h
  have hw : sameIndentSequenceOpen p.tokens (p.col : Int) ≠ true := by
    intro h
    have h' : sameIndentSequenceOpen p.tokens p.currentIndent = true := by
      rw [hcur,hcol]
      exact h
    have hh := levelsOf_head_seq hlev h'
    cases hh
  have hnf : (adOf p).inFlow = false := by
    have h : p.inFlow = false := by
      unfold ScannerState.inFlow
      rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
    unfold adOf; split <;> exact h
  have hmap : atMappingIndent (adOf p) = true := by
    have hadback : (adOf p).indents.back? = some e := by unfold adOf; split <;> exact hback
    have hadcol : (adOf p).col = p.col := by unfold adOf; split <;> rfl
    unfold atMappingIndent
    rw [hadback,hadcol]
    simp [hseq,hcol]
  have hslot : nodeSlotAwaited p.tokens = true := by
    cases hs : nodeSlotAwaited p.tokens with
    | true => rfl
    | false =>
      exfalso
      have hs' : nodeSlotAwaited (adOf p).tokens = false := by unfold adOf; split <;> exact hs
      have hw' := dispatchBlockEntry_sameIndentSeq hi.2 hnf hs' hmap
      have hw'' : sameIndentSequenceOpen p.tokens (p.col : Int) = true := by
        unfold adOf at hw'
        split at hw' <;> exact hw'
      exact hw hw''
  refine ⟨hslot,?_⟩
  apply Classical.byContradiction
  intro h
  rw [nodeSlotAwaited_false_of_pop hp h] at hslot
  cases hslot

/-- The final property run ahead of a successful indicator is non-dangling;
its first property cannot stand at any open level, and the slot face is real. -/
lemma seqAt_property_clear {input : String} {sc p t : ScannerState}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hseq : SeqAt sc p '-') (hpl : PropLast sc) :
    danglingNodePos? sc = none ∧ p.indents = sc.indents ∧
      (sc.indents.any fun e => e.column ==
        (sc.tokens[propsRunStart sc.tokens sc.tokens.size]!.pos.col : Int)) = false ∧ SlotFace sc.tokens := by
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
  obtain ⟨prev,q,c,path,h0,hq,hok,hcs,hc⟩ := property_step_of_prefix B.2.2.1 B.2.1 hdp hpl
  have hnfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
  have hnicq := preprocess_nic_false_of_noflow prev q c hq hnfq
  have hpeek : (adOf q).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hq
  obtain ⟨h_nic,h_ska⟩ := dispatchContent_prop_flags hpeek hcs.2.2 hc
  have hnic : sc.needIndentCheck = false := by
    rw [h_nic]
    unfold adOf; split <;> exact hnicq
  have hnd : danglingNodePos? sc = none := by
    apply Classical.byContradiction
    intro hn
    exact stayProp_indicator_refuted B.2.2.1 B.2.1 B.1 hp hi (.inl rfl) ⟨hpl,hn,hnic,h_ska⟩
  obtain ⟨_,_,ks,hlev⟩ := hseq
  have ⟨_,hind⟩ := seqAt_has_live_slot B.2.2.1 B.2.1 hp hi hlev
  have hnonempty : levelsOf p ≠ [] := by rw [hlev]; simp
  have hsz : ¬ sc.indents.size ≤ 1 := by
    intro h
    exact hnonempty (levelsOf_nil_of_top
      (L4YAML.Proofs.IndentStackBase.preprocess_base hp (bundle_of_prefix B.2.2.1).base)
      (L4YAML.Proofs.IndentStackMono.preprocess_mono hp (bundle_of_prefix B.2.2.1).mono)
      (.inr (by rw [hind]; exact h)))
  obtain ⟨i,hr,hprop⟩ := hpl.top (lastReal_of_prefix B.2.2.1 hdp)
  have hnf : sc.inFlow = false := by unfold ScannerState.inFlow; rw [B.2.1]; rfl
  exact ⟨hnd,hind,runStart_off_stack_of_dangling_none hnf hr hprop hnd,
    (slotGate_of_prefix B.2.2.1 B.2.1 hdp hnd).resolve_left hsz⟩


/-- Both left refusal arms are now paid, and all that remains on the
indicator side is a right-hand open residue or a property run not yet
recognized by the carried origin. -/
def IndicatorFrontierTwo (input : String) : Prop :=
  ∀ s t p c, BaseStep input s t → t.flowLevel = 0 →
    scanNextToken_preprocess s = .ok (some (p,c)) → BlockGate p c → IndicatorStep p t c →
    c = '-' ∨ c = '?' → ¬ NodeLast s →
    ((p.currentIndent < (p.col : Int) ∧ IndicatorOpenResidue ⟨input.toList,0⟩ s p c) ∨
      ((p.col : Int) ≤ p.currentIndent ∧ SeqAt s p c ∧ PropLast s ∧ ¬ PropertyOrigin input s)) →
    TFrames0 ⟨input.toList,0⟩ t

lemma indicator_frontier_iff_two (input : String) :
    IndicatorFrontierOrigin input ↔ IndicatorFrontierTwo input := by
  constructor
  · intro h s t p c B hz hp hg hi hc hn hr
    exact h s t p c B hz hp hg hi hc hn (hr.elim Or.inl (fun h => .inr (.inr h)))
  · intro h s t p c B hz hp hg hi hc hn hr
    rcases hr with hright | ⟨hle,hbad,hno⟩ | hprop
    · exact h s t p c B hz hp hg hi hc hn (.inl hright)
    · exact (left_missing_kind_refuted B hp hi hc hle ⟨hbad,hno⟩).elim
    · exact h s t p c B hz hp hg hi hc hn (.inr hprop)

/-- The sole remaining indicator family: a zero-indented sequence behind a
property whose origin the carried route has not yet recognized. -/
def IndicatorFrontierProperty (input : String) : Prop :=
  ∀ s t p c, BaseStep input s t → t.flowLevel = 0 →
    scanNextToken_preprocess s = .ok (some (p,c)) → BlockGate p c → IndicatorStep p t c →
    c = '-' ∨ c = '?' → ¬ NodeLast s →
    ((p.col : Int) ≤ p.currentIndent ∧ SeqAt s p c ∧ PropLast s ∧ ¬ PropertyOrigin input s) →
    TFrames0 ⟨input.toList,0⟩ t

lemma indicator_frontier_iff_property (input : String) :
    IndicatorFrontierOrigin input ↔ IndicatorFrontierProperty input := by
  rw [indicator_frontier_iff_two]
  constructor
  · intro h s t p c B hz hp hg hi hc hn hr
    exact h s t p c B hz hp hg hi hc hn (.inr hr)
  · intro h s t p c B hz hp hg hi hc hn hr
    rcases hr with ⟨_,hR⟩ | hR
    · exact (right_indicator_residue_refuted B hp hi hc hn hR).elim
    · exact h s t p c B hz hp hg hi hc hn hR

end L4YAML.Tests.Guards.IndicatorKindClosure
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Tests.Guards.PropertyOriginFold
open L4YAML.Tests.Guards.IndicatorKindClosure
namespace L4YAML.Tests.Guards.PropertySingleOrigin
set_option maxHeartbeats 4000000

/-- The actual property's run consists of one property iff the scanner's
uncapped physical last index is also its property-run start. -/
def SinglePropertyTail (s : ScannerState) : Prop :=
  propsRunStart s.tokens s.tokens.size = s.tokens.size - 1

/-- A new property at an open map column cannot be the sole property of a
nondangling run. The scanner's own run-start check supplies the strict floor. -/
lemma single_property_origin_of_clear {input : String} {sc : ScannerState} {n : Nat} {ks : List FrameLevel}
    (pathsc : ScanPrefix input sc) (h0sc : sc.flowLevel = 0) (hdp : sc.directivesPresent = false)
    (hlevsc : levelsOf sc = FrameLevel.map n :: ks)
    (hnd : danglingNodePos? sc = none) (hface : SlotFace sc.tokens)
    (hpl : PropLast sc) (hsingle : SinglePropertyTail sc) :
    PropertyOrigin input sc := by
  have hnfsc : sc.inFlow = false := by unfold ScannerState.inFlow; rw [h0sc]; rfl
  obtain ⟨i,hr,hprop⟩ := hpl.top (lastReal_of_prefix pathsc hdp)
  have hstart := runStart_off_stack_of_dangling_none hnfsc hr hprop hnd
  obtain ⟨prev,q,c,path,h0,hq,hok,hcs,hc⟩ := property_step_of_prefix pathsc h0sc hdp hpl
  obtain ⟨tok,htok,hpush⟩ := dispatchContent_tokens_push_prop hcs.2.2 hc
  have hadd : (adOf q).indents = q.indents := by unfold adOf; split <;> rfl
  have hadt : (adOf q).tokens = q.tokens := by unfold adOf; split <;> rfl
  have hadcol : (adOf q).col = q.col := by unfold adOf; split <;> rfl
  have hindq : sc.indents = q.indents :=
    (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hcs.2.2).trans hadd
  have hnfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
  have floorq := L4YAML.Proofs.ColFloor.preprocessFloor (bundle_of_prefix path).cf
    (bundle_of_prefix path).base q c hq hnfq
  have hright : q.currentIndent < (q.col : Int) := by
    apply Classical.byContradiction
    intro he
    have heq : q.currentIndent = (q.col : Int) := by omega
    have hon := landing_on_stack_of_floor_eq heq
    rw [hsingle,hpush,Array.size_push,Nat.add_sub_cancel,push_getElem!_top,hindq] at hstart
    change (q.indents.any fun e => e.column == ((adOf q).col : Int)) = false at hstart
    rw [hadcol,hon] at hstart
    cases hstart
  have hkeep : q.indents = prev.indents := by
    rcases preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hcs.not_boundary) hq with h | h
    · exact h
    · omega
  have hlevprev : levelsOf prev = FrameLevel.map n :: ks := by
    rw [← levelsOf_content_of_right hq hcs hright]
    exact hlevsc
  have hprevw := levelsOf_head_width (bundle_of_prefix path).base (bundle_of_prefix path).mono hlevprev
  have hprevtop : 0 ≤ prev.currentIndent := by simp at hprevw; omega
  have hslot : OfferPred q.tokens := by
    have hsz : 0 < sc.tokens.size := by rw [hpush,Array.size_push]; omega
    rcases hface with he | ⟨j,hj,ho⟩
    · rw [hsingle] at he; omega
    · rw [hsingle,hpush,Array.size_push,Nat.add_sub_cancel] at hj
      rw [prevRealIdx?_push _ (Nat.le_refl _),hadt] at hj
      have hjlt := prevRealIdx?_lt hj
      rw [hpush,push_getElem!_below _ (by rw [hadt]; exact hjlt),hadt] at ho
      exact ⟨j,hj,ho⟩
  have hoff : OfferPred prev.tokens := by
    obtain ⟨j,hj,ho⟩ := hslot
    rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
    · rw [he] at hj ho
      exact ⟨j,hj,ho⟩
    · rw [he,prevRealIdx?_push_placeholder_top ha,prevRealIdx?_push_placeholder_top ha] at hj
      have hjlt := prevRealIdx?_lt hj
      rw [he,push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hjlt] at ho
      exact ⟨j,hj,ho⟩
  have hdpPrev : prev.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hq]
    exact hcs.1
  have hreal := lastReal_of_prefix path hdpPrev
  obtain ⟨j,hj,ho⟩ := hoff
  rw [lastTokenReal_prevRealIdx hreal] at hj
  obtain rfl := Option.some.inj hj
  let u := prev.tokens[prev.tokens.size - 1]!
  have hu : prev.tokens.back? = some u := by
    dsimp [u]
    have hsz : prev.tokens.size - 1 < prev.tokens.size := by have := hreal.1; omega
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem hsz]
    exact congrArg some (getElem!_pos prev.tokens _ hsz).symm
  have huv : u.val.offersNodeSlot = true := ho
  have hn : ¬ NodeLast prev := by
    rintro ⟨v,hv,hkind⟩
    rw [hu] at hv; obtain rfl := Option.some.inj hv
    rcases hkind with h | h | h <;> cases hv : u.val <;> simp_all [YamlToken.isNodeBody,YamlToken.offersNodeSlot]
  have hnp : ¬ PropLast prev := by
    rintro ⟨v,hv,hkind⟩
    rw [hu] at hv; obtain rfl := Option.some.inj hv
    exact Bool.noConfusion ((offersNodeSlot_not_isNodeProperty huv).symm.trans hkind)
  obtain ⟨v,hv,hvkind⟩ := last_block_indicator_at_open_level path h0 hdpPrev hprevtop hn hnp
  rw [hu] at hv
  obtain rfl := Option.some.inj hv
  have hwhere := L4YAML.Proofs.StepFacts.behind_of_prefix path
  have hbi : L4YAML.Proofs.StepFacts.blockInd u.val = true := by
    rcases hvkind with h | h | h <;> rw [h] <;> rfl
  have hwd : L4YAML.Proofs.StepFacts.indicator u.val = some 1 := by
    rcases hvkind with h | h | h <;> rw [h] <;> rfl
  have hcol := (hwhere.1 u (by rw [hu]; simp) 1 (by rw [hwd]; simp)).2.2
  have hprevcol : 0 < prev.col := by omega
  have hlast : u.val = .value ∨ u.val = .key := by
    rcases hvkind with h | h | h
    · exfalso
      have ht := (L4YAML.Proofs.StepFacts.atIndent_of_prefix path) h0 u (by rw [hu]; simp) hbi
      have huc : (u.pos.col : Int) = prev.currentIndent := ht.2.2 (by rw [h]; decide)
      have hwalk := walk_of_dash_last hu h rfl
      have hwalk' : sameIndentSequenceOpen prev.tokens prev.currentIndent = true := by
        rw [← huc]; exact hwalk
      have hs := levelsOf_head_seq hlevprev hwalk'
      cases hs
    · exact .inr h
    · exact .inl h
  exact .first path h0 hprevcol hprevtop ⟨u,hu,hlast⟩ hq hok hcs hc hright

lemma single_property_origin {input : String} {sc p t : ScannerState}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hseq : SeqAt sc p '-') (hpl : PropLast sc)
    (hsingle : SinglePropertyTail sc) :
    PropertyOrigin input sc := by
  obtain ⟨hnd,hind,_,hface⟩ := seqAt_property_clear B hp hi hseq hpl
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
  obtain ⟨_,_,ks,hlev⟩ := hseq
  have he := levelsOf_congr hind (fun k => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk hp)
  exact single_property_origin_of_clear B.2.2.1 B.2.1 hdp (he.symm.trans hlev) hnd hface hpl hsingle

end L4YAML.Tests.Guards.PropertySingleOrigin
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Tests.Guards.PropertyOriginFold
open L4YAML.Tests.Guards.IndicatorKindClosure L4YAML.Tests.Guards.PropertySingleOrigin
open L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.CouplingBridge L4YAML.Proofs.KeySlot L4YAML.Proofs.CursorReplay
namespace L4YAML.Tests.Guards.PropertyDoubleOrigin
set_option maxHeartbeats 4000000

/-- Appending any number of placeholder tokens retains the last real index. -/
lemma prevRealIdx_append_ph (a : Array (Positioned YamlToken)) (xs : List (Positioned YamlToken))
    (h : ∀ x ∈ xs, x.val = .placeholder) :
    prevRealIdx? (a.toList ++ xs).toArray (a.toList ++ xs).toArray.size =
      prevRealIdx? a a.size := by
  have e : xs.reverse.reverse = xs := by simp
  rw [← e]
  generalize hz : xs.reverse = rs
  have hh : ∀ x ∈ rs, x.val = .placeholder := by
    rw [← hz]
    intro x hx
    exact h x (by simpa using hx)
  clear h e hz xs
  induction rs with
  | nil => simp
  | cons x rest ih =>
    have he : (a.toList ++ (x :: rest).reverse).toArray =
        (a.toList ++ rest.reverse).toArray.push x := by
      apply Array.ext'
      simp [List.reverse_cons,List.append_assoc]
    rw [he,prevRealIdx?_push_placeholder_top (hh x (by simp))]
    exact ih (fun y hy => hh y (by simp [hy]))

/-- The old two-property proposition entails an actual earlier real property
below its final token. -/
lemma full_prev_property {s : ScannerState} (h : PropFull s) :
    ∃ j, prevRealIdx? s.tokens (s.tokens.size - 1) = some j ∧ s.tokens[j]!.val.isNodeProperty = true := by
  obtain ⟨ts,a,mid,b,ht,ha,hb,hm⟩ := h
  let base := ts.toArray.push a
  let pref := (base.toList ++ mid).toArray
  have he : s.tokens = pref.push b := by
    apply Array.ext'
    simp [pref,base,List.append_assoc,ht]
  have han : a.val ≠ .placeholder := by intro h; rw [h] at ha; cases ha
  have hr : prevRealIdx? pref pref.size = some ts.toArray.size := by
    change prevRealIdx? (base.toList ++ mid).toArray (base.toList ++ mid).toArray.size = _
    rw [prevRealIdx_append_ph base mid hm]
    simpa [base,Array.size_push] using (prevRealIdx?_push_top (ts := ts.toArray) han)
  have hidx := prevRealIdx?_lt hr
  refine ⟨ts.toArray.size,?_,?_⟩
  · rw [he,Array.size_push,Nat.add_sub_cancel,prevRealIdx?_push _ (Nat.le_refl _)]
    exact hr
  · rw [he,push_getElem!_below _ hidx]
    have hbase : ts.toArray.size < base.size := by simp [base]
    have hget : pref[ts.toArray.size]! = a := by
      rw [getElem!_pos pref _ hidx]
      have hsame : pref[ts.toArray.size] = base[ts.toArray.size] := by
        have hl : ts.toArray.size < base.toList.length := by simpa using hbase
        rw [List.getElem_toArray,List.getElem_append_left hl,Array.getElem_toList]
      rw [hsame]
      simp [base]
    rw [hget]; exact ha

/-- A real property with no earlier real property is a singleton run. -/
lemma single_of_no_prev_property {s : ScannerState} (hpl : PropLast s)
    (hreal : L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens)
    (h : ∀ j, prevRealIdx? s.tokens (s.tokens.size - 1) = some j → s.tokens[j]!.val.isNodeProperty = false) :
    SinglePropertyTail s := by
  obtain ⟨i,hi,hprop⟩ := hpl.top hreal
  rw [lastTokenReal_prevRealIdx hreal] at hi
  obtain rfl := Option.some.inj hi
  unfold SinglePropertyTail propsRunStart
  simp only [lastTokenReal_prevRealIdx hreal,hprop,↓reduceIte]
  cases hj : prevRealIdx? s.tokens (s.tokens.size - 1) with
  | none => rfl
  | some j => simp [h j hj]

/-- There is no reachable unrecognized two-property sequence origin. -/
lemma double_property_origin {input : String} {sc p t : ScannerState}
    (B : BaseStep input sc t) (hp : scanNextToken_preprocess sc = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hseq : SeqAt sc p '-') (hpl : PropLast sc)
    (hnot : ¬ SinglePropertyTail sc) : PropertyOrigin input sc := by
  obtain ⟨hnd,hind,_,hface⟩ := seqAt_property_clear B hp hi hseq hpl
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
  obtain ⟨prev,q,c,path,h0,hq,hok,hcs,hc⟩ := property_step_of_prefix B.2.2.1 B.2.1 hdp hpl
  obtain ⟨tok,htok,hpush⟩ := dispatchContent_tokens_push_prop hcs.2.2 hc
  let a : Positioned YamlToken := { pos := (adOf q).currentPos, val := tok }
  have hane : a.val ≠ .placeholder := by intro h; change tok = _ at h; rw [h] at htok; cases htok
  have hadd : (adOf q).indents = q.indents := by unfold adOf; split <;> rfl
  have hadt : (adOf q).tokens = q.tokens := by unfold adOf; split <;> rfl
  have hadf : (adOf q).inFlow = q.inFlow := by unfold adOf; split <;> rfl
  have hindq : sc.indents = q.indents :=
    (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hcs.2.2).trans hadd
  have hnfsc : sc.inFlow = false := by unfold ScannerState.inFlow; rw [B.2.1]; rfl
  have hnfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
  have hnicq := preprocess_nic_false_of_noflow prev q c hq hnfq
  have hnicad : (adOf q).needIndentCheck = false := by unfold adOf; split <;> exact hnicq
  have hpeek : (adOf q).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hq
  have hprevq : ∃ k, prevRealIdx? q.tokens q.tokens.size = some k ∧ q.tokens[k]!.val.isNodeProperty = true := by
    apply Classical.byContradiction
    intro hno
    have h' : ∀ j, prevRealIdx? (adOf q).tokens (adOf q).tokens.size = some j →
        (adOf q).tokens[j]!.val.isNodeProperty = false := by
      intro j hj
      rw [hadt] at hj ⊢
      cases h : q.tokens[j]!.val.isNodeProperty with
      | false => rfl
      | true => exact (hno ⟨j,hj,h⟩).elim
    apply hnot
    unfold SinglePropertyTail
    rw [hpush,Array.size_push,Nat.add_sub_cancel]
    simpa [a,Array.size_push] using (propsRunStart_push_prop_of_nonprop htok hane h')
  obtain ⟨k,hk,hkp⟩ := hprevq
  have hkeep : q.indents = prev.indents := by
    apply Classical.byContradiction
    intro h
    rw [preprocess_pop_pred_nonprop hq h k hk] at hkp
    cases hkp
  have hdpPrev : prev.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hq]
    exact hcs.1
  have hreal := lastReal_of_prefix path hdpPrev
  have hprevraw : prevRealIdx? prev.tokens prev.tokens.size = some k ∧ prev.tokens[k]!.val.isNodeProperty = true := by
    rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
    · rw [he] at hk hkp
      exact ⟨hk,hkp⟩
    · rw [he,prevRealIdx?_push_placeholder_top ha,prevRealIdx?_push_placeholder_top ha] at hk
      have hlt := prevRealIdx?_lt hk
      rw [he,push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hlt] at hkp
      exact ⟨hk,hkp⟩
  have hkpos : k = prev.tokens.size - 1 := by
    rw [lastTokenReal_prevRealIdx hreal] at hprevraw
    exact (Option.some.inj hprevraw.1).symm
  let u := prev.tokens[k]!
  have hu : prev.tokens.back? = some u := by
    have hlt := prevRealIdx?_lt hprevraw.1
    dsimp [u]
    rw [Array.back?_eq_getElem?,← hkpos,Array.getElem?_eq_getElem hlt]
    exact congrArg some (getElem!_pos prev.tokens _ hlt).symm
  have hup : u.val.isNodeProperty = true := hprevraw.2
  have hpPrev : PropLast prev := ⟨u,hu,hup⟩
  have hqget : q.tokens[k]! = u := by
    dsimp [u]
    rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
    · rw [he]
    · have hlt := prevRealIdx?_lt hprevraw.1
      rw [he,push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hlt]
  have hadget : (adOf q).tokens[k]! = u := by rw [hadt,hqget]
  have hkad : prevRealIdx? (adOf q).tokens (adOf q).tokens.size = some k := by rw [hadt]; exact hk
  have hprevOne : ∀ j, prevRealIdx? prev.tokens (prev.tokens.size - 1) = some j →
      prev.tokens[j]!.val.isNodeProperty = false := by
    intro j hj
    cases h : prev.tokens[j]!.val.isNodeProperty with
    | false => rfl
    | true =>
      exfalso
      have hjq : prevRealIdx? q.tokens k = some j := by
        rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
        · rw [he,hkpos]; exact hj
        · rw [he,prevRealIdx?_push k (by rw [Array.size_push]; have := prevRealIdx?_lt hprevraw.1; omega),
            prevRealIdx?_push k (by have := prevRealIdx?_lt hprevraw.1; omega),hkpos]
          exact hj
      have hjget : q.tokens[j]!.val.isNodeProperty = true := by
        rcases preprocess_tokens_of_indents_eq hq hkeep with he | ⟨a,ha,he⟩
        · rw [he]; exact h
        · have hlt := prevRealIdx?_lt hj
          rw [he,push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ (by omega)]
          exact h
      exact (stayProp_of_full hcs.2.2 hnfsc hc
        ⟨k,j,hkad,by rw [hadt]; exact hkp,by rw [hadt]; exact hjq,by rw [hadt]; exact hjget⟩
        hnicad hpeek).1 hnd
  have hsinglePrev := single_of_no_prev_property hpPrev hreal hprevOne
  have hnotFull : ¬ PropFull prev := by
    intro h
    obtain ⟨j,hj,hjp⟩ := full_prev_property h
    rw [hprevOne j hj] at hjp
    cases hjp
  have hkinds : u.val.isAnchorProperty = true ∨ u.val.isTagProperty = true := by
    cases hv : u.val <;> simp_all [YamlToken.isNodeProperty,YamlToken.isAnchorProperty,YamlToken.isTagProperty]
  have hother : (c = '!' ∧ AnchorLast prev) ∨ (c = '&' ∧ TagLast prev) := by
    rcases hc with rfl | rfl
    · rcases hkinds with ha | ht
      · exact ((stayProp_of_dup hcs.2.2 hnfsc
          ⟨k,hkad,.inl ⟨rfl,by rw [hadget]; exact ha⟩⟩ hnicad hpeek).1 hnd).elim
      · exact .inr ⟨rfl,u,hu,ht⟩
    · rcases hkinds with ha | ht
      · exact .inl ⟨rfl,u,hu,ha⟩
      · exact ((stayProp_of_dup hcs.2.2 hnfsc
          ⟨k,hkad,.inr ⟨rfl,by rw [hadget]; exact ht⟩⟩ hnicad hpeek).1 hnd).elim
  have hnfprev : prev.inFlow = false := by unfold ScannerState.inFlow; rw [h0]; rfl
  have hprevnic : prev.needIndentCheck = false := by
    obtain ⟨v,z,kc,_,hv,hz,_,hstep,hch⟩ := property_step_of_prefix path h0 hdpPrev hpPrev
    have hnfz : z.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hz,hv]; rfl
    have hpk : (adOf z).peek? = some kc := by rw [adOf_peek]; exact preprocess_some_peek hz
    rw [(dispatchContent_prop_flags hpk hstep.2.2 hch).1]
    unfold adOf; split <;> exact preprocess_nic_false_of_noflow v z kc hz hnfz
  have hprevska : prev.simpleKeyAllowed = false := by
    obtain ⟨v,z,kc,_,_,hz,_,hstep,hch⟩ := property_step_of_prefix path h0 hdpPrev hpPrev
    have hpk : (adOf z).peek? = some kc := by rw [adOf_peek]; exact preprocess_some_peek hz
    exact (dispatchContent_prop_flags hpk hstep.2.2 hch).2
  have hprevcol : 0 < prev.col := by
    obtain ⟨v,z,kc,_,hv,hz,_,hstep,_⟩ := property_step_of_prefix path h0 hdpPrev hpPrev
    have he := lineStart_of_content hv hz hstep
    by_cases h : prev.col = 0
    · have h' := he h
      rw [hprevska] at h'
      cases h'
    · omega
  obtain ⟨sp,hcor⟩ := corr_of_prefix path
  have hndPrev := propsPark_dangling_of_prop hcor hq hnfprev hnfq
    (by rw [hcor.col_eq]; exact hprevcol) hprevnic hprevska (dangling_check_of_step hok hq)
    ⟨k,hprevraw.1,hprevraw.2⟩ hadt hadd hadf hc hcs.2.2 hnd
  obtain ⟨_,_,ks,hlev⟩ := hseq
  have hlevsc : levelsOf sc = FrameLevel.map p.col :: ks :=
    (levelsOf_congr hind (fun k => L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk hp)).symm.trans hlev
  have hlevprev : levelsOf prev = FrameLevel.map p.col :: ks := by
    have hwalk : ∀ k, sameIndentSequenceOpen sc.tokens k = sameIndentSequenceOpen prev.tokens k := by
      intro k
      rw [ValueTail.content_walk hcs.2.2,hadt,ValueTail.preprocess_walk hq]
    exact (levelsOf_congr (hindq.trans hkeep) hwalk).symm.trans hlevsc
  have hsz : ¬ prev.indents.size ≤ 1 := by
    intro h
    rw [levelsOf_nil_of_top (bundle_of_prefix path).base (bundle_of_prefix path).mono (.inr h)] at hlevprev
    cases hlevprev
  have hfacePrev := (slotGate_of_prefix path h0 hdpPrev hndPrev).resolve_left hsz
  have horigin := single_property_origin_of_clear path h0 hdpPrev hlevprev hndPrev hfacePrev hpPrev hsinglePrev
  have hright : q.currentIndent < (q.col : Int) := by
    have hf := L4YAML.Proofs.ColFloor.preprocessFloor (bundle_of_prefix path).cf (bundle_of_prefix path).base q c hq hnfq
    apply Classical.byContradiction
    intro he
    have heq : q.currentIndent = (q.col : Int) := by omega
    have hon := landing_on_stack_of_floor_eq heq
    have hadcol : (adOf q).col = q.col := by unfold adOf; split <;> rfl
    have hadline : (adOf q).line = q.line := by unfold adOf; split <;> rfl
    have hadon : (adOf q).indents.any (fun e => e.column == ((adOf q).col : Int)) = true := by rw [hadd,hadcol]; exact hon
    -- A crossing into a level is rejected by the scanner; a same-line step
    -- is strictly right because the preceding property's own park was right.
    have hlineU : u.pos.line = prev.line := by
      have h := property_last_on_line path h0 hdpPrev hpPrev
      have hlast : lastRealToken? prev.tokens = some u := by
        rw [lastRealToken_of_real hreal,← hkpos]
      unfold lastTokenIsNodePropertyOnLine at h
      rw [hlast] at h
      simpa [hup] using h
    have hlge := preprocess_line_ge hq
    by_cases hl : prev.line < q.line
    · exact (stayProp_of_crossed hcs.2.2 hc hnfsc ⟨k,hkad,by rw [hadt]; exact hkp,
        by rw [hadget,hadline,hlineU]; exact hl⟩ hadon hnicad hpeek).1 hnd
    · have hle : q.line = prev.line := by omega
      obtain ⟨v,z,kc,vpath,_,hz,_,hstep,hkind⟩ := property_step_of_prefix path h0 hdpPrev hpPrev
      obtain ⟨tok',_,hpush'⟩ := dispatchContent_tokens_push_prop hstep.2.2 hkind
      have huPos : u.pos = (adOf z).currentPos := by
        rw [hpush',Array.back?_push] at hu
        exact congrArg Positioned.pos (Option.some.inj hu).symm
      have hnfz : z.inFlow = false := by
        have hfc := dispatchContent_preserves_flowLevel _ _ _ hstep.2.2
        unfold ScannerState.inFlow
        rw [← adOf_flowLevel z,← hfc,h0]; rfl
      have hfz := L4YAML.Proofs.ColFloor.preprocessFloor (bundle_of_prefix vpath).cf
        (bundle_of_prefix vpath).base z kc hz hnfz
      have hiz : prev.indents = z.indents := by
        rw [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hstep.2.2]
        split <;> rfl
      have hzc : (adOf z).col = z.col := by unfold adOf; split <;> rfl
      have hzl : (adOf z).line = z.line := by unfold adOf; split <;> rfl
      have huc : u.pos.col = z.col := by rw [huPos]; exact hzc
      have hul : u.pos.line = z.line := by rw [huPos]; exact hzl
      have hrun := runStart_off_stack_of_dangling_none hnfprev hprevraw.1 hprevraw.2 hndPrev
      rw [hsinglePrev,← hkpos] at hrun
      change (prev.indents.any fun e => e.column == (u.pos.col : Int)) = false at hrun
      have hzr : z.currentIndent < (z.col : Int) := by
        apply Classical.byContradiction
        intro h
        have he : z.currentIndent = (z.col : Int) := by omega
        have ho := landing_on_stack_of_floor_eq he
        rw [hiz,huc,ho] at hrun
        cases hrun
      have hci := currentIndent_of_indents_eq hkeep
      have hic := currentIndent_of_indents_eq hiz
      have hpkz : (adOf z).peek? = some kc := by rw [adOf_peek]; exact preprocess_some_peek hz
      have hnz : ((adOf z).col == 0 && atDocumentBoundary (adOf z)) = false := by
        by_cases h : (adOf z).col = 0
        · simp [h,hstep.2.1 h]
        · simp [h]
      have hoff := dispatchContent_offset_gt _ _ _ (L4YAML.Proofs.ScalarWalkColFloor.peek_some_lt hpkz) hpkz hnz hstep.2.2
      have hzoff : (adOf z).offset = z.offset := by unfold adOf; split <;> rfl
      rw [hzoff] at hoff
      have hqoff := preprocess_offset_ge prev q c hq
      have hco := cursorInv_of_prefix vpath
      obtain ⟨sz,hcz⟩ := corr_of_prefix vpath
      obtain ⟨sz',hcz'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hcz _ _ hz
      have atz := at_of_corr (preprocess_cur hz hco.1) hcz' ((L4YAML.Proofs.TabIndentBridge.preprocess_input hz).trans hco.2)
      have hcoq := cursorInv_of_prefix path
      obtain ⟨sq',hcq'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ hcor _ _ hq
      have atq := at_of_corr (preprocess_cur hq hcoq.1) hcq' ((L4YAML.Proofs.TabIndentBridge.preprocess_input hq).trans hcoq.2)
      have hbefore := atz.past atq (by omega)
      unfold Past at hbefore
      change z.line < q.line ∨ z.line = q.line ∧ z.col < q.col at hbefore
      omega
  exact .more horigin path h0 hprevcol hq hok hcs hother hnotFull hright

/-- Every successful zero-indented sequence behind a block property has the
scanner-only origin carried by the corrected fold. No acceptance oracle,
token-length bound, or case-search assumption is needed. -/
lemma property_origin_complete {input : String} {s p t : ScannerState}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hseq : SeqAt s p '-') (hpl : PropLast s) :
    PropertyOrigin input s := by
  by_cases h : SinglePropertyTail s
  · exact single_property_origin B hp hi hseq hpl h
  · exact double_property_origin B hp hi hseq hpl h

/-- The last indicator residual is now impossible at every reachable state. -/
lemma indicator_frontier_property_closed (input : String) : IndicatorFrontierProperty input := by
  intro s t p c B hz hp hg hi hc hn hr
  obtain ⟨_,hseq,hpl,hnorigin⟩ := hr
  have hcr := hseq.1
  subst c
  exact (hnorigin (property_origin_complete B hp hi hseq hpl)).elim

lemma indicator_frontier_origin_closed (input : String) : IndicatorFrontierOrigin input :=
  (indicator_frontier_iff_property input).mpr (indicator_frontier_property_closed input)

/-- The owed indicator step always has actual frame evidence under the
carried certificate; the previously false side is replaced, not assumed. -/
lemma indicator_origin_frames {input : String} {s p t : ScannerState} {c : Char}
    (C : OriginCertificate input s) (B : BaseStep input s t) (hz : t.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hg : BlockGate p c)
    (hi : IndicatorStep p t c) (hc : c = '-' ∨ c = '?') (hn : ¬ NodeLast s)
    (ho : IndicatorOwed ⟨input.toList,0⟩ s p c) : TFrames0 ⟨input.toList,0⟩ t :=
  indicator_rest_produce_origin (indicator_frontier_origin_closed input) C B hz hp hg hi hc hn ho

end L4YAML.Tests.Guards.PropertyDoubleOrigin
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.KeySlot L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.IndicatorKindClosure L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.PropertyDoubleOrigin
namespace L4YAML.Tests.Guards.ContentFrontierClosure
set_option maxHeartbeats 4000000

lemma property_flags_of_prefix {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hdp : s.directivesPresent = false) (hpl : PropLast s) :
    s.needIndentCheck = false ∧ s.simpleKeyAllowed = false ∧ s.allowDirectives = false := by
  obtain ⟨prev,q,c,path,h0,hq,_,hcs,hc⟩ := property_step_of_prefix path h0 hdp hpl
  have hnf : q.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
  have hpk : (adOf q).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hq
  obtain ⟨hn,hsk⟩ := dispatchContent_prop_flags hpk hcs.2.2 hc
  have ha : (adOf q).allowDirectives = false := allowDirectives_update_false q
  refine ⟨?_,hsk,(L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ hcs.2.2).trans ha⟩
  rw [hn]
  unfold adOf; split <;> exact preprocess_nic_false_of_noflow prev q c hq hnf

end L4YAML.Tests.Guards.ContentFrontierClosure
end
