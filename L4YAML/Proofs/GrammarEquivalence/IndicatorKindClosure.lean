module
public import L4YAML.Proofs.GrammarEquivalence.PropertyOriginFold

@[expose] public section
set_option autoImplicit true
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
