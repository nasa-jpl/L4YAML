module
public import L4YAML.Proofs.GrammarEquivalence.FreshWhiteComplete

@[expose] public section
set_option autoImplicit true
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
    · simp [hnf,hz,hbS.1,hbS.2,hpc,bind,Except.bind,pure,Except.pure] at hr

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



end L4YAML.Tests.Guards.FinishedParkGate
