module
public import L4YAML.Proofs.GrammarEquivalence.FilteredRootBlockFollower

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.RootBoundaryGuards
open L4YAML.Tests.Guards.CompletedDanglingColon
namespace L4YAML.Tests.Guards.RootAtomNext

lemma node_last_col0_flag {input : String} {s : ScannerState} (path : ScanPrefix input s)
    (hf : s.flowLevel = 0) (hn : NodeLast s) (hcol : s.col = 0) :
    s.simpleKeyAllowed = true := by
  cases path with
  | seed =>
    exfalso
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
  | @step prev s hp hstep =>
    obtain ⟨p,c,hpre,hkind⟩ := step_kind hstep
    have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hpre
    rcases hkind with ⟨rfl,_,_,hd⟩ | hm | ⟨_,hflo⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
    · obtain ⟨sp,hcorr⟩ := corr_of_prefix hp
      obtain ⟨sp_q,hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr prev sp hcorr p '%' hpre
      have hpk := preprocess_peek _ _ _ hpre
      obtain ⟨sp',hcs⟩ := L4YAML.Proofs.StructureCoupling.scanDirective_corr p sp_q hcq
        (by rw [hpk]; decide) s hd
      have hin : s.input = p.input := by
        rw [scanNextToken_input hcorr hstep,L4YAML.Proofs.TabIndentBridge.preprocess_input hpre]
      have hlt : p.offset < p.inputEnd := by
        unfold ScannerState.peek? at hpk
        split at hpk
        · assumption
        · cases hpk
      have hoff := scanDirective_offset_lt p s hlt hd
      have hline := (L4YAML.Proofs.StaleCursorFloor.scanDirective_line_ind hpk hd).1
      have hh : sp_q.chars.head? ≠ some '\uFEFF' := by rw [←peek_eq_head_of_corr hcq,hpk]; decide
      have hpos := col_pos_of_corr hcq hcs hin hoff hline hh
      omega
    · rcases hm with ⟨_,rfl⟩ | ⟨_,hd⟩
      · exact (not_nodeLast_docStart _ hn).elim
      · exfalso
        obtain ⟨t,ht,h⟩ := hn
        obtain ⟨E,de,htk,_,hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens p s hd
        have he : t = de := by
          have h2 : s.tokens.toList.getLast? = some de := by rw [htk]; simp
          have h3 : s.tokens.back? = s.tokens.toList.getLast? := by simp [Array.back?,List.getLast?_eq_getElem?]
          rw [h3,h2] at ht; exact (Option.some.inj ht).symm
        subst he
        rw [hde] at h
        rcases h with h | h | h <;> cases h
    · by_cases h0 : prev.flowLevel = 0
      · have := flow_dispatch_open hflo (by rw [adOf_flowLevel,hfl]; exact h0)
        omega
      · have := close_step_col hstep (by omega) hf
        omega
    · exact (TPendingNode.not_nodeLast_dispatchBlock hi.2 hn).elim
    · have hfc := dispatchContent_preserves_flowLevel _ _ _ hc.2.2
      have h0 : prev.flowLevel = 0 := by rw [←hfl,←adOf_flowLevel p]; exact hfc.symm.trans hf
      exact lineStart_of_content h0 hpre hc hcol

/-- Every actual successful continuation from a completed root atom or
base flow close is a structural marker or a resolving colon. No flag or
rest-of-line premise is supplied by the caller. -/
lemma root_atom_next {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hbase : s.indents.size ≤ 1) (hf : s.flowLevel = 0) (hn : NodeLast s) :
    scanNextToken_dispatchStructural p c = .ok (some q) ∨
      (c = ':' ∧ scanValue (adOf p) = .ok q) := by
  obtain ⟨⟨hr,t,ht,htc⟩,_⟩ := hn.completedTail
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hpf : p.inFlow = false := by unfold ScannerState.inFlow; rw [hfl,hf]; rfl
  by_cases ha : p.simpleKeyAllowed = true
  · exact .inl (root_complete_break_structural path hpre hstep hbase hpf hr ha ht htc)
  have ha' : p.simpleKeyAllowed = false := by simpa using ha
  have hcol : 0 < s.col := by
    by_cases he : s.col = 0
    · exact (ha (preprocess_simpleKeyAllowed_mono (node_last_col0_flag path hf hn he) hpre)).elim
    · omega
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hspc : 0 < sp.col := by rwa [hcorr.col_eq]
  have hrest := (nodeRest_of_prefix path hf hn hcorr).resolve_left (by omega)
  obtain ⟨mid,ws,land,hcases,hws,hcomment,hcp,hland,_⟩ :=
    preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
  rcases hcases with ⟨_,_,_,hc⟩ | ⟨rfl,_,_,_,_⟩
  · exact (ha (hc (by omega) hpf).2.2.1).elim
  · have hpk := preprocess_peek_eq s p c hpre
    have hland' : land = ws := by
      rcases hland with h | h
      · exact h
      · rw [hpk] at h; cases h
    obtain ⟨w,_,hwcol,_⟩ := whites_bytes hws
    have hpc : 0 < p.col := by rw [←hcp.col_eq,hland',hwcol]; omega
    have hnw := nonstructural_no_ws hpre hstep hpc
    have hnw' : ¬(c = ' ' ∨ c = '\t') := by
      rintro (rfl | rfl) <;> cases hnw
    have hch : ws.chars.head? = some c := by
      rw [←hland']; exact (peek_eq_head_of_corr hcp).symm.trans hpk
    have hstop := hrest.across_whites hws hch hnw'
    have hkeep := (preprocess_lastRealTokenVal_of_indents_le_one hbase hr hpre).1
    exact .inr (node_stop_step_colon hstep hpre hpc hpf ha' (hkeep.trans ht) htc hstop)

end L4YAML.Tests.Guards.RootAtomNext
