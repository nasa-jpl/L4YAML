module
public import L4YAML.Proofs.GrammarEquivalence.ActualAtomFollower

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.ActualBlockTopLanding
open L4YAML.Tests.Guards.ActualFlowSibling
open L4YAML.Tests.Guards.ActualBlockLineStart
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Proofs.KeySlot
open L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.PropertyOrder
open L4YAML.Proofs.LineOpenGuard
namespace L4YAML.Tests.Guards.ActualUnwindLanding

/-- The preprocessed stack depth changes by exactly the number of actual
block closes, including the optional pair of weightless placeholders. -/
lemma prep_cut_delta {s p : ScannerState} {n : Nat} (hP : Pre s p n) :
    df p.tokens 0 p.tokens.size = df s.tokens 0 s.tokens.size - (n : Int) := by
  have hbase := pre_prefix_depth_eq hP s.tokens.size (Nat.le_refl _)
  have hcut : ∀ k, k ≤ n → df p.tokens 0 (s.tokens.size+k) = df s.tokens 0 s.tokens.size - (k : Int) := by
    intro k hk
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      have hi : s.tokens.size+k < p.tokens.size := by
        rcases hP.key with ⟨hs,_⟩ | h
        · omega
        · have := h.size; omega
      obtain ⟨t,ht,hv,_⟩ := hP.ends (s.tokens.size+k) (by omega) (by omega)
      rw [Array.getElem?_eq_getElem hi] at ht
      rw [show s.tokens.size+(k+1) = s.tokens.size+k+1 by omega,
          df_step_token _ _ hi,ih (by omega),Option.some.inj ht,hv]
      simp [L4YAML.Proofs.StreamShape.wt]; omega
  have h := hcut n (Nat.le_refl _)
  rcases hP.key with ⟨hs,_⟩ | hh
  · rwa [hs]
  · have hi : s.tokens.size+n < p.tokens.size := by have := hh.size; omega
    have hj : s.tokens.size+n+1 < p.tokens.size := by have := hh.size; omega
    have hfirst := hh.slots (s.tokens.size+n) (.inl rfl)
    have hsecond := hh.slots (s.tokens.size+n+1) (.inr rfl)
    rw [Array.getElem?_eq_getElem hi] at hfirst
    rw [Array.getElem?_eq_getElem hj] at hsecond
    rw [hh.size,show s.tokens.size+n+2 = s.tokens.size+n+1+1 by omega,
        df_step_token _ _ hj,df_step_token _ _ hi,h,Option.some.inj hfirst,Option.some.inj hsecond]
    simp [wt]

lemma actual_prep_pop {input : String} {s p : ScannerState} {c : Char} {n : Nat}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hP : Pre s p n) (hn : 0 < n) : p.indents.size < s.indents.size := by
  have hs := actual_cut_depth path
  have hp := prepared_cut_depth path hpre
  have hd := prep_cut_delta hP
  omega

/-- A real unwind followed by a successful preparation was made by the
armed, out-of-flow branch of the scanner's preprocessing, not a stale
reservation. -/
lemma unwind_prepare_armed {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hpop : p.indents.size < s.indents.size) :
    p.inFlow = false ∧ p.simpleKeyAllowed = true := by
  unfold scanNextToken_preprocess at hpre
  simp only [bind,Except.bind,pure,Except.pure] at hpre
  cases hw : skipToContent s with
  | error e => simp [hw] at hpre
  | ok w =>
    rw [hw] at hpre; dsimp only [] at hpre
    have hi := L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents s w hw
    have hAr : CheckArmed w := by
      unfold skipToContent at hw
      exact skipToContentLoop_armed s w _ (repInv_of_prefix path).1.armed hw
    split at hpre
    · cases hpre
    · split at hpre
      · rename_i hc
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at hc
        have hnf : w.inFlow = false := hc.1
        have hnic : w.needIndentCheck = true := hc.2
        split at hpre
        · cases hpre
        · split at hpre
          · cases hpre
          · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre))
            have hallow : w.simpleKeyAllowed = true := by
              rcases hAr hnf hnic with h | h
              · exact h
              · have hq := Quiet_of_indents_eq hi
                    ((dirInv_of_prefix path).2.quiet ((skipToContent_preserves_allowDirectives s w hw).symm.trans h))
                have hu := unwindIndents_quiet_eq w w.col hq (by omega)
                simp [hu,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents,hi] at hpop
            refine ⟨?_,?_⟩
            · rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_inFlow,saveSimpleKey_inFlow]
              unfold ScannerState.inFlow at hnf ⊢
              simp only []
              rw [unwindIndents_preserves_flowLevel]; exact hnf
            · rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,saveSimpleKey_allowed]
              exact (unwindIndents_preserves_simpleKeyAllowed w w.col).trans hallow
      · split at hpre
        · cases hpre
        · split at hpre
          · cases hpre
          · obtain ⟨rfl,_⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre))
            simp [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents,hi] at hpop

/-- A nonstructural landing after a real pop must be on an existing
block column, and the new simple key is freshly reserved there. -/
lemma unwind_landing {input : String} {s p q : ScannerState} {c : Char} {n : Nat}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hP : Pre s p n) (hn : 0 < n) (hstep : scanNextToken s = .ok (some q))
    (hS : scanNextToken_dispatchStructural p c = .ok none) :
    p.inFlow = false ∧ p.simpleKeyAllowed = true ∧
      (p.col : Int) = p.currentIndent ∧ 1 < p.indents.size ∧
      p.simpleKey.possible = true ∧ p.simpleKey.tokenIndex = s.tokens.size+n := by
  have hpop := actual_prep_pop path hpre hP hn
  obtain ⟨hf,ha⟩ := unwind_prepare_armed path hpre hpop
  have hnb : atDocumentBoundary p ≠ true := by
    intro hb
    have hc := atDocumentBoundary_col hb
    rw [structural_none_boundary hS hc] at hb
    cases hb
  have hle : (p.col : Int) ≤ p.currentIndent := by
    rcases preprocess_indents_or_boundary hpre with h | h | h
    · rw [h] at hpop; omega
    · exact h
    · exact (hnb h).elim
  have hB := bundle_of_prefix path
  have hnic := preprocess_nic_false_of_noflow _ _ _ hpre hf
  have hfloor := (L4YAML.Proofs.ColFloor.preprocess_colfloor hpre hB.cf hB.base).floor hnic
  have hbase := L4YAML.Proofs.IndentStackBase.preprocess_base hpre hB.base
  have hsz : 1 < p.indents.size := by
    by_cases h : 1 < p.indents.size
    · exact h
    · have he := hbase.currentIndent_of_size_le_one (by omega)
      rw [he] at hle; omega
  have hcol : (p.col : Int) = p.currentIndent := by omega
  obtain ⟨E,hT,hE,hposs,hidx,_⟩ := fresh_block_slots hpre hf ha
  have hsz' := congrArg List.length hT
  simp at hsz'
  have hN : E.length = n := by
    rcases hP.key with ⟨hsize,hsk⟩ | hfr
    · have hsi : p.simpleKey.tokenIndex+1 < p.tokens.size :=
        ((preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre
          (L4YAML.Tests.Guards.TopBlockClosure.fn_inv_of_prefix path).2.2).1 hposs).2.1
      -- A stale zero-slot branch would place its old key before the unwind.
      have hfresh : s.tokens.size ≤ p.simpleKey.tokenIndex := by omega
      have hOld : s.simpleKey.possible = true := by rwa [hsk] at hposs
      have hi := ((L4YAML.Tests.Guards.TopBlockClosure.fn_inv_of_prefix path).2.2.1 hOld).2.1
      rw [hsk] at hfresh
      omega
    · have := hfr.size; omega
  exact ⟨hf,ha,hcol,hsz,hposs,by rw [hidx,hN]⟩

/-- An armed block-context cursor inside an open collection is the park
of a completed node (the block scalar is the cursor-advancing case).
All dispatches that can end an empty entry leave the check down. -/
lemma armed_open_nodeLast {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (hf : s.flowLevel = 0)
    (hnic : s.needIndentCheck = true) (hs : 1 < s.indents.size) : NodeLast s := by
  cases path with
  | seed =>
    unfold scanSeed at hs
    split at hs
    · simp [ScannerState.consumeBOM,L4YAML.Proofs.EmitterScannability.advance_preserves_indents,ScannerState.emit,ScannerState.mk'] at hs
    · simp [ScannerState.emit,ScannerState.mk'] at hs
  | @step old s path hstep =>
    obtain ⟨p,c,hpre,hkind⟩ := step_kind hstep
    rcases hkind with ⟨_,_,_,hd⟩ | hm | ⟨_,hflow⟩ | ⟨_,hI⟩ | ⟨_,_,hC⟩
    · have had := L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd
      have hd' := (dirInv_of_prefix (.step path hstep)).2.dpAD had
      have hq := (dirInv_of_prefix (.step path hstep)).2.quiet hd'
      rcases hq with h | h
      · omega
      · have hc := (balance_of_prefix (.step path hstep)).cols
          (s.indents.size-1) (by omega) (by omega)
        simp only [ScannerState.currentIndent,Array.back?,Array.getElem?_eq_getElem (by omega : s.indents.size-1 < s.indents.size)] at h
        omega
    · have hbal := L4YAML.Proofs.BlockBalance.BalInv_preprocess old p c hpre (balance_of_prefix path)
      have hsize := L4YAML.Proofs.BlockBalance.unwindIndents_neg_one_size p hbal
      rcases hm with ⟨_,rfl⟩ | ⟨_,he⟩
      · rw [L4YAML.Proofs.BlockBalance.scanDocumentStart_indents,hsize] at hs
        omega
      · obtain ⟨_,_,_,hi,_,_⟩ := scanDocumentEnd_fields p s he
        rw [hi,hsize] at hs; omega
    · have hpos : 0 < (adOf p).flowLevel := by
        by_cases hz : 0 < (adOf p).flowLevel
        · exact hz
        · have hop := flow_dispatch_open hflow (by omega : (adOf p).flowLevel = 0)
          omega
      exact nodeLast_of_flowClose hflow hpos hf
    · have hfl := dispatchBlockIndicators_preserves_flowLevel _ _ _ hI.2
      have hp0 : p.flowLevel = 0 := by rw [←adOf_flowLevel,←hfl]; exact hf
      have hpf : p.inFlow = false := by unfold ScannerState.inFlow; rw [hp0]; rfl
      have hpreN := preprocess_nic_false_of_noflow _ _ _ hpre hpf
      have hadN : (adOf p).needIndentCheck = false := by unfold adOf; split <;> exact hpreN
      have hadF : (adOf p).inFlow = false := by unfold adOf; split <;> exact hpf
      have hfalse : s.needIndentCheck = false := by
        rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hI.2 with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩
        · exact (scanBlockEntry_needIndentCheck hadF he).trans hadN
        · exact (scanKey_needIndentCheck hadF he).trans hadN
        · exact (scanValue_needIndentCheck he).trans hadN
      rw [hnic] at hfalse; cases hfalse
    · by_cases hp : c = '&' ∨ c = '!'
      · have hfl := dispatchContent_preserves_flowLevel _ _ _ hC.2.2
        have hp0 : p.flowLevel = 0 := by rw [←adOf_flowLevel,←hfl]; exact hf
        have hpf : p.inFlow = false := by unfold ScannerState.inFlow; rw [hp0]; rfl
        have hfalse := (L4YAML.Tests.Guards.DanglingContentRelay.property_park_flags path hstep hpre hpf hp hC.2.2).2.1
        rw [hnic] at hfalse; cases hfalse
      · exact nodeLast_of_content hC.2.2 (fun h => hp (.inl h)) (fun h => hp (.inr h))

/-- Every real pop to another block level crosses a line or starts at
column zero. In particular no explicit-key mark can have been created on
the landing line before this step. -/
lemma unwind_landing_no_mark {input : String} {s p q : ScannerState} {c : Char} {n : Nat}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hP : Pre s p n) (hn : 0 < n)
    (hstep : scanNextToken s = .ok (some q)) (hS : scanNextToken_dispatchStructural p c = .ok none)
    (hoff : ¬ OffLine c) : NoMarkAt p p.line := by
  obtain ⟨hf,ha,hcol,hsz,_,_⟩ := unwind_landing path hpre hP hn hstep hS
  have hpop := actual_prep_pop path hpre hP hn
  have hsf : s.flowLevel = 0 := by
    unfold ScannerState.inFlow at hf
    have he := preprocess_preserves_flowLevel _ _ _ hpre
    rw [he] at hf
    simpa using hf
  have hline : s.line < p.line ∨ s.col = 0 := by
    by_cases hnic : s.needIndentCheck = true
    · have hn' := armed_open_nodeLast path hsf hnic (by omega)
      exact rearmed_step_off_line path hpre hstep hsf hn' ha hoff
    · have hnic' : s.needIndentCheck = false := by simpa using hnic
      have hscol := (bundle_of_prefix path).cf.floor hnic'
      have hci : p.currentIndent < s.currentIndent := by
        by_cases hh : p.currentIndent < s.currentIndent
        · exact hh
        · have he := preprocess_indents_eq_of_le hpre (bundle_of_prefix path).mono (by omega)
          rw [he] at hpop; omega
      obtain ⟨sp,hcorr⟩ := corr_of_prefix path
      have hsa := at_of_corr (cursorInv_of_prefix path).1 hcorr (cursorInv_of_prefix path).2
      have hpa := ready_at path hpre
      have he := At.upto hsa hpa (preprocess_offset_ge _ _ _ hpre)
      change s.line < p.line ∨ s.line = p.line ∧ s.col ≤ p.col at he
      rcases he with h | ⟨_,h⟩
      · exact .inl h
      · omega
  rcases hline with hl | hz
  · exact (no_future_mark path hl).transport (preprocess_marks hpre)
  · by_cases hl : s.line < p.line
    · exact (no_future_mark path hl).transport (preprocess_marks hpre)
    · have he : p.line = s.line := by have := hP.line; omega
      rw [he]
      exact (no_mark_current_line_at_zero path hz).transport (preprocess_marks hpre)

/-- The real token immediately before a fresh reservation after an
unwind is a block close. It offers no new node and is not a property. -/
lemma unwind_nonOffer {input : String} {s p q : ScannerState} {c : Char} {n : Nat}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hP : Pre s p n) (hn : 0 < n)
    (hstep : scanNextToken s = .ok (some q)) (hS : scanNextToken_dispatchStructural p c = .ok none) :
    NonOfferPrev p.tokens := by
  obtain ⟨hf,ha,_,_,_,hidx⟩ := unwind_landing path hpre hP hn hstep hS
  obtain ⟨E,hT,hE,_,hidx',_⟩ := fresh_block_slots hpre hf ha
  have hN : E.length = n := by omega
  cases he : E.reverse with
  | nil =>
    have hlen := congrArg List.length he
    simp only [List.length_reverse,List.length_nil] at hlen
    omega
  | cons e es =>
    have hEeq : E = es.reverse ++ [e] := by
      rw [←List.reverse_reverse E,he]; simp
    have hv := hE e (by rw [hEeq]; simp)
    let a := (s.tokens.toList ++ es.reverse).toArray
    let u : PT := ⟨p.simpleKey.pos,.placeholder,p.simpleKey.pos⟩
    have hshape : p.tokens = (((a.push e).push u).push u) := by
      apply Array.toList_inj.mp
      rw [hT,hEeq]
      simp [a,u,List.append_assoc]
    rw [hshape]
    exact nonOffer_push_ph rfl (nonOffer_push_ph rfl
      (nonOffer_push_real (by rw [hv]; decide) (by rw [hv]; rfl) (by rw [hv]; rfl)))

end L4YAML.Tests.Guards.ActualUnwindLanding
