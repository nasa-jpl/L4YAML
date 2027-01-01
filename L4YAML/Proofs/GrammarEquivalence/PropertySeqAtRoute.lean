module
public import L4YAML.Proofs.GrammarEquivalence.CloseKeyRoute

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.CouplingBridge
namespace L4YAML.Tests.Guards.PropertySeqAtRoute

/-- The missing producer: a property run in a block-out value/key slot may
open a zero-indented sequence at the parent mapping's own column. The
existing block-in route cannot express this. The only extra evidence is the
original block-out continuation of the property run. -/
lemma seqAtOpen_of_props {sp_start sp_block sp_scan sp_node sp_p : SurfPos}
    {sc s_prep s' : ScannerState} {ev_c ev_o ev_p : List Event} {n : Nat} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c (ev_o ++ ev_p) [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (h_c : IndicatorStep s_prep s' '-')
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_keep : sc.currentIndent ≤ s_prep.currentIndent)
    (h_top : levelsOf s_prep = FrameLevel.map s_prep.col :: ks)
    (h_sep : SSeparate n .flowOut sp_node sp_p)
    (h_props : TCNsProperties n .flowOut sp_p sp_scan ev_p)
    (h_routeOut : ∀ sp_mid ev_n, TBlockNode n .blockOut sp_node sp_mid ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev_o ++ ev_n))
    (h_floor : IndentFloor sc n)
    (h_next : NextIsSep sc) :
    TFrames0At sp_start sc s' ∨
      ∃ sp_prep, ScannerSurfCorr s_prep sp_prep ∧ GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := by
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep '-' h_pre
  obtain ⟨sp_mid, sp_ws, sp_p', h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep '-' h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨rfl, h_col, -⟩
  · have h1 : s_prep.indents = sc.indents := preprocess_indents_eq_of_le h_pre h_mono h_keep
    have h_lvp : levelsOf s_prep = levelsOf sc :=
      levelsOf_congr h1 fun k => ValueTail.preprocess_walk h_pre
    have h_monop := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono
    have h_w : (s_prep.col : Int) = s_prep.currentIndent :=
      levelsOf_head_width (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base) h_monop h_top
    have hk : seqSpaces n .blockOut ≤ s_prep.col := by
      have h := h_floor.2
      unfold minContentIndentOf at h
      rw [← currentIndent_of_indents_eq h1] at h
      simp [seqSpaces]
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have h_noflow : s_prep.inFlow = false := by
      unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
    have h_slot : TOpt (TSeq (Lift (SSeparate n .blockOut)) (TCNsProperties n .blockOut)) sp_node sp_scan
        ([] ++ ev_p) :=
      TOpt.some _ _ _ (TSeq.mk sp_node sp_p sp_scan [] ev_p ⟨h_sep, rfl⟩
        (TCNsProperties.blockOut_of_blockIn (TCNsProperties.blockIn_of_flowOut h_props)))
    exact .inl (open_of_landing hS h_corr h0 h_base h_mono h_pre h_c (.inl rfl) hcorr_prep h_col' h_ws h_suf
      (by rw [← h_lvp]; simpa using levelsOf_dash_at_map h_c h_noflow h_at h_monop h_top)
      (fun sp_m ev_n h => by
        simpa [List.append_assoc] using h_routeOut _ _
          (TBlockNode.blockSeq n .blockOut d _ _ _ _ _ ev_n h_slot h_ssl (by rw [← hd]; exact h)))
      (fun h => by cases h))
  · exact .inr ⟨_, hcorr_prep, h_ws, h_col⟩

end L4YAML.Tests.Guards.PropertySeqAtRoute
