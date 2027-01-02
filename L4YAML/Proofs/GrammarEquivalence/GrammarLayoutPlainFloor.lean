module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutQuoteFloor

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarLayoutRole
open L4YAML.Tests.Guards.GrammarLayoutStreamRun L4YAML.Tests.Guards.GrammarLayoutBodyRun
open L4YAML.Tests.Guards.GrammarLayoutScheduleNative L4YAML.Tests.Guards.GrammarLayoutKeyProgram
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After)
open L4YAML.Tests.Guards.GrammarRoleNative L4YAML.Tests.Guards.GrammarLiveFlowKey
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarFlowLayout (Path Edge path_suffix)
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarPlainDispatchAccept L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarEntryOrigin
namespace L4YAML.Tests.Guards.GrammarLayoutPlainFloor

lemma colon_not_content {p : ScannerState} (hc : isValueCandidate p=true)
    (h : scanNextToken_dispatchBlockIndicators p ':'=.ok none) : False := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp [hc,bind,Except.bind] at h
  cases hv : scanValue p <;> simp_all [hv,bind,Except.bind,pure,Except.pure]

/-- A reached native plain-content call in flow has an original plain source
derivation with the exact shared floor and document window. The original
plain-source acceptance theorem covers floor zero as well as positive floors. -/
lemma flow_plain_accept {i : String} {s p : ScannerState} {b e f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (h : NativeLayout i s f)
    (hdoc : DocumentWindow i b e) (hpos : InBody i s b) (hle : e.chars.length≤f.chars.length)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hblock : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none)
    (hcan : canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true) :
    ∃ t, scanNextToken_dispatchContent (adOf p) c=.ok t := by
  obtain ⟨src⟩ := selected path hf h hp
  obtain ⟨n,q,r,u,v,w,k,hi,hq,hcorr,halign,hbyte,hrole,hreal,hfrag,hrest⟩ := src
  have hne := native_nonempty path hf
  have hlt := significant_progress hfrag hne
  have hfree := body_free path hdoc hpos hp hcorr halign hlt (Nat.le_trans hle (path_suffix (tape_path hrest)).length_le)
  have hmarker := boundary_false hcorr (forbidden_head hfree hlt)
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have had := adOf_flow_prep path hf hp
  have hci := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le hp (bundle_of_prefix path).mono (bundle_of_prefix path).base
  have hfloor : p.currentIndent < (n:Int) := by omega
  have hpk := preprocess_peek_eq s p c hp
  rw [had] at hcan ⊢
  generalize hstack : s.flowStack.toList.reverse=stack at hfrag hne
  cases hfrag with
  | seqOpen hl _ | seqClose hl _ | mapOpen hl _ | mapClose hl _ =>
    cases hl; simp at hbyte; subst c; simp [canStartPlainScalarBool,isIndicatorBool,isFlowIndicatorBool] at hcan
  | neutral hr hn hsig =>
    have hm0 : (!k.isEmpty)=true := by cases k with | nil => exact (hne rfl).elim | cons => rfl
    cases hr with
    | sep _ => exact (hsig rfl).elim
    | comma hl => cases hl; simp at hbyte; subst c; simp [canStartPlainScalarBool,isIndicatorBool,isFlowIndicatorBool] at hcan
    | question hl hb =>
      have hblank := hb.resolve_left (by rw [hm0]; decide)
      cases hl with | mk rest col =>
        simp at hbyte; subst c
        have hp1 : p.peekAt? 1=rest.head? := by rw [peekAt_of_corr hcorr]; cases rest <;> rfl
        rw [hp1] at hcan
        cases rest with
        | nil => simp [canStartPlainScalarBool] at hcan
        | cons x xs =>
          simp [blankHead,isBlankBool] at hblank
          simp [canStartPlainScalarBool,hpf] at hcan
          rcases hblank with ((rfl|rfl)|rfl)|rfl <;> simp [isWhiteSpaceBool,isLineBreakBool,isLineFeedBool,isCarriageReturnBool,isSpaceBool,isTabBool] at hcan
    | colon hl hfol =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      have hfol' := hfol.resolve_left (by rw [hm0]; decide)
      have hsel := ordinary_colon_candidate hcorr hl hpf hfol'.1
      rw [had] at hblock
      exact (colon_not_content hsel hblock).elim
    | gluedColon hl =>
      have he := Option.some.inj (hbyte.symm.trans (show q.chars.head?=some ':' from by cases hl; rfl))
      subst c
      exact (colon_not_content (prefix_glued path hf hreal (hrole.trans hn.2) hp) hblock).elim
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hbyte; subst c; simp [canStartPlainScalarBool,isIndicatorBool] at hcan
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hbyte; subst c; simp [canStartPlainScalarBool,isIndicatorBool] at hcan
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hbyte; subst c; simp [canStartPlainScalarBool,isIndicatorBool] at hcan
    | quotedSingle h _ _ =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hbyte; cases hbyte; simp [canStartPlainScalarBool,isIndicatorBool] at hcan
    | quotedDouble h _ =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hbyte; cases hbyte; simp [canStartPlainScalarBool,isIndicatorBool] at hcan
    | plain hlex hctx hg =>
      rename_i ctx
      have hinside : inside ctx=true := hctx.symm.trans hm0
      have hctx' : FlowCtx ctx := by cases ctx <;> simp_all [inside,FlowCtx]
      have hstop : FStop n ctx r := hg hinside
      rcases hctx' with rfl|rfl
      · obtain ⟨t,land,content,hs,_,_,_⟩ := scan_plain_original_exact p hpf hcorr hlex hstop hq hfloor hfree
        have hfirst := flow_one_line_ok (Or.inl rfl) (show ∃ m, SNsPlainOneLine .flowIn q m from by
          cases hlex; exact ⟨_,‹SNsPlainOneLine .flowIn _ _›⟩).choose_spec
        have hflags := by cases hfirst with | mk _ _ he _ => exact first_dispatch hpf hcorr hpk he
        obtain ⟨_,ha,hb,ht,hpipe,hgt,hdq,hsq⟩ := hflags
        exact ⟨t,by simp [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,ha,hb,ht,hpipe,hgt,hdq,hsq,hcan,hs]⟩
      · obtain ⟨t,land,hw,hs,_,_,_⟩ := native_flow_key_plain hpf hcorr hpk hlex hstop (fun _ => hmarker)
        exact ⟨t,hs⟩


lemma member_flow_plain_accept {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hblock : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none)
    (hcan : canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true) :
    ∃ t, scanNextToken_dispatchContent (adOf p) c=.ok t := by
  cases stream_cursor hm path with
  | boundary hb _ _ => simp [ScannerState.inFlow,hb.depth] at hf
  | body hdoc hpos hinside hcur ht he hsub =>
    cases hcur with
    | block hb _ _ _ _ _ => simp [ScannerState.inFlow,hb.depth] at hf
    | flow _ _ hLayout ht _ _ =>
      exact flow_plain_accept path hf hLayout.1 hdoc hpos (schedule_suffix ht).length_le hp hblock hcan
    | key _ _ _ hb _ _ _ _ _ _ _ _ => simp [ScannerState.inFlow,hb.depth] at hf
    | keyFlow hk hc hl hcut henv hLayout hpark hline hprog ht _ _ _ _ =>
      have he := Nat.le_trans (Nat.le_trans (schedule_suffix ht).length_le (glit_suffix hl).length_le)
        (key_suffix hprog).length_le
      exact flow_plain_accept path hf hLayout hdoc hpos he hp hblock hcan

end L4YAML.Tests.Guards.GrammarLayoutPlainFloor
