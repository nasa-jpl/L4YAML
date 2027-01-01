module
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitHistory
public import L4YAML.Proofs.GrammarEquivalence.GrammarKeyInteriorReplay
public import L4YAML.Proofs.GrammarEquivalence.StreamTabSites
public import L4YAML.Proofs.GrammarEquivalence.GrammarIndicatorTab
public import L4YAML.Proofs.GrammarEquivalence.GrammarDispatchChoice
public import L4YAML.Proofs.GrammarEquivalence.StreamHistory

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLayoutBodyRun L4YAML.Tests.Guards.GrammarLayoutStreamRun
open L4YAML.Tests.Guards.GrammarLayoutStreamPlan L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLayoutKeyProgram L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarDispatchChoice
open L4YAML.Tests.Guards.GrammarRenewalQuote (prepared_corr)
open L4YAML.Tests.Guards.GrammarRenewalBlockHead (prepared_head)
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarBlockPlainSource
open L4YAML.Tests.Guards.GrammarPropertyHistory
open L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
namespace L4YAML.Tests.Guards.GrammarHistorySelection

def DQ (p : ScannerState) (c : Char) : Prop :=
  (c='-' ∧ isBlockEntryCandidate (adOf p)=true) ∨
  (c='?' ∧ isKeyCandidate (adOf p)=true ∧ flowKeyPredecessorOk (adOf p)=true ∧ flowKeyFollowerOk (adOf p)=true)

def PropertyMarker (p : ScannerState) (c : Char) : Prop :=
  (adOf p).inFlow=false → DQ p c →
    lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line=false ∧ (adOf p).markerOnLine=false

lemma nonDQ {p : ScannerState} {c : Char} (hd : c≠'-') (hq : c≠'?') : PropertyMarker p c := by
  intro _ h
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · exact (hd h).elim
  · exact (hq h).elim

lemma plain_not_DQ {p : ScannerState} {c : Char}
    (hf : (adOf p).inFlow=false)
    (hcan : canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true) : PropertyMarker p c := by
  intro _ h
  rcases h with ⟨rfl,hd⟩|⟨rfl,hq,_,_⟩
  · cases hn : (adOf p).peekAt? 1 with
    | none => simp [canStartPlainScalarBool,hn] at hcan
    | some d => simp [isBlockEntryCandidate,hn] at hd; simp [canStartPlainScalarBool,hf,hn,hd,isPlainSafeBool] at hcan; simp [isBlankBool,hcan.1.1.1,hcan.1.1.2] at hd
  · cases hn : (adOf p).peekAt? 1 with
    | none => simp [canStartPlainScalarBool,hn] at hcan
    | some d => simp [isKeyCandidate,hn,hf] at hq; simp [canStartPlainScalarBool,hf,hn,hq,isPlainSafeBool] at hcan; simp [isBlankBool,hcan.1.1.1,hcan.1.1.2] at hq

lemma plain_source_not_DQ {n : Nat} {ctx : YamlContext} {p : ScannerState} {q r : SurfPos} {c : Char}
    (hc : ScannerSurfCorr p q) (hg : SNsPlain n ctx q r)
    (hh : q.chars.head?=some c) (hf : (adOf p).inFlow=false) (hctx : inside ctx=false) :
    PropertyMarker p c := by
  obtain ⟨a,hfirst,_⟩ := plain_steps hg
  have hn : PlainFirstOk false q a := by
    cases ctx <;> first | exact block_first_ok (by rfl) hfirst | contradiction
  exact plain_not_DQ hf (plain_first_can (ad_corr hc) hf hh hn)

lemma key_property_marker {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r) (hc : c≠'#') : PropertyMarker p c := by
  have hs := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
  have hh := prepared_head path hp hb.aligned hs hc
  have hcorr := prepared_corr path hp hb.aligned hs hc
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
  cases hprod with
  | plain hg _ => exact plain_source_not_DQ hcorr (n:=0) (ctx:=.blockKey) hg hh (ad_noflow hf) rfl
  | ordinary ho _ _ =>
    cases ho with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; exact nonDQ (by decide) (by decide)
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; exact nonDQ (by decide) (by decide)
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; exact nonDQ (by decide) (by decide)
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; exact nonDQ (by decide) (by decide)
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; exact nonDQ (by decide) (by decide)
    | single h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; exact nonDQ (by decide) (by decide)
    | double h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; exact nonDQ (by decide) (by decide)

lemma productive_property_marker {i : String} {s p : ScannerState} {A B : Warrant} {m n : Option SurfPos}
    {q r : SurfPos} {c : Char} (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : SProductive i A B m n q r) (hc : c≠'#') : PropertyMarker p c := by
  have hstop := productive_sepStop hprod.source
  have hs := skipSep_stop hstop
  have hh := prepared_head path hp hb.aligned hs hc
  have hcorr := prepared_corr path hp hb.aligned hs hc
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
  cases hprod with
  | ordinary ho _ _ =>
    cases ho with
    | tag _ _ h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; exact nonDQ (by decide) (by decide)
    | anchor _ _ h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; exact nonDQ (by decide) (by decide)
    | alias _ _ h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; exact nonDQ (by decide) (by decide)
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; exact nonDQ (by decide) (by decide)
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; exact nonDQ (by decide) (by decide)
    | single _ _ h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; exact nonDQ (by decide) (by decide)
    | double _ _ h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; exact nonDQ (by decide) (by decide)
  | nodePlain _ _ h _ _ _ _ => exact plain_source_not_DQ hcorr (ctx:=.flowOut) h hh (ad_noflow hf) rfl
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; simp at hh; subst c; exact nonDQ (by decide) (by decide)
  | dash hor _ hl _ _ | question hor _ hl _ _ =>
    intro _ _
    exact entry_property_marker_clear path hp hcorr hb hstop hor (by cases hl; simp)
  | explicitColon _ _ hl _ _ _ _ | emptyColon _ _ hl _ _ _ =>
    have he : q.chars.head?=some ':' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact nonDQ (by decide) (by decide)
  | implicitPair hor hr hk hcol hplan hl _ =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))
      have he := prepared_head path hp hbc.aligned hstop hc
      have hd : c=':' := by cases hl; simpa using he.symm
      subst c
      exact nonDQ (by decide) (by decide)
    · exact key_property_marker path hp hba hkey hc

lemma body_property_marker {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c≠'#') :
    AtBoundary i s (RootEnv b) e ∨ PropertyMarker p c := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled hlin hb hphase hsrc henv.source with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,_,_⟩
    · exact .inl hd
    · exact .inr (productive_property_marker path hp hba hprod hc)
  | flow ht _ hl _ _ _ =>
    have hf : s.inFlow=true := by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega
    exact .inr (fun hn _ => (by have hh := GrammarIndicatorTab.prepared_ad_flow hp hf; rw [hh] at hn; contradiction))
  | key hk hcolon hl hb hm hline hprog ht hhash hkeysrc henv _ _ =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))
      have hh := prepared_head path hp hbc.aligned hstop hc
      have hd : c=':' := by cases hl; simpa using hh.symm
      subst c
      exact .inr (nonDQ (by decide) (by decide))
    · exact .inr (key_property_marker path hp hba hprod hc)
  | keyFlow _ _ _ ht _ hLayout _ _ _ _ _ _ _ _ _ =>
    have hf : s.inFlow=true := by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega
    exact .inr (fun hn _ => (by have hh := GrammarIndicatorTab.prepared_ad_flow hp hf; rw [hh] at hn; contradiction))

lemma boundary_property_marker {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : c≠'#') (hstruct : scanNextToken_dispatchStructural p c=.ok none) : PropertyMarker p c := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs hc
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline⟩
  | directive hm hz _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    exact nonDQ (by decide) (by decide)
  | start hm hblank _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    have hc' := prepared_corr path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
    have hcol : p.col=0 := hc'.col_eq.symm
    have hmark := marker_start_test hc' hblank
    simp [scanNextToken_dispatchStructural,hf,hcol,hmark,pure,Except.pure] at hstruct
  | finish hm hblank _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    exact nonDQ (by decide) (by decide)
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q := ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin hb.hash
      (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList))
      (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor)
    rcases body_property_marker path hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,hb.hash,bare_end_anchor hbody⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor⟩

/-- Two of the three reasons for scanner leaf 25's rejection are
universally excluded on all actual original grammar members. -/
lemma member_property_marker {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hstruct : scanNextToken_dispatchStructural p c=.ok none) : PropertyMarker p c := by
  have hc := member_preprocess_nonhash hm path hp
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_property_marker path hp ht he hb hc hstruct
  | body hdoc _ _ hcur ht he hsub =>
    rcases body_property_marker path hcur hp hc with hd|hn
    · exact boundary_property_marker path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc⟩ hc hstruct
    · exact hn

open L4YAML.Tests.Guards.StreamSites L4YAML.Tests.Guards.StreamGuardWalk
open L4YAML.Tests.Guards.StreamGuardSource L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.ScanKeyUp
open L4YAML.Tests.Guards.GrammarStreamClosure


def StampOnly : Prop :=
  ∀ i s p c, Member i → ScanPrefix i s → Reach s p c →
    (adOf p).inFlow=false →
    (DQ p c ∨ (c=':' ∧ isValueCandidate (adOf p)=true)) →
    (adOf p).implicitValueLine≠some (adOf p).line

/-- The shared line-history theorem is EXACTLY a single stamp exclusion;
the property and document-marker arms have no residual assumptions. -/
lemma line_history_iff_stamp : LineHistory ↔ StampOnly := by
  constructor
  · intro h i s p c hm path hr hf hd
    have hh := h i s p c hm path hr hf
    rcases hd with hd|⟨hc,hv⟩
    · intro hstamp
      exact hh.1 hd (.inl hstamp)
    · exact hh.2 hc hv
  · intro h i s p c hm path hr a hf
    constructor
    · intro hd hcl
      have hh := member_property_marker hm path hr.1 hr.2.2.2.1 hf hd
      rcases hcl with hs|hs|hs
      · exact h i s p c hm path hr hf (.inl hd) hs
      · rw [hh.1] at hs; contradiction
      · rw [hh.2] at hs; contradiction
    · intro hc hv
      exact h i s p c hm path hr hf (.inr ⟨hc,hv⟩)


/-- Every selected original entry either has a clear stamp, or is
compact after an actual explicit source colon that was misclassified
as implicit. No other native source of a same-line stamp survives. -/
lemma entry_stamp_failure_origin {i : String} {s p : ScannerState} {A : Warrant}
    {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hor : EntryOriginIn i A q) (hq : q.chars≠[])
    (hstamp : (adOf p).implicitValueLine=some (adOf p).line) :
    ∃ x u v, A (.explicitValue x) ∧ ScanPrefix i u ∧
      scanNextToken_preprocess u=.ok (some (v,':')) ∧ scanNextToken u=.ok (some s) ∧
      ScannerSurfCorr v x ∧ v.flowLevel=0 ∧ scanValue (adOf v)=.ok s ∧
      StreamStamp.Writes (adOf v) := by
  obtain ⟨a,hor,hsrc,_⟩ := hor
  cases hor with
  | line hline hi =>
    exact (GrammarLineStamp.line_entry_no_implicit_stamp path hp hc hb hstop hsrc hline hi hq hstamp).elim
  | compact ha hstart ho hi =>
    cases ho with
    | sequence q =>
      exact (GrammarLineStamp.compact_dq_entry_no_stamp hp hc hb ha hstart hi (.sequence _) (.inl ⟨_,rfl⟩) hstamp).elim
    | explicitKey q =>
      exact (GrammarLineStamp.compact_dq_entry_no_stamp hp hc hb ha hstart hi (.explicitKey _) (.inr ⟨_,rfl⟩) hstamp).elim
    | explicitValue x =>
      obtain ⟨u,v,hu,hv,hs,hvx,hz,hd,hiff⟩ := GrammarLineStamp.compact_explicit_stamp_frontier hp hc hb ha hstart hi
      have hwrite : StreamStamp.Writes (adOf v) := by
        apply Classical.byContradiction
        intro h
        exact (hiff.mpr h) hstamp
      exact ⟨x,u,v,ha,hu,hv,hs,hvx,hz,hd,hwrite⟩


/-- No source entry can inherit an implicit value stamp: on a physical
line the original indentation rules exclude it, and after a compact
explicit value its certified source key excludes the wrong stamp. -/
lemma entry_stamp_clear {i : String} {s p : ScannerState} {A : Warrant}
    {b q : SurfPos} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hor : EntryOriginIn i A q) (hq : q.chars≠[]) (henv : WindowEnv i b A) :
    (adOf p).implicitValueLine≠some (adOf p).line := by
  intro hstamp
  obtain ⟨x,u,v,ha,hu,hv,_,hvx,_,_,hw⟩ := entry_stamp_failure_origin path hp hc hb hstop hor hq hstamp
  exact (GrammarKeyInteriorReplay.explicit_value_source_no_write hm hu hv hvx (henv.valueSource x ha)) hw

def DQStamp (p : ScannerState) (c : Char) : Prop :=
  (adOf p).inFlow=false → DQ p c → (adOf p).implicitValueLine≠some (adOf p).line

lemma nonDQ_stamp {p : ScannerState} {c : Char} (hd : c≠'-') (hq : c≠'?') : DQStamp p c := by
  intro _ h
  rcases h with ⟨h,_⟩|⟨h,_⟩
  · exact (hd h).elim
  · exact (hq h).elim

lemma plain_dq_stamp {p : ScannerState} {c : Char}
    (hf : (adOf p).inFlow=false)
    (hcan : canStartPlainScalarBool c ((adOf p).peekAt? 1) (adOf p).inFlow=true) : DQStamp p c := by
  intro _ h
  rcases h with ⟨rfl,hd⟩|⟨rfl,hq,_,_⟩
  · cases hn : (adOf p).peekAt? 1 with
    | none => simp [canStartPlainScalarBool,hn] at hcan
    | some d => simp [isBlockEntryCandidate,hn] at hd; simp [canStartPlainScalarBool,hf,hn,hd,isPlainSafeBool] at hcan; simp [isBlankBool,hcan.1.1.1,hcan.1.1.2] at hd
  · cases hn : (adOf p).peekAt? 1 with
    | none => simp [canStartPlainScalarBool,hn] at hcan
    | some d => simp [isKeyCandidate,hn,hf] at hq; simp [canStartPlainScalarBool,hf,hn,hq,isPlainSafeBool] at hcan; simp [isBlankBool,hcan.1.1.1,hcan.1.1.2] at hq

lemma plain_source_dq_stamp {n : Nat} {ctx : YamlContext} {p : ScannerState} {q r : SurfPos} {c : Char}
    (hc : ScannerSurfCorr p q) (hg : SNsPlain n ctx q r)
    (hh : q.chars.head?=some c) (hf : (adOf p).inFlow=false) (hctx : inside ctx=false) :
    DQStamp p c := by
  obtain ⟨a,hfirst,_⟩ := plain_steps hg
  have hn : PlainFirstOk false q a := by
    cases ctx <;> first | exact block_first_ok (by rfl) hfirst | contradiction
  exact plain_dq_stamp hf (plain_first_can (ad_corr hc) hf hh hn)

lemma key_dq_stamp {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r) (hc : c≠'#') : DQStamp p c := by
  have hs := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
  have hh := prepared_head path hp hb.aligned hs hc
  have hcorr := prepared_corr path hp hb.aligned hs hc
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
  cases hprod with
  | plain hg _ => exact plain_source_dq_stamp hcorr (n:=0) (ctx:=.blockKey) hg hh (ad_noflow hf) rfl
  | ordinary ho _ _ =>
    cases ho with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; exact nonDQ_stamp (by decide) (by decide)
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; exact nonDQ_stamp (by decide) (by decide)
    | single h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
    | double h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)

lemma productive_dq_stamp {i : String} {s p : ScannerState} {A B : Warrant} {m n : Option SurfPos}
    {b q r : SurfPos} {c : Char} (hm : Member i) (henv : WindowEnv i b A) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : SProductive i A B m n q r) (hc : c≠'#') : DQStamp p c := by
  have hstop := productive_sepStop hprod.source
  have hs := skipSep_stop hstop
  have hh := prepared_head path hp hb.aligned hs hc
  have hcorr := prepared_corr path hp hb.aligned hs hc
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
  cases hprod with
  | ordinary ho _ _ =>
    cases ho with
    | tag _ _ h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
    | anchor _ _ h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
    | alias _ _ h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; exact nonDQ_stamp (by decide) (by decide)
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; exact nonDQ_stamp (by decide) (by decide)
    | single _ _ h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
    | double _ _ h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
  | nodePlain _ _ h _ _ _ _ => exact plain_source_dq_stamp hcorr (ctx:=.flowOut) h hh (ad_noflow hf) rfl
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; simp at hh; subst c; exact nonDQ_stamp (by decide) (by decide)
  | dash hor _ hl _ _ | question hor _ hl _ _ =>
    intro _ _
    exact entry_stamp_clear hm path hp hcorr hb hstop hor (by cases hl; simp) henv
  | explicitColon _ _ hl _ _ _ _ | emptyColon _ _ hl _ _ _ =>
    have he : q.chars.head?=some ':' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact nonDQ_stamp (by decide) (by decide)
  | implicitPair hor hr hk hcol hplan hl _ =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))
      have he := prepared_head path hp hbc.aligned hstop hc
      have hd : c=':' := by cases hl; simpa using he.symm
      subst c
      exact nonDQ_stamp (by decide) (by decide)
    · exact key_dq_stamp path hp hba hkey hc

lemma body_dq_stamp {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c≠'#') :
    AtBoundary i s (RootEnv b) e ∨ DQStamp p c := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled_window hlin hb hphase hsrc henv with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,hw,_⟩
    · exact .inl hd
    · exact .inr (productive_dq_stamp hm hw path hp hba hprod hc)
  | flow ht _ hl _ _ _ =>
    have hf : s.inFlow=true := by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega
    exact .inr (fun hn _ => (by have hh := GrammarIndicatorTab.prepared_ad_flow hp hf; rw [hh] at hn; contradiction))
  | key hk hcolon hl hb hm hline hprog ht hhash hkeysrc henv _ _ =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))
      have hh := prepared_head path hp hbc.aligned hstop hc
      have hd : c=':' := by cases hl; simpa using hh.symm
      subst c
      exact .inr (nonDQ_stamp (by decide) (by decide))
    · exact .inr (key_dq_stamp path hp hba hprod hc)
  | keyFlow _ _ _ ht _ hLayout _ _ _ _ _ _ _ _ _ =>
    have hf : s.inFlow=true := by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega
    exact .inr (fun hn _ => (by have hh := GrammarIndicatorTab.prepared_ad_flow hp hf; rw [hh] at hn; contradiction))

lemma boundary_dq_stamp {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : c≠'#') (hstruct : scanNextToken_dispatchStructural p c=.ok none) : DQStamp p c := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs hc
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline⟩
  | directive hm hz _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    exact nonDQ_stamp (by decide) (by decide)
  | start hm hblank _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    have hc' := prepared_corr path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
    have hcol : p.col=0 := hc'.col_eq.symm
    have hmark := marker_start_test hc' hblank
    simp [scanNextToken_dispatchStructural,hf,hcol,hmark,pure,Except.pure] at hstruct
  | finish hm hblank _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    exact nonDQ_stamp (by decide) (by decide)
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q := ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin hb.hash
      (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList))
      (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor)
    rcases body_dq_stamp hm path hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,hb.hash,bare_end_anchor hbody⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor⟩

/-- Two of the three reasons for scanner leaf 25's rejection are
universally excluded on all actual original grammar members. -/
lemma member_dq_stamp {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hstruct : scanNextToken_dispatchStructural p c=.ok none) : DQStamp p c := by
  have hc := member_preprocess_nonhash hm path hp
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_dq_stamp hm path hp ht he hb hc hstruct
  | body hdoc _ _ hcur ht he hsub =>
    rcases body_dq_stamp hm path hcur hp hc with hd|hn
    · exact boundary_dq_stamp hm path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc⟩ hc hstruct
    · exact hn

/-- Scanner leaf 25 is universally excluded, without assuming leaf 26. -/
lemma scan25 : L4YAML.Tests.Guards.IffGapCensus.ScansAt 25 := by
  intro i e herr he hm
  obtain ⟨s,path,hx⟩ := refusal_local herr
  rcases hx with hx|⟨hn,hx⟩
  · have hi : IndicatorError e := by unfold IndicatorError; omega
    obtain ⟨p,c,hr,hb⟩ := (step_split hm path hx).2.2 hi
    have hz := block_depth hm path hx hr hb
    rcases site hi hb hz with ⟨_,hg,_,hc⟩|⟨hc,hv,⟨h26,_,hl⟩|⟨h42,hs⟩⟩
    · have hstamp := member_dq_stamp hm path hr.1 hr.2.2.2.1 hz hg
      have hprops := member_property_marker hm path hr.1 hr.2.2.2.1 hz hg
      rcases hc with h|h|h
      · exact hstamp h
      · rw [hprops.1] at h; contradiction
      · rw [hprops.2] at h; contradiction
    · omega
    · omega
  · have := end_support hm path (GrammarLayoutStreamRun.stream_eof hm path hn) hn hx
    omega


open L4YAML.Tests.Guards.GrammarKeyStampReplay L4YAML.Tests.Guards.GrammarKeyLineWitness

lemma native_same_source_line {v p : ScannerState} {a q : SurfPos}
    (hv : ScannerSurfCorr v a) (hp : ScannerSurfCorr p q) (hin : p.input=v.input)
    (hlin : LineSpan a q) : p.line=v.line := by
  obtain ⟨pre,hpre,_⟩ := hv.input_prefix
  obtain ⟨mid,hm,hn,_⟩ := hlin
  have hpc : p.input.toList=(pre++mid)++q.chars := by rw [hin,hpre,hm,List.append_assoc]
  have h1 := (hv.line_col pre hpre).2.2.2.1
  have h2 := (hp.line_col _ hpc).2.2.2.1
  rw [lineBreaks_append_noBreak pre _ hn] at h2
  omega

lemma held_key_stamp_clear {i : String} {s p : ScannerState} {A : Warrant}
    {key q b : SurfPos} {c : Char} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    {colon : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hk : TImplicitKey key colon ev) (hlin : LineSpan key q)
    (hor : EntryOriginIn i A key) (henv : WindowEnv i b A) (hhist : KeyHistory i s A key) :
    (adOf p).implicitValueLine≠some (adOf p).line := by
  obtain ⟨u,v,d,hu,hv,hcv,hbu,hstamp⟩ := hhist
  have hstop := nsP_sepStop ((key_head hk).mono (fun _ _ => flowP_ns))
  have hne : key.chars≠[] := by
    have hlen := (implicit_key_requirements hk).2.2
    intro he; rw [he] at hlen; simp at hlen
  have hclear := entry_stamp_clear hm hu hv hcv hbu hstop hor hne henv
  have hin := ((L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)).trans
    ((L4YAML.Proofs.TabIndentBridge.preprocess_input hv).trans (prefix_input hu)).symm
  have hline := native_same_source_line hcv hc hin hlin
  have hpre := preprocess_preserves_implicitValueLine _ _ _ hp
  have hvpre := preprocess_preserves_implicitValueLine _ _ _ hv
  have hpl : (adOf p).line=p.line := by unfold adOf; split <;> rfl
  have hvl : (adOf v).line=v.line := by unfold adOf; split <;> rfl
  have hps : (adOf p).implicitValueLine=s.implicitValueLine := by unfold adOf; split <;> exact hpre
  have hvs : (adOf v).implicitValueLine=u.implicitValueLine := by unfold adOf; split <;> exact hvpre
  rw [hps,hstamp,hpl,hline,←hvs,←hvl]
  exact hclear

def ColonStamp (p : ScannerState) (c : Char) : Prop :=
  (adOf p).inFlow=false → c=':' → isValueCandidate (adOf p)=true →
    (adOf p).implicitValueLine≠some (adOf p).line

lemma key_fragment_colon_stamp {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r)
    (hsel : isValueCandidate (adOf p)=true) : False := by
  have hstop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
  have hh := prepared_head path hp hb.aligned hstop (by decide)
  have hcorr := prepared_corr path hp hb.aligned hstop (by decide)
  cases hprod with
  | ordinary ho _ _ => exact GrammarBlockColonLine.ordinary_no_colon ho.source hh
  | plain h _ => exact GrammarBlockColonLine.plain_no_candidate (n:=0) (ctx:=.blockKey) h hh hcorr (native_outside hb.depth hp) hsel

lemma productive_colon_stamp {i : String} {s p : ScannerState} {A B : Warrant}
    {m n : Option SurfPos} {b q r : SurfPos} {c : Char}
    (hm : Member i) (henv : WindowEnv i b A) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hb : AtBoundary i s A q)
    (hprod : SProductive i A B m n q r) : ColonStamp p c := by
  intro hf hchar hsel
  subst c
  have hstop := productive_sepStop hprod.source
  have hh := prepared_head path hp hb.aligned (skipSep_stop hstop) (by decide)
  have hc := prepared_corr path hp hb.aligned (skipSep_stop hstop) (by decide)
  cases hprod with
  | ordinary ho _ _ => exact (GrammarBlockColonLine.ordinary_no_colon ho.source hh).elim
  | nodePlain _ _ h _ _ _ _ =>
    exact (GrammarBlockColonLine.plain_no_candidate (ctx:=.flowOut) h hh hc (native_outside hb.depth hp) hsel).elim
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; simp at hh
  | dash _ _ hl _ _ | question _ _ hl _ _ => cases hl; simp at hh
  | explicitColon hor _ hl _ _ _ _ | emptyColon hor _ hl _ _ _ =>
    exact entry_stamp_clear hm path hp hc hb hstop hor (by cases hl; simp) henv
  | implicitPair hor _ hk _ _ _ _ =>
    exact entry_stamp_clear hm path hp hc hb hstop hor (by
      have hlen := (implicit_key_requirements hk).2.2
      intro h; rw [h] at hlen; simp at hlen) henv

lemma body_colon_stamp {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    AtBoundary i s (RootEnv b) e ∨ ColonStamp p c := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled_window hlin hb hphase hsrc henv with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,hw,_⟩
    · exact .inl hd
    · exact .inr (productive_colon_stamp hm hw path hp hba hprod)
  | flow ht _ hl _ _ _ =>
    have hf : s.inFlow=true := by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega
    exact .inr (fun hn _ _ => (by have hh := GrammarIndicatorTab.prepared_ad_flow hp hf; rw [hh] at hn; contradiction))
  | key hk hcolon hl hb hmode hline hprog ht hhash hkeysrc henv hor _ hhist =>
    right
    intro hf hchar hsel
    subst c
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (GrammarLicensedExecution.lit_sepStop hl (by decide))
      have hcorr := prepared_corr path hp hbc.aligned hstop (by decide)
      exact held_key_stamp_clear hm path hp hcorr hk hlin hor henv hhist
    · exact (key_fragment_colon_stamp path hp hba hprod hsel).elim
  | keyFlow _ _ _ ht _ hLayout _ _ _ _ _ _ _ _ _ =>
    have hf : s.inFlow=true := by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega
    exact .inr (fun hn _ _ => (by have hh := GrammarIndicatorTab.prepared_ad_flow hp hf; rw [hh] at hn; contradiction))

lemma boundary_colon_stamp {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : c≠'#') (hstruct : scanNextToken_dispatchStructural p c=.ok none) : ColonStamp p c := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs hc
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline⟩
  | directive hm hz _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    exact fun _ he _ => by contradiction
  | start hm hblank _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    have hc' := prepared_corr path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    have hf : p.inFlow=false := by simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
    have hcol : p.col=0 := hc'.col_eq.symm
    have hmark := marker_start_test hc' hblank
    simp [scanNextToken_dispatchStructural,hf,hcol,hmark,pure,Except.pure] at hstruct
  | finish hm hblank _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) hc
    simp at hh; subst c
    exact fun _ he _ => by contradiction
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q := ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin hb.hash
      (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList))
      (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor)
    rcases body_colon_stamp hm path hcur hp with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,hb.hash,bare_end_anchor hbody⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor⟩


lemma member_colon_stamp {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hstruct : scanNextToken_dispatchStructural p c=.ok none) : ColonStamp p c := by
  have hc := member_preprocess_nonhash hm path hp
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_colon_stamp hm path hp ht he hb hc hstruct
  | body hdoc _ _ hcur ht he hsub =>
    rcases body_colon_stamp hm path hcur hp with hd|hn
    · exact boundary_colon_stamp hm path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc⟩ hc hstruct
    · exact hn

lemma stamp_closed : StampOnly := by
  intro i s p c hm path hr hf hd
  rcases hd with hd|⟨hc,hv⟩
  · exact member_dq_stamp hm path hr.1 hr.2.2.2.1 hf hd
  · exact member_colon_stamp hm path hr.1 hr.2.2.2.1 hf hc hv

lemma scan26 : ScansAt 26 := StreamSites.supports (line_history_iff_stamp.mpr stamp_closed) 26 (.inr rfl)

end L4YAML.Tests.Guards.GrammarHistorySelection
