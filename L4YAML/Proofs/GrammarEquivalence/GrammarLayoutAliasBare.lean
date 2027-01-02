module
public import L4YAML.Proofs.GrammarEquivalence.GrammarAliasBare
public import L4YAML.Proofs.GrammarEquivalence.QuotedFloorWalk
public import L4YAML.Proofs.GrammarEquivalence.QuotedTabWalk
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyStreamRun
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalScalarAccept

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarPropertyBodyRun L4YAML.Tests.Guards.GrammarBlockPropertyStreamPlan
open L4YAML.Tests.Guards.GrammarPropertyStreamRun L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram
open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarLayoutRole
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor (RootEnv)
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarRenewalQuote (prepared_corr)
open L4YAML.Tests.Guards.GrammarRenewalBlockHead (prepared_head)
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarQuoteAcceptance
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarBlockPropertyHistory L4YAML.Tests.Guards.GrammarAliasBare
namespace L4YAML.Tests.Guards.GrammarLayoutAliasBare

def Safe (p : ScannerState) (c : Char) : Prop :=
  ∀ e, scanNextToken_dispatchContent (adOf p) c=.error e → e.ctorIdx≠36

def AliasChar (c : Char) : Prop := c='*'
lemma not_hash {c : Char} (h : AliasChar c) : c≠'#' := by rcases h with rfl; decide
lemma plain_not_alias {n : Nat} {ctx : YamlContext} {q r : SurfPos} {c : Char}
    (h : SNsPlain n ctx q r) (hh : q.chars.head?=some c) (hc : AliasChar c) : False := by
  obtain ⟨d,cs,hq,hf⟩ := plain_facts h
  rw [hq] at hh; simp at hh; exact hf.noAlias (hh.trans hc)

lemma alias_dispatch_safe {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hg : SCNsAliasNode q r) (ht : TrailingEnd r)
    (ha : (∀ v, lastRealToken? s.tokens=some v → v.val.isNodeProperty=false) ∨ KeyFollow r)
    {e : ScanError} (he : scanNextToken_dispatchContent s '*'=.error e) : e.ctorIdx≠36 := by
  obtain ⟨t,hscan,hclose⟩ := alias_raw_close hc hg ht ha
  change (if lastTokenIsNodeProperty s || !propertyFollowerOk (anchorNameEnd s) then
    .error (.invalidNodeProperties '*' s.line s.col)
    else if !(s.definedAnchors.any (· == (collectAnchorNameLoop s.advance "" (s.inputEnd-s.advance.offset)).fst)) then
      .error (.undefinedAlias _ s.currentPos.line s.currentPos.col)
    else do
      let s' ← scanAnchorOrAlias s false
      validateAliasClose s'
      return s') = .error e at he
  split at he
  · cases he; simp [ScanError.ctorIdx]
  · split at he
    · cases he; simp [ScanError.ctorIdx]
    · simp [hscan,hclose,bind,Except.bind,pure,Except.pure] at he

lemma key_safe {i : String} {s p : ScannerState} {A : Warrant} {key q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive key q r) (hc : AliasChar c) : Safe p c := by
  have hsrc := KeyProductive.source (A:=A) hprod
  have hstop := skipSep_stop (productive_sepStop hsrc)
  have hh := prepared_head path hp hb.aligned hstop (not_hash hc)
  have hcorr := ad_corr (prepared_corr path hp hb.aligned hstop (not_hash hc))
  cases hprod with
  | plain hg _ => exact (plain_not_alias (n:=0) (ctx:=.blockKey) hg hh hc).elim
  | ordinary ho _ _ =>
    cases ho with
    | tag h _ _ _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; simp_all [AliasChar]
    | anchor h _ _ => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; simp_all [AliasChar]
    | alias h ht _ _ hfollow =>
      have he : q.chars.head?=some '*' := by obtain ⟨_,_,rfl⟩ := alias_head h; rfl
      rw [he] at hh; cases hh
      exact fun e he => alias_dispatch_safe hcorr h ht (.inr hfollow) he
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; simp_all [AliasChar]
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; simp_all [AliasChar]
    | single h _ _ =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hh; simp_all [AliasChar]
    | double h _ =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hh; simp_all [AliasChar]

lemma productive_safe {i : String} {s p : ScannerState} {A B : Warrant} {m n : Option SurfPos} {b q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : SProductive i A B m n q r) (henv : WindowEnv i b A) (hc : AliasChar c) : Safe p c := by
  have hstop := skipSep_stop (productive_sepStop hprod.source)
  have hh := prepared_head path hp hb.aligned hstop (not_hash hc)
  have hcorr := prepared_corr path hp hb.aligned hstop (not_hash hc)
  cases hprod with
  | ordinary ho _ _ =>
    cases ho with
    | tag _ _ h _ _ _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; simp_all [AliasChar]
    | anchor _ _ h _ _ => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; simp_all [AliasChar]
    | alias ha _ h ht _ hfirst =>
      have he : q.chars.head?=some '*' := by obtain ⟨_,_,rfl⟩ := alias_head h; rfl
      rw [he] at hh; cases hh
      exact fun e he => alias_dispatch_safe (ad_corr hcorr) h ht (.inl (by
        have hn := armed_no_previous_property path hp (owner_start_armed hb ha henv hfirst)
        unfold adOf; split <;> exact hn)) he
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; simp_all [AliasChar]
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; simp_all [AliasChar]
    | single _ _ h _ _ =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hh; simp_all [AliasChar]
    | double _ _ h _ =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hh; simp_all [AliasChar]
  | nodePlain _ _ h _ _ _ _ => exact (plain_not_alias (ctx:=.flowOut) h hh hc).elim
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; simp at hh; simp_all [AliasChar]
  | dash _ _ h _ _ _ | question _ _ h _ _ _ | explicitColon _ _ h _ _ _ _ | emptyColon _ _ h _ _ _ => cases h; simp at hh; simp_all [AliasChar]
  | implicitPair _ _ hk hcol hplan hl _ _ =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hhead := prepared_head path hp hbc.aligned hstop (not_hash hc)
      cases hl; simp at hhead; simp_all [AliasChar]
    · exact key_safe path hp hba hkey hc



lemma flow_safe {i : String} {s p : ScannerState} {f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (_h : FlowReceipt i s f)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : AliasChar c) : Safe p c := by
  subst c
  have had := adOf_flow_prep path hf hp
  have hpf : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [preprocess_preserves_flowLevel _ _ _ hp]
  intro e he
  rw [had] at he
  change (if lastTokenIsNodeProperty p || !propertyFollowerOk (anchorNameEnd p) then
    .error (.invalidNodeProperties '*' p.line p.col)
    else if !(p.definedAnchors.any (· == (collectAnchorNameLoop p.advance "" (p.inputEnd-p.advance.offset)).fst)) then
      .error (.undefinedAlias _ p.currentPos.line p.currentPos.col)
    else do
      let s' ← scanAnchorOrAlias p false
      validateAliasClose s'
      return s') = .error e at he
  split at he
  · cases he; simp [ScanError.ctorIdx]
  · split at he
    · cases he; simp [ScanError.ctorIdx]
    · cases hs : scanAnchorOrAlias p false with
      | error err =>
        have he' : err=e := by simpa [hs,bind,Except.bind] using he
        rw [←he']
        unfold scanAnchorOrAlias at hs
        simp only [] at hs
        split at hs
        · cases hs; simp [ScanError.ctorIdx]
        · cases hs
      | ok t =>
        have hf' : t.inFlow=true := by
          unfold ScannerState.inFlow at *
          rw [L4YAML.Proofs.ScannerCorrectness.scanAnchorOrAlias_preserves_flowLevel _ _ _ hs]
          exact hpf
        simp [hs,validateAliasClose,hf',bind,Except.bind,pure,Except.pure] at he


lemma body_next_safe {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : AliasChar c) :
    AtBoundary i s (RootEnv b) e ∨ Safe p c := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled_window hlin hb hphase hsrc henv with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,henv',_⟩
    · exact .inl hd
    · exact .inr (productive_safe path hp hba hprod henv' hc)
  | flow ht _ hl _ _ _ =>
    exact .inr (flow_safe path (by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega) hl.1 hp hc)
  | key hk hcolon hl hb hm hline hprog ht hhash hkeysrc henv _ _ =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hh := prepared_head path hp hbc.aligned hstop (not_hash hc)
      cases hl; simp at hh; simp_all [AliasChar]
    · exact .inr (key_safe path hp hba hprod hc)
  | keyFlow _ _ _ ht _ hLayout _ _ _ _ _ _ _ _ _ =>
    exact .inr (flow_safe path (by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega) hLayout hp hc)

lemma boundary_safe {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : AliasChar c) : Safe p c := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs (not_hash hc)
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline,by rw [←he]; exact hb.landing⟩
  | directive hm _ _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) (not_hash hc)
    simp at hh; simp_all [AliasChar]
  | start hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (not_hash hc)
    simp at hh; simp_all [AliasChar]
  | finish hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (not_hash hc)
    simp at hh; simp_all [AliasChar]
  | @body q r f ev hbody hcompleted hfollow ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2.1 hlin hb.hash (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor path hb.aligned (hb.root rfl).2.1 (hb.root rfl).2.2)
    rcases body_next_safe path hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,hb.hash,bare_end_anchor hbody,.inr hfollow⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor,hb.landing⟩

lemma member_alias_bare_safe {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : AliasChar c) : Safe p c := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_safe path hp ht he hb hc
  | body hdoc _ _ hcur ht he hsub hfollow =>
    rcases body_next_safe path hcur hp hc with hd|hn
    · exact boundary_safe path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc,.inr hfollow⟩ hc
    · exact hn
end L4YAML.Tests.Guards.GrammarLayoutAliasBare
