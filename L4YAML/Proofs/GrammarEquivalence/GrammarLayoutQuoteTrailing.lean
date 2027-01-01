module
public import L4YAML.Proofs.GrammarEquivalence.GrammarQuoteTrailing
public import L4YAML.Proofs.GrammarEquivalence.QuotedFloorWalk
public import L4YAML.Proofs.GrammarEquivalence.QuotedTabWalk
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutStreamRun
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalScalarAccept

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLayoutBodyRun L4YAML.Tests.Guards.GrammarLayoutStreamPlan
open L4YAML.Tests.Guards.GrammarLayoutStreamRun L4YAML.Tests.Guards.GrammarLayoutKeyProgram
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
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar)
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarQuoteAcceptance
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (adOf_flow_prep)
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.GrammarEntryOrigin
namespace L4YAML.Tests.Guards.GrammarLayoutQuoteTrailing

def Safe (p : ScannerState) (c : Char) : Prop :=
  ∀ e, scanNextToken_dispatchContent (adOf p) c=.error e → e.ctorIdx≠30

lemma not_hash {c : Char} (h : QuoteChar c) : c≠'#' := by rcases h with rfl|rfl <;> decide
lemma plain_not_quote {n : Nat} {ctx : YamlContext} {q r : SurfPos} {c : Char}
    (h : SNsPlain n ctx q r) (hh : q.chars.head?=some c) (hc : QuoteChar c) : False := by
  obtain ⟨d,cs,hq,hf⟩ := plain_facts h
  rw [hq] at hh; simp at hh; subst c; exact hf.noQuote hc

lemma quote_col {q r : SurfPos} {n : Nat} {ctx : YamlContext}
    (h : SCDoubleQuoted n ctx q r) : 0<r.col := by
  cases h; cases ‹GLit '"' _ r›; simp
lemma squote_col {q r : SurfPos} {n : Nat} {ctx : YamlContext}
    (h : SCSingleQuoted n ctx q r) : 0<r.col := by
  cases h; cases ‹GLit '\'' _ r›; simp


lemma dq_dispatch_safe {s : ScannerState} {q r : SurfPos} {n : Nat} {c : YamlContext}
    (hc : ScannerSurfCorr s q) (hp : s.peek?=some '"') (hg : SCDoubleQuoted n c q r)
    (ht : s.inFlow=false → L4YAML.Proofs.Acceptance.TrailingOk r.chars)
    {e : ScanError} (he : scanNextToken_dispatchContent s '"'=.error e) : e.ctorIdx≠30 := by
  cases hs : scanDoubleQuoted s with
  | ok t => simp [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] at he
  | error err =>
    have h : err=e := by simpa [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] using he
    subst e
    have hok := GrammarQuoteTrailing.double_safe (tc:=true) hc hp hg ht
    have hn := hok.ok _ hs
    cases err <;> simp_all [GrammarQuoteTrailing.RaisedBut, ScanError.ctorIdx]

lemma sq_dispatch_safe {s : ScannerState} {q r : SurfPos} {n : Nat} {c : YamlContext}
    (hc : ScannerSurfCorr s q) (hp : s.peek?=some '\'') (hg : SCSingleQuoted n c q r) (hn : NotQuote r)
    (ht : s.inFlow=false → L4YAML.Proofs.Acceptance.TrailingOk r.chars)
    {e : ScanError} (he : scanNextToken_dispatchContent s '\''=.error e) : e.ctorIdx≠30 := by
  cases hs : scanSingleQuoted s with
  | ok t => simp [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] at he
  | error err =>
    have h : err=e := by simpa [scanNextToken_dispatchContent,hs,bind,Except.bind,pure,Except.pure] using he
    subst e
    have hok := GrammarQuoteTrailing.single_safe (tc:=true) hc hp hg hn ht
    have hh := hok.ok _ hs
    cases err <;> simp_all [GrammarQuoteTrailing.RaisedBut, ScanError.ctorIdx]

lemma key_safe {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r) (hc : QuoteChar c) : Safe p c := by
  have hsrc := KeyProductive.source (A:=A) hprod
  have hstop := skipSep_stop (productive_sepStop hsrc)
  have hh := prepared_head path hp hb.aligned hstop (not_hash hc)
  have hcorr := ad_corr (prepared_corr path hp hb.aligned hstop (not_hash hc))
  cases hprod with
  | plain hg _ => exact (plain_not_quote (n:=0) (ctx:=.blockKey) hg hh hc).elim
  | ordinary ho _ _ =>
    cases ho with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; simp [QuoteChar] at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; simp [QuoteChar] at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; simp [QuoteChar] at hc
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; simp [QuoteChar] at hc
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; simp [QuoteChar] at hc
    | single h hn ht =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hh; cases hh
      exact fun e he => sq_dispatch_safe hcorr (by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp) h hn (fun _ => ht (squote_col h)) he
    | double h ht =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hh; cases hh
      exact fun e he => dq_dispatch_safe hcorr (by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp) h (fun _ => ht (quote_col h)) he

lemma productive_safe {i : String} {s p : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : SProductive i A B m n q r) (hc : QuoteChar c) : Safe p c := by
  have hstop := skipSep_stop (productive_sepStop hprod.source)
  have hh := prepared_head path hp hb.aligned hstop (not_hash hc)
  have hcorr := prepared_corr path hp hb.aligned hstop (not_hash hc)
  cases hprod with
  | ordinary ho _ _ =>
    cases ho with
    | tag _ _ h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; simp [QuoteChar] at hc
    | anchor _ _ h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; simp [QuoteChar] at hc
    | alias _ _ h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; simp [QuoteChar] at hc
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; simp [QuoteChar] at hc
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; simp [QuoteChar] at hc
    | single ha hcu h hn ht =>
      rename_i o
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hh; cases hh
      have hf := (prepared_floor_at_custody (hb.env _ ha) hcu hb.aligned hcorr hp).1
      have hcol := custody_ge hcu
      have hfloor : (adOf p).currentIndent < (o.floor : Int) := by
        unfold NativeFloor at hf
        omega
      have hpk : (adOf p).peek?=some '\'' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      exact fun e he => sq_dispatch_safe (ad_corr hcorr) hpk h hn (fun _ => ht (squote_col h)) he
    | double ha hcu h ht =>
      rename_i o
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hh; cases hh
      have hf := (prepared_floor_at_custody (hb.env _ ha) hcu hb.aligned hcorr hp).1
      have hcol := custody_ge hcu
      have hfloor : (adOf p).currentIndent < (o.floor : Int) := by
        unfold NativeFloor at hf
        omega
      have hpk : (adOf p).peek?=some '"' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      exact fun e he => dq_dispatch_safe (ad_corr hcorr) hpk h (fun _ => ht (quote_col h)) he
  | nodePlain _ _ h _ _ _ _ => exact (plain_not_quote (ctx:=.flowOut) h hh hc).elim
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; simp at hh; subst c; simp [QuoteChar] at hc
  | dash _ _ h _ _ | question _ _ h _ _ | explicitColon _ _ h _ _ _ _ | emptyColon _ _ h _ _ _ => cases h; simp at hh; subst c; simp [QuoteChar] at hc
  | implicitPair _ _ hk hcol hplan hl _ =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hhead := prepared_head path hp hbc.aligned hstop (not_hash hc)
      cases hl; simp at hhead; subst c; simp [QuoteChar] at hc
    · exact key_safe path hp hba hkey hc



lemma flow_safe {i : String} {s p : ScannerState} {f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow=true) (h : NativeLayout i s f)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c) : Safe p c := by
  obtain ⟨src⟩ := selected path hf h hp
  obtain ⟨n,q,r,u,v,w,k,hi,hq,hcorr,halign,hbyte,hrole,hreal,hfrag,hrest⟩ := src
  have had := adOf_flow_prep path hf hp
  have hci := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le hp (bundle_of_prefix path).mono (bundle_of_prefix path).base
  have hfloor : (adOf p).currentIndent < (n:Int) := by rw [had]; omega
  have hpk := preprocess_peek_eq s p c hp
  generalize hstack : s.flowStack.toList.reverse=stack at hfrag
  cases hfrag with
  | seqOpen hl _ | seqClose hl _ | mapOpen hl _ | mapClose hl _ => cases hl; simp at hbyte; subst c; simp [QuoteChar] at hc
  | neutral hr hn hsig =>
    cases hr with
    | sep _ => exact (hsig rfl).elim
    | plain h _ _ => exact (plain_not_quote h hbyte hc).elim
    | comma hl | question hl _ | colon hl _ | gluedColon hl => cases hl; simp at hbyte; subst c; simp [QuoteChar] at hc
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hbyte; subst c; simp [QuoteChar] at hc
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hbyte; subst c; simp [QuoteChar] at hc
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hbyte; subst c; simp [QuoteChar] at hc
    | quotedSingle h hnot ht =>
      have he : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      rw [he] at hbyte; cases hbyte
      exact fun e he => sq_dispatch_safe (ad_corr hcorr) (by rwa [had]) h hnot (fun hz => by
        have hhf : (adOf p).inFlow=true := by
          rw [had]; unfold ScannerState.inFlow at *
          rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
        rw [hhf] at hz; cases hz) he
    | quotedDouble h ht =>
      have he : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      rw [he] at hbyte; cases hbyte
      exact fun e he => dq_dispatch_safe (ad_corr hcorr) (by rwa [had]) h (fun hz => by
        have hhf : (adOf p).inFlow=true := by
          rw [had]; unfold ScannerState.inFlow at *
          rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hf
        rw [hhf] at hz; cases hz) he

lemma body_next_safe {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c) :
    AtBoundary i s (RootEnv b) e ∨ Safe p c := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled hlin hb hphase hsrc henv.source with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,_,_⟩
    · exact .inl hd
    · exact .inr (productive_safe path hp hba hprod hc)
  | flow ht _ hl _ _ _ =>
    exact .inr (flow_safe path (by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega) hl.1 hp hc)
  | key hk hcolon hl hb hm hline hprog ht hhash hkeysrc henv _ _ =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hh := prepared_head path hp hbc.aligned hstop (not_hash hc)
      cases hl; simp at hh; subst c; simp [QuoteChar] at hc
    · exact .inr (key_safe path hp hba hprod hc)
  | keyFlow _ _ _ ht _ hLayout _ _ _ _ _ _ _ _ _ =>
    exact .inr (flow_safe path (by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega) hLayout hp hc)

lemma boundary_safe {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : QuoteChar c) : Safe p c := by
  induction ht with
  | @nil ready q =>
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    have hh := prepared_head path hp hb.aligned hs (not_hash hc)
    rw [hend] at hh; cases hh
  | trivia hsub he hline _ ih => exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline⟩
  | directive hm _ _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hm
    subst d
    have hh := prepared_head path hp hb.aligned (by rfl) (not_hash hc)
    simp at hh; subst c; simp [QuoteChar] at hc
  | start hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (not_hash hc)
    simp at hh; subst c; simp [QuoteChar] at hc
  | finish hm _ _ _ =>
    cases hm
    have hh := prepared_head path hp hb.aligned (by rfl) (not_hash hc)
    simp at hh; subst c; simp [QuoteChar] at hc
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin hb.hash (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor)
    rcases body_next_safe path hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,hb.hash,bare_end_anchor hbody⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor⟩

lemma member_quote_safe {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : QuoteChar c) : Safe p c := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_safe path hp ht he hb hc
  | body hdoc _ _ hcur ht he hsub =>
    rcases body_next_safe path hcur hp hc with hd|hn
    · exact boundary_safe path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc⟩ hc
    · exact hn
end L4YAML.Tests.Guards.GrammarLayoutQuoteTrailing
