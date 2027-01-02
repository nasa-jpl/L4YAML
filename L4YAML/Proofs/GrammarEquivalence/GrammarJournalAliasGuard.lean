module
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalStreamRun

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarAnchorJournal
open L4YAML.Tests.Guards.GrammarJournalNativeFlow
open L4YAML.Tests.Guards.GrammarJournalBodyRun
open L4YAML.Tests.Guards.GrammarJournalSchedule
open L4YAML.Tests.Guards.GrammarJournalScheduleNative
open L4YAML.Tests.Guards.GrammarJournalKeyProgram
open L4YAML.Tests.Guards.GrammarJournalStreamPlan
open L4YAML.Tests.Guards.GrammarJournalStreamRun
open L4YAML.Tests.Guards.GrammarLayoutStreamRun (RStreamBoundary atLine_anchor bare_end_anchor doc_window_end_anchor)
open L4YAML.Tests.Guards.GrammarLayoutScheduleNative (WindowEnv)
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarLayoutBodyRun (cursor_hash)
open L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarHashReady L4YAML.Tests.Guards.GrammarHashReceipts
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
namespace L4YAML.Tests.Guards.GrammarJournalAliasGuard

def AliasGuard (p : ScannerState) : Prop :=
  (adOf p).definedAnchors.any (· == nativeName (adOf p))=true

lemma wf_prefix {env : Env} {ev tail : List Event} (h : WellFormedFrom env (ev++tail)) :
    WellFormedFrom env ev := by
  induction ev generalizing env with
  | nil => trivial
  | cons e rest ih =>
    cases e <;> simp only [List.cons_append,WellFormedFrom] at h ⊢
    all_goals first | exact ih h | exact ⟨h.1,ih h.2⟩

lemma lex_alias {s p : ScannerState} {q r : SurfPos} {env : Env} {tail : List Event}
    (hp : scanNextToken_preprocess s=.ok (some (p,'*'))) (hc : ScannerSurfCorr p q)
    (h : SCNsAliasNode q r) (hw : WellFormedFrom env (aliasEvents (span q r)++tail))
    (ha : AnchorsCovered env s) : AliasGuard p := by
  have he := (name_alias_event (ad_corr hc) h).1
  rw [he] at hw
  exact alias_guard_of_covered_source hp hc ⟨h,he.symm⟩ hw ha

lemma plain_no_star {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SNsPlain n c q r) (hh : q.chars.head?=some '*') : False := by
  obtain ⟨_,hf,_⟩ := plain_steps h
  cases hf with
  | nonIndicator ch rest col _ hi => simp at hh; subst ch; exact hi (by decide)
  | dashSafe _ _ _ _ | colonSafe _ _ _ _ | questionSafe _ _ _ _ => simp at hh

lemma key_alias_guard {i : String} {s p : ScannerState} {A : Warrant} {key q colon after : SurfPos}
    {env : Env} {ev tail : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hline : LineSpan key q)
    (hprog : KeyProgram q colon ev) (hl : GLit ':' colon after)
    (hp : scanNextToken_preprocess s=.ok (some (p,'*')))
    (hw : WellFormedFrom env (ev++tail)) (ha : AnchorsCovered env s) : AliasGuard p := by
  rcases key_next hprog hb hline with ⟨hbc,_,_⟩|⟨a,r,now,later,hba,_,hev,hprod,hrest⟩
  · obtain ⟨hco,hh⟩ := source_landing path hbc.aligned hp (by decide)
    rw [skipSep_stop (lit_sepStop hl (by decide))] at hh
    cases hl; simp at hh
  · have hstop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
    obtain ⟨hco,hh⟩ := source_landing path hba.aligned hp (by decide)
    rw [hstop] at hco hh
    rw [hev,List.append_assoc] at hw
    cases hprod with
    | plain hg hf => exact (plain_no_star (n:=0) (c:=.blockKey) hg hh).elim
    | ordinary h hs hb =>
      cases h with
      | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
      | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
      | alias h _ => exact lex_alias hp hco h hw ha
      | single h _ _ => cases h; cases ‹GLit '\'' a _›; simp at hh
      | double h _ => cases h; cases ‹GLit '"' a _›; simp at hh
      | seq h _ _ => cases h <;> cases ‹GLit '[' a _› <;> simp at hh
      | map h _ _ => cases h <;> cases ‹GLit '{' a _› <;> simp at hh

lemma productive_alias_guard {floor : Nat} {i : String} {s p : ScannerState} {A B : Warrant}
    {m n : Option SurfPos} {q r : SurfPos} {env : Env} {ev tail : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hprod : SProductive i A B m n q r ev floor)
    (hp : scanNextToken_preprocess s=.ok (some (p,'*')))
    (hw : WellFormedFrom env (ev++tail)) (ha : AnchorsCovered env s) : AliasGuard p := by
  have hstop := skipSep_stop (productive_sepStop hprod.source)
  obtain ⟨hco,hh⟩ := source_landing path hb.aligned hp (by decide)
  rw [hstop] at hco hh
  cases hprod with
  | ordinary ho _ _ =>
    cases ho with
    | tag _ _ h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
    | anchor _ _ h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
    | alias _ _ h _ => exact lex_alias hp hco h hw ha
    | single _ _ h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh
    | double _ _ h _ => cases h; cases ‹GLit '"' q _›; simp at hh
    | seq _ _ h _ _ => cases h <;> cases ‹GLit '[' q _› <;> simp at hh
    | map _ _ h _ _ => cases h <;> cases ‹GLit '{' q _› <;> simp at hh
  | nodePlain _ _ hg _ _ _ _ => exact (plain_no_star (c:=.flowOut) hg hh).elim
  | literal _ _ hg _ _ _ => cases hg; simp at hh
  | folded _ _ hg _ _ _ => cases hg; simp at hh
  | dash _ _ hl _ _ | question _ _ hl _ _ | explicitColon _ _ hl _ _ _ _ | emptyColon _ _ hl _ _ _ =>
    cases hl; simp at hh
  | implicitPair _ _ hk hc _ hl _ =>
    exact key_alias_guard path hb (.refl _) (original_key_program hk hc) hl hp hw ha

lemma body_alias_guard {floor : Nat} {target : Warrant} {i : String} {s p : ScannerState}
    {b e : SurfPos} {env : Env} {ev tail : List Event}
    (path : ScanPrefix i s) (h : RCursor i s b e floor target ev)
    (hp : scanNextToken_preprocess s=.ok (some (p,'*')))
    (hw : WellFormedFrom env (ev++tail)) (ha : AnchorsCovered env s) :
    (AtBoundary i s target e ∧ ev=[]) ∨ AliasGuard p := by
  cases h with
  | block hb hphase hlin hhash hinput henv =>
    rcases next_scheduled_window hlin hb hphase hinput henv with ⟨hd,_,_,hev⟩|⟨C,D,k,l,a,r,now,later,hba,hpa,hev,hprod,hsrc,hsourceEnv,hrest⟩
    · exact .inl ⟨hd,hev⟩
    · rw [hev,List.append_assoc] at hw
      exact .inr (productive_alias_guard path hba hprod hp hw ha)
  | flow hc he hl ht hh hw' =>
    have hf : s.inFlow=true := by have h := collection_depth path hc; simp [ScannerState.inFlow]; omega
    exact .inr (flow_alias_guard path hf hl.1 hp (wf_prefix (by simpa [List.append_assoc] using hw)) ha)
  | key hk hc hl hb hm hline hprog ht hh hi he ho hf hy =>
    exact .inr (key_alias_guard path hb hline hprog hl hp (by simpa [List.append_assoc] using hw) ha)
  | keyFlow hk hc hl hcut he hLayout hPark hline hprog ht hh hi hw' ho hf hy =>
    have hf' : s.inFlow=true := by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    exact .inr (flow_alias_guard path hf' hLayout hp (wf_prefix (by simpa [List.append_assoc] using hw)) ha)

lemma boundary_alias_guard {i : String} {s p : ScannerState} {ready pending : Bool}
    {q f : SurfPos} {env : Env} {ev : List Event}
    (path : ScanPrefix i s) (plan : RStreamPlan ready pending q f ev)
    (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hp : scanNextToken_preprocess s=.ok (some (p,'*')))
    (hwf : WellFormedFrom env ev) (ha : AnchorsCovered env s) : AliasGuard p := by
  induction plan generalizing env with
  | nil =>
    obtain ⟨_,hh⟩ := source_landing path hb.aligned hp (by decide)
    simp [skipSep,hend,skip] at hh
  | trivia hsub he hline _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline⟩ hwf ha
  | begin ht ih =>
    exact ih (env:=env.reset) hend hb hwf (covered_reset env s)
  | directive hd hc ht _ =>
    obtain ⟨_,hh⟩ := source_landing path hb.aligned hp (by decide)
    cases hd.1 <;> simp [skipSep,skip] at hh
  | start hm hblank ht _ | startSilent hm hblank ht _ | finish hm hblank ht _ =>
    obtain ⟨_,hh⟩ := source_landing path hb.aligned hp (by decide)
    cases hm <;> simp [skipSep,skip] at hh
  | @body q r f ev1 ev2 hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root _) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv _) _ := ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hsub := (schedule_suffix hlin).trans hb.suffix
    rcases body_alias_guard path (RCursor.block (m:=none) hba (hb.root rfl).2 hlin hb.hash
      (hb.suffix.trans (behindMark_suffix i.toList)) (WindowEnv.root (hb.suffix.trans (behindMark_suffix i.toList)) hb.anchor)) hp hwf ha with ⟨hd,hev⟩|hguard
    · rw [hev] at hwf
      exact ih hend ⟨hd.depth,hd.aligned,by simp,hsub,hb.hash,bare_end_anchor hbody⟩ hwf ha
    · exact hguard
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor⟩ hwf ha

lemma alias_guard_universal {i : String} {s p : ScannerState}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,'*'))) : AliasGuard p := by
  obtain ⟨env,ev,h,hwf,ha⟩ := stream_cursor hm path
  cases h with
  | boundary hb ht he _ => exact boundary_alias_guard path ht he hb hp hwf ha
  | body hdoc hpos hinside hcur ht he hsub =>
    rcases body_alias_guard path hcur hp hwf ha with ⟨hd,hev⟩|hguard
    · rw [hev] at hwf
      exact boundary_alias_guard path ht he ⟨hd.depth,hd.aligned,by simp,hsub,GrammarLayoutBodyRun.cursor_hash path (cursor_erase hcur) hd.depth,doc_window_end_anchor hdoc⟩ hp hwf ha
    · exact hguard

end L4YAML.Tests.Guards.GrammarJournalAliasGuard
