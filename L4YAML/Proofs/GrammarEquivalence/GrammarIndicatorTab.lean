module
public import L4YAML.Proofs.GrammarEquivalence.GrammarColonTab
public import L4YAML.Proofs.GrammarEquivalence.ScalarTabContent
public import L4YAML.Proofs.GrammarEquivalence.GrammarDispatchChoice

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StructureCoupling L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.ScalarTabContent L4YAML.Tests.Guards.GrammarEntryTab
open L4YAML.Tests.Guards.GrammarColonTab
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLayoutBodyRun L4YAML.Tests.Guards.GrammarLayoutStreamRun
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase phase_ready)
open L4YAML.Tests.Guards.GrammarRenewalQuote (prepared_corr)
open L4YAML.Tests.Guards.GrammarRenewalBlockHead (prepared_head)
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarIndicatorTab

variable {tc : Bool}

instance blockEntryValidate_tab_ok : stcok_type% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; stcokw

lemma dash_tab_ok (p : ScannerState) (h : p.hasTabInPrecedingWhitespace=false) :
    Ok tc (scanBlockEntry p) := by
  unfold scanBlockEntry; simp only [h]; stcokw
  all_goals contradiction

lemma keyValidate_tab_ok (p : ScannerState) (h : p.hasTabInPrecedingWhitespace=false) :
    Ok tc (scanKeyValidate p) := by
  unfold scanKeyValidate; simp only [h]; stcokw
  all_goals contradiction

/-- Immediate post-marker source head agrees with the actual native
advance, even after token emission and stack preparation. -/
lemma corr_head_not_tab {p : ScannerState} {q : SurfPos} (hc : ScannerSurfCorr p q)
    (ht : NoTabAt q) : p.peek?≠some '\t' := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => rw [peek_none_of_corr hc]; simp
  | cons d tl =>
    rw [(peek_of_corr hc).1]
    exact ht

lemma question_tab_ok {p : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (hl : GLit '?' q r) (h : p.hasTabInPrecedingWhitespace=false)
    (ht : NoTabAt r) : Ok tc (scanKey p) := by
  have hv := keyValidate_tab_ok (tc:=tc) p h
  have ha : ScannerSurfCorr ((pushMappingIndent p p.col).emit .key).advance r := by
    cases hl
    exact advance_corr (emit_corr _ (pushMappingIndent_corr p _ hc _ (Int.natCast_nonneg _)) .key) (by decide) (by decide)
  have hb : ScannerSurfCorr (p.emit .key).advance r := by
    cases hl
    exact advance_corr (emit_corr _ hc .key) (by decide) (by decide)
  have hna := corr_head_not_tab ha ht
  have hnb := corr_head_not_tab hb ht
  unfold scanKey
  stcokw
  all_goals contradiction

instance valueValidate_tab_ok : stcok_type% scanValueValidate := by
  intros; unfold scanValueValidate; stcokw

lemma value_after_tab_ok {p : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (hl : GLit ':' q r) (h : (p.col:Int)≤p.currentIndent → NoTabAt r) :
    scanValueTabCheck (p.col:Int) p.currentIndent
      ((scanValuePrepare (scanValueClearKey p)).emit .value).advance=.ok () := by
  have ha : ScannerSurfCorr ((scanValuePrepare (scanValueClearKey p)).emit .value).advance r := by
    cases hl
    exact advance_corr (emit_corr _ (scanValuePrepare_corr _ _ (scanValueClearKey_corr _ _ hc)) .value)
      (by decide) (by decide)
  unfold scanValueTabCheck
  split
  · rename_i hh
    have hle : (p.col:Int)≤p.currentIndent := by simp only [Bool.and_eq_true,decide_eq_true_eq] at hh; exact hh.1
    have hn := corr_head_not_tab ha (h hle)
    split
    · contradiction
    · rfl
  · rfl

lemma value_tab_ok {p : ScannerState} {q r : SurfPos} (hc : ScannerSurfCorr p q)
    (hl : GLit ':' q r) (hi : scanValueIndentTabCheck (scanValueClearKey p)=.ok ())
    (h : (p.col:Int)≤p.currentIndent → NoTabAt r) : Ok tc (scanValue p) := by
  have ha := value_after_tab_ok hc hl h
  unfold scanValue
  simp only [hi,ha]
  stcokw


open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarBlockKeyParkedStep (ad_input)
open L4YAML.Tests.Guards.GrammarDispatchChoice
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.GrammarBlockPlainSource

lemma plain_dispatch_none (p : ScannerState) (c : Char) (hf : p.inFlow=false)
    (hcan : canStartPlainScalarBool c (p.peekAt? 1) p.inFlow=true) :
    scanNextToken_dispatchBlockIndicators p c=.ok none := by
  by_cases h : c='-' ∨ c='?' ∨ c=':'
  · cases hn : p.peekAt? 1 with
    | none => simp [canStartPlainScalarBool,h,hn] at hcan
    | some d =>
      have hb : isBlankBool d=false := by
        cases hw : isWhiteSpaceBool d <;> cases hl : isLineBreakBool d <;> simp_all [canStartPlainScalarBool,isBlankBool]
      simp [scanNextToken_dispatchBlockIndicators,hf,isBlockEntryCandidate,isKeyCandidate,isValueCandidate,hn,hb,bind,Except.bind,pure,Except.pure]
  · have hd : c≠'-' := fun e => h (.inl e)
    have hq : c≠'?' := fun e => h (.inr (.inl e))
    have hv : c≠':' := fun e => h (.inr (.inr e))
    simp [scanNextToken_dispatchBlockIndicators,hd,hq,hv,pure,Except.pure]

lemma nonindicator_tab_ok (p : ScannerState) (c : Char) (hd : c≠'-') (hq : c≠'?') (hv : c≠':') :
    Ok tc (scanNextToken_dispatchBlockIndicators p c) := by
  simp [scanNextToken_dispatchBlockIndicators,hd,hq,hv,pure,Except.pure]
  exact ok_ok _

lemma flow_value_tab_ok (p : ScannerState) (h : p.inFlow=true) : Ok tc (scanValue p) := by
  have hc : (scanValueClearKey p).inFlow=true := by
    unfold scanValueClearKey; split <;> (try split) <;> (try split) <;> exact h
  have h' : ((scanValuePrepare (scanValueClearKey p)).emit .value).advance.inFlow=true := by
    rw [L4YAML.Proofs.Acceptance.advance_inFlow]
    show decide (((scanValuePrepare (scanValueClearKey p)).emit .value).flowLevel > 0) = true
    simp only [ScannerState.emit, L4YAML.Proofs.Acceptance.scanValuePrepare_flowLevel,
      L4YAML.Proofs.Acceptance.scanValueClearKey_flowLevel]
    exact h
  unfold scanValue
  simp only [scanValueIndentTabCheck,hc,if_true,scanValueTabCheck,h',Bool.not_true,Bool.and_false,ite_false]
  stcokw
  all_goals simp_all

lemma flow_key_tab_ok (p : ScannerState) (h : p.inFlow=true) : Ok tc (scanKey p) := by
  have h' : (p.emit .key).advance.inFlow=true := by
    rw [L4YAML.Proofs.Acceptance.advance_inFlow]; exact h
  unfold scanKey
  simp only [h,Bool.not_true,Bool.false_eq_true,ite_false,h']
  stcokw
  all_goals simp_all

lemma flow_dispatch_tab_ok (p : ScannerState) (c : Char) (h : p.inFlow=true) :
    Ok tc (scanNextToken_dispatchBlockIndicators p c) := by
  have hv := flow_value_tab_ok (tc:=tc) p h
  have hk := flow_key_tab_ok (tc:=tc) p h
  unfold scanNextToken_dispatchBlockIndicators
  simp only [h,Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false]
  stcokw
  all_goals simp_all

lemma later_colon_no_tab {q r : SurfPos} (hl : GLit ':' q r) (h : LaterColonOk q) :
    NoTabAt r := by
  cases hl
  rename_i rest col
  cases rest with
  | nil => simp [NoTabAt]
  | cons d tl =>
    intro ht
    simp [NoTabAt] at ht
    subst d
    exact h rfl

lemma prepared_input {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    (adOf p).input=i := by
  rw [ad_input,(L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)]

lemma direct_value_tab {i : String} {s p : ScannerState} {A : Warrant}
    {q r : SurfPos} {m : Option SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hphase : NativePhase i s m)
    (hr : Ready m q) (hor : EntryOriginIn i A q) (hl : GLit ':' q r)
    (ht : ((adOf p).col:Int)≤(adOf p).currentIndent → NoTabAt r) :
    Ok tc (scanValue (adOf p)) := by
  have hq : q.chars≠[] := by cases hl; simp
  have hready := phase_ready path hphase hr hq
  have ha := ad_active (mode_prepare (.fresh rfl hready) hb.depth hp hc (.refl q))
  have hin := prepared_input path hp
  have ha' : Origin i (adOf p).simpleKey q := by rwa [←hin]
  exact value_tab_ok (ad_corr hc) hl (direct_colon_indent_clean (ad_corr hc) hin hor hq ha') ht

lemma map_origin_post_tab {i : String} {s p : ScannerState} {A : Warrant} {q r : SurfPos}
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hc : ScannerSurfCorr p q)
    (hb : AtBoundary i s A q) (hl : GLit ':' q r) (hmap : MapOrigin A q) :
    ((adOf p).col:Int)≤(adOf p).currentIndent → NoTabAt r := by
  intro hle
  cases hmap with
  | later h => exact later_colon_no_tab hl h
  | first ha hcu =>
    have hfloor := (prepared_floor_at_custody (hb.env _ ha) hcu hb.aligned hc hp).1
    have hge := custody_ge hcu
    rw [adOf_preserves_col,←hc.col_eq] at hle
    unfold NativeFloor at hfloor
    omega

lemma implicit_value_tab {i : String} {s p : ScannerState} {A : Warrant}
    {key q r : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hc : ScannerSurfCorr p q) (hk : TImplicitKey key q ev) (hl : GLit ':' q r)
    (ha : Active p key) (hor : EntryOriginIn i A key) (hsrc : key.chars <:+ i.toList) :
    Ok tc (scanValue (adOf p)) := by
  have hi := implicit_colon_indent_clean hk (ad_corr hc) (prepared_input path hp) hor hsrc (ad_active ha)
  have hright := implicit_colon_right_of_indent path hp hc hk ha
  exact value_tab_ok (ad_corr hc) hl hi (fun h => (by omega : False).elim)


open L4YAML.Tests.Guards.GrammarLayoutKeyProgram
open L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarBlockPlainOwnedReplay
open L4YAML.Tests.Guards.GrammarDocumentEndCut

lemma lift_dash {p : ScannerState} (h : Ok tc (scanBlockEntry p)) :
    Ok tc (scanNextToken_dispatchBlockIndicators p '-') := by
  unfold scanNextToken_dispatchBlockIndicators; stcokw
  all_goals simp_all

lemma lift_question {p : ScannerState} (h : Ok tc (scanKey p)) :
    Ok tc (scanNextToken_dispatchBlockIndicators p '?') := by
  unfold scanNextToken_dispatchBlockIndicators; stcokw
  all_goals simp_all

lemma lift_colon {p : ScannerState} (h : Ok tc (scanValue p)) :
    Ok tc (scanNextToken_dispatchBlockIndicators p ':') := by
  unfold scanNextToken_dispatchBlockIndicators; stcokw
  all_goals simp_all

lemma block_plain_tab {n : Nat} {ctx : YamlContext} {p : ScannerState} {q r : SurfPos} {c : Char}
    (hc : ScannerSurfCorr p q) (hh : q.chars.head?=some c) (hg : SNsPlain n ctx q r)
    (hf : (adOf p).inFlow=false) (hctx : inside ctx=false) :
    Ok tc (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  obtain ⟨a,hfirst,_⟩ := plain_steps hg
  have hn : PlainFirstOk false q a := by
    cases ctx <;> first | exact block_first_ok (by rfl) hfirst | contradiction
  have hcan := plain_first_can (ad_corr hc) hf hh hn
  rw [plain_dispatch_none _ _ hf hcan]
  exact ok_ok _

lemma key_productive_tab {i : String} {s p : ScannerState} {A : Warrant}
    {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hprod : KeyProductive q r) (hc : c≠'#') :
    Ok tc (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  have hs := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
  have hh := prepared_head path hp hb.aligned hs hc
  have hcorr := prepared_corr path hp hb.aligned hs hc
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
  cases hprod with
  | plain hg _ => exact block_plain_tab hcorr hh (n:=0) (ctx:=.blockKey) hg (ad_noflow hf) rfl
  | ordinary ho _ _ =>
    cases ho with
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | map h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | single h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | double h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)

lemma productive_tab {i : String} {s p : ScannerState} {A B : Warrant}
    {m n : Option SurfPos} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hphase : NativePhase i s m)
    (hprod : SProductive i A B m n q r) (hsrc : q.chars <:+ i.toList) (hc : c≠'#') :
    Ok tc (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  have hs := skipSep_stop (productive_sepStop hprod.source)
  have hh := prepared_head path hp hb.aligned hs hc
  have hcorr := prepared_corr path hp hb.aligned hs hc
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hb.depth]
  have hin := prepared_input path hp
  cases hprod with
  | ordinary ho _ _ =>
    cases ho with
    | tag _ _ h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | anchor _ _ h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | alias _ _ h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | single _ _ h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
    | double _ _ h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
  | nodePlain _ _ h _ _ _ _ => exact block_plain_tab hcorr hh (ctx:=.flowOut) h (ad_noflow hf) rfl
  | literal _ _ h _ _ _ | folded _ _ h _ _ _ => cases h; simp at hh; subst c; exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
  | dash hor _ hl hb' _ =>
    have he : q.chars.head?=some '-' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact lift_dash (dash_tab_ok _ (entry_no_tab (ad_corr hcorr) hin hor (by cases hl; simp)))
  | question hor _ hl hfollow _ =>
    have he : q.chars.head?=some '?' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact lift_question (question_tab_ok (ad_corr hcorr) hl
      (entry_no_tab (ad_corr hcorr) hin hor (by cases hl; simp)) hfollow.1)
  | explicitColon hor hr hl hcol htab _ _ =>
    have he : q.chars.head?=some ':' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact lift_colon (direct_value_tab path hp hcorr hb hphase hr hor hl (fun _ => htab))
  | emptyColon hor hr hl hcol hmap _ =>
    have he : q.chars.head?=some ':' := by cases hl; rfl
    rw [he] at hh; cases hh
    exact lift_colon (direct_value_tab path hp hcorr hb hphase hr hor hl
      (map_origin_post_tab hp hcorr hb hl hmap))
  | implicitPair hor hr hk hcol hplan hl _ =>
    rcases key_next (original_key_program hk hcol) hb (LineSpan.refl _) with ⟨hbc,hlin⟩|⟨a,b,hba,hlin,hkey,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have he := prepared_head path hp hbc.aligned hstop hc
      have hcorr' := prepared_corr path hp hbc.aligned hstop hc
      have hd : c=':' := by cases hl; simpa using he.symm
      subst c
      have hready := phase_ready path hphase hr (key_head hk).ne_nil
      have hm := mode_trivia (.fresh rfl hready) (boundary_same_skip hb hbc) (key_start_stop hk) hstop
      have ha := mode_prepare hm hbc.depth hp hcorr' hlin
      exact lift_colon (implicit_value_tab path hp hcorr' hk hl ha hor hsrc)
    · exact key_productive_tab path hp hba hkey hc


open L4YAML.Tests.Guards.GrammarLayoutStreamPlan
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarLayoutNativeCut
open L4YAML.Tests.Guards.GrammarLayoutRole
open L4YAML.Tests.Guards.GrammarLayoutRoleNext
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarDocumentWindow

open L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere

lemma prepared_ad_flow {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hf : s.inFlow=true) :
    (adOf p).inFlow=true := by
  unfold ScannerState.inFlow at *
  rwa [adOf_flowLevel,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]

lemma body_next_tab {i : String} {s p : ScannerState} {b e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hcur : RCursor i s b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c≠'#') :
    AtBoundary i s (RootEnv b) e ∨ Ok tc (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled hlin hb hphase hsrc henv.source with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,hpa,hprod,hsub,_,_⟩
    · exact .inl hd
    · exact .inr (productive_tab path hp hba hpa hprod hsub hc)
  | flow ht _ hLayout _ _ _ =>
    have hf : s.inFlow=true := by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega
    exact .inr (flow_dispatch_tab_ok _ _ (prepared_ad_flow hp hf))
  | key hk hcolon hl hb hm hline hprog ht hhash hkeysrc henv hor _ =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := skipSep_stop (lit_sepStop hl (by decide))
      have hh := prepared_head path hp hbc.aligned hstop hc
      have hcorr := prepared_corr path hp hbc.aligned hstop hc
      have hd : c=':' := by cases hl; simpa using hh.symm
      subst c
      have hmode := mode_trivia hm (boundary_same_skip hb hbc) (key_start_stop hk) hstop
      have ha := mode_prepare hmode hbc.depth hp hcorr hlin
      exact .inr (lift_colon (implicit_value_tab path hp hcorr hk hl ha hor hkeysrc))
    · exact .inr (key_productive_tab path hp hba hprod hc)
  | keyFlow _ _ _ ht _ hLayout _ _ _ _ _ _ _ _ _ =>
    have hf : s.inFlow=true := by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega
    exact .inr (flow_dispatch_tab_ok _ _ (prepared_ad_flow hp hf))

lemma boundary_tab {i : String} {s p : ScannerState} {ready : Bool} {q f : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (hc : c≠'#') (hstruct : scanNextToken_dispatchStructural p c=.ok none) :
    Ok tc (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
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
    exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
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
    exact nonindicator_tab_ok _ _ (by decide) (by decide) (by decide)
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q :=
      ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin hb.hash (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) (WindowEnv.root (hb.suffix.trans (L4YAML.Tests.Guards.GrammarDocumentWindow.behindMark_suffix i.toList)) hb.anchor)
    rcases body_next_tab (tc:=tc) path hcur hp hc with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,hb.hash,bare_end_anchor hbody⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor⟩

/-- Every reachable native member dispatch protects all block indicator
tab guards from the original source, including parked implicit keys. -/
lemma member_indicator_tab {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hstruct : scanNextToken_dispatchStructural p c=.ok none) :
    Ok tc (scanNextToken_dispatchBlockIndicators (adOf p) c) := by
  have hc := member_preprocess_nonhash hm path hp
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_tab path hp ht he hb hc hstruct
  | body hdoc _ _ hcur ht he hsub =>
    rcases body_next_tab (tc:=tc) path hcur hp hc with hd|hn
    · exact boundary_tab path hp ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc⟩ hc hstruct
    · exact hn

end L4YAML.Tests.Guards.GrammarIndicatorTab
