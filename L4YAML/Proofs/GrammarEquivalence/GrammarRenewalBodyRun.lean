module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalNative

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarEntryRenewal L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
namespace L4YAML.Tests.Guards.GrammarRenewalBodyRun

inductive RCursor (i : String) (s : ScannerState) (b e : SurfPos) : Prop where
  | block {A m n q} : AtBoundary i s A q → NativePhase i s m →
      Schedule A (RootEnv b) m n q e → RCursor i s b e
  | flow {A n r} : CollectionCut i s r → NativeEnv i s A →
      Schedule A (RootEnv b) (some r) n r e → RCursor i s b e
  | key {A n key q colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → AtBoundary i s A q → KeyMode s key q →
      LineSpan key q → KeyProgram q colon →
      Schedule (add A (.implicitValue key colon)) (RootEnv b) none n after e → RCursor i s b e
  | keyFlow {A n key r colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → CollectionCut i s r → NativeEnv i s A → Parked s 0 key →
      LineSpan key r → KeyProgram r colon →
      Schedule (add A (.implicitValue key colon)) (RootEnv b) none n after e → RCursor i s b e

lemma step_scheduled_key {i : String} {s t : ScannerState} {b e : SurfPos} {A : Warrant}
    {key q colon after : SurfPos} {ev : List Event} {n : Option SurfPos}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hline : LineSpan key q)
    (hprog : KeyProgram q colon) (htail : Schedule (add A (.implicitValue key colon)) (RootEnv b) none n after e)
    (hs : scanNextToken s=.ok (some t)) : RCursor i t b e := by
  have hkey := key_start_stop hk
  have hcolstop := skipSep_stop (lit_sepStop hl (by decide))
  have htaille := (schedule_suffix htail).length_le
  have hclen := (glit_suffix hl).length_le
  rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
  · have hmode := mode_trivia hm (boundary_same_skip hb hbc) hkey hcolstop
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hbc hl hc hs
    have hact := mode_prepare hmode hbc.depth hp hcorr hlin
    exact RCursor.block (m:=none) (run_original_implicit_colon path hbc hp hs hcorr hl hd hact hk)
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail
  · have haStop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
    have hmode := mode_trivia hm (boundary_same_skip hb hba) hkey haStop
    have hrl := Nat.le_trans (Nat.le_trans htaille hclen) (key_suffix hrest).length_le
    cases hprod with
    | ordinary ho hsp _ =>
      rcases ordinary_cases ho with ho|ho
      · obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp ho hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail
      · obtain ⟨hcut,henv,hpark⟩ := enter_key_collection path hba hmode hlin ho hs
        exact .keyFlow hk hc hl hcut henv hpark (hlin.trans hsp) hrest htail
    | plain hg hf =>
      obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hba (.keyPlain hg hf) hs
      have hqa : a=skipSep (surf i s) := haStop.symm.trans hba.aligned
      have hfree := body_free path hdoc hpos hp hcorr hqa (plain_one_strict hg) hrl
      obtain ⟨ha,hh⟩ := run_key_plain_held path hba hmode hlin hg hf hfree hs
      exact .key hk hc hl ha (.held hh) (hlin.trans (plain_one hg)) hrest htail

lemma step_scheduled_productive {i : String} {s t : ScannerState} {b e : SurfPos}
    {A B : Warrant} {m n k : Option SurfPos} {q r : SurfPos}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hb : AtBoundary i s A q) (hphase : NativePhase i s m)
    (hprod : SProductive A B m n q r) (htail : Schedule B (RootEnv b) n k r e)
    (hs : scanNextToken s=.ok (some t)) : RCursor i t b e := by
  have hend := (schedule_suffix htail).length_le
  cases hprod with
  | ordinary ho =>
    rcases ordinary_cases ho with ho|ho
    · obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb ho hs
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail
    · obtain ⟨hcut,henv⟩ := enter_collection path hb ho hs
      exact .flow hcut henv htail
  | nodePlain ha hc hg hcomment hfollow =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.nodePlain ha hc hg hcomment hfollow) hs
    have hq := (skipSep_stop (plain_multi_sepStop hg)).symm.trans hb.aligned
    have hfree := body_free path hdoc hpos hp hcorr hq (plain_multi_strict hg) hend
    have hscan := actual_plain_scan hb.depth hp hs hcorr (ctx:=.flowOut) hg hfree
    exact .block (run_plain_atom path hb ha hc hg hcomment hfollow hcorr hp hs hfree hscan)
      (plain_owned_phase path (hb.env _ ha) hc hb.aligned hcorr hp hs hg hcomment hfollow hfree hscan) htail
  | literal ha hc hg hsrc =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.literal ha hc hg hsrc) hs
    have hq : q.chars.head?=some '|' := by cases hg; rfl
    have he : c='|' := Option.some.inj (hh.symm.trans hq)
    subst c
    have hd := scalar_dispatch hb.depth hp hs (.inl rfl)
    exact RCursor.block (m:=none) (run_scalar_atom path hb ha hc hsrc hcorr hp hs (.inl rfl) hd)
      (L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_ska (.inl rfl) hd) htail
  | folded ha hc hg hsrc =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.folded ha hc hg hsrc) hs
    have hq : q.chars.head?=some '>' := by cases hg; rfl
    have he : c='>' := Option.some.inj (hh.symm.trans hq)
    subst c
    have hd := scalar_dispatch hb.depth hp hs (.inr rfl)
    exact RCursor.block (m:=none) (run_scalar_atom path hb ha hc hsrc hcorr hp hs (.inr rfl) hd)
      (L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_ska (.inr rfl) hd) htail
  | dash hr hl hblank =>
    obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path hb (.dash hl hblank) hs
    have hq : q.chars='-'::r.chars := by cases hl; rfl
    have he : c='-' := by rw [hq] at hh; exact Option.some.inj hh.symm
    subst c
    have hd := dispatch_dash hb.depth hp hs hc hq hblank
    exact RCursor.block (m:=none) (run_dash_atom path hb hp hs hc hl hd)
      (L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed hd) htail
  | question hr hl hf =>
    obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path hb (.question hl hf) hs
    have hq : q.chars='?'::r.chars := by cases hl; rfl
    have he : c='?' := by rw [hq] at hh; exact Option.some.inj hh.symm
    subst c
    have hblank : blankHead r.chars=true := by cases hl; exact blankBool_head hf.2
    have hd := dispatch_question hb.depth hp hs hc hq hblank
    exact RCursor.block (m:=none) (run_question_atom path hb hp hs hc hl hd)
      (L4YAML.Proofs.PreprocessIndentStable.scanKey_simpleKeyAllowed hd) htail
  | explicitColon hr hl hf =>
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hb hl hf hs
    have hready := phase_ready path hphase hr (by cases hl; simp)
    exact RCursor.block (m:=none) (run_effective_direct_colon path hb hp hs hcorr hl hd (renewed_direct hb.depth hready hp hcorr)).1
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail
  | emptyColon hr hl hf =>
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hb hl hf hs
    have hready := phase_ready path hphase hr (by cases hl; simp)
    exact RCursor.block (m:=none) (run_effective_direct_colon path hb hp hs hcorr hl hd (renewed_direct hb.depth hready hp hcorr)).2
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail
  | implicitPair hr hk hc hplan hl =>
    have hready := phase_ready path hphase hr (by
      have hlen := (implicit_key_requirements hk).2.2
      intro he; rw [he] at hlen; simp at hlen)
    exact step_scheduled_key path hdoc hpos hk hc hl hb (.fresh rfl hready)
      (.refl _) (original_key_program hk hc) htail hs

/-- Native success preserves the actual grammar program and its renewal
    phase. No entry policy or scanner outcome is postulated. -/
lemma step_scheduled_body {i : String} {s t : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hinside : s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length)
    (h : RCursor i s b e) (hs : scanNextToken s=.ok (some t)) :
    AtBoundary i s (RootEnv b) e ∨ RCursor i t b e := by
  cases h with
  | block hb hphase hlin =>
    rcases next_scheduled hlin hb hphase with ⟨hd,_⟩|⟨C,D,k,l,a,r,hba,hpa,hprod,hrest⟩
    · exact .inl hd
    · exact .inr (step_scheduled_productive path hdoc hpos hba hpa hprod hrest hs)
  | flow hcut henv ht =>
    have hf : s.inFlow=true := by have hp := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    rcases step_collection path hcut henv hdoc (hinside hf) (schedule_suffix ht).length_le hs with hb|⟨hc,he⟩
    · have hcorr := collection_close_corr path hcut hdoc (hinside hf) (schedule_suffix ht).length_le hs hb.depth
      exact .inr (.block hb (phase_corr (.step path hs) hcorr) ht)
    · exact .inr (.flow hc he ht)
  | key hk hc hl hb hm hline hprog ht =>
    exact .inr (step_scheduled_key path hdoc hpos hk hc hl hb hm hline hprog ht hs)
  | keyFlow hk hc hl hcut henv hp hline hprog ht =>
    have hf : s.inFlow=true := by have hp := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    have he := Nat.le_trans (Nat.le_trans (schedule_suffix ht).length_le (glit_suffix hl).length_le)
      (key_suffix hprog).length_le
    rcases step_key_collection path hcut henv hp hline hdoc (hinside hf) he hs with ⟨hb,hh⟩|⟨hc',he',hp'⟩
    · exact .inr (.key hk hc hl hb (.held hh) hline hprog ht)
    · exact .inr (.keyFlow hk hc hl hc' he' hp' hline hprog ht)


end L4YAML.Tests.Guards.GrammarRenewalBodyRun
