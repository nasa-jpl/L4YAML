module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutEntry
public import L4YAML.Proofs.GrammarEquivalence.GrammarHashReceipts
public import L4YAML.Proofs.GrammarEquivalence.GrammarKeyStampReplay

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLayoutKeyProgram L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram (HeldLine)
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarEntryRenewal L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase phase_ready phase_corr plain_owned_phase)
open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarLayoutEntry
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.HashBoundarySource L4YAML.Tests.Guards.GrammarHashReady L4YAML.Tests.Guards.GrammarHashReceipts
open L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarKeyStampReplay
namespace L4YAML.Tests.Guards.GrammarLayoutBodyRun

inductive RCursor (i : String) (s : ScannerState) (b e : SurfPos) (floor : Nat := 0) (target : Warrant := RootEnv b) : Prop where
  | block {A m n q} : AtBoundary i s A q → NativePhase i s m →
      Schedule A target m n q e floor → HashReady s → q.chars <:+ i.toList → WindowEnv i b A → RCursor i s b e floor target
  | flow {A n r} : CollectionCut i s r → NativeEnv i s A → (NativeLayout i s r ∧ StreamShield.Protected s) →
      Schedule A target (some r) n r e floor → HashBoundary r → WindowEnv i b A → RCursor i s b e floor target
  | key {A n key q colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → AtBoundary i s A q → KeyMode s key q →
      LineSpan key q → KeyProgram q colon →
      Schedule (add A (.implicitValue key colon)) target none n after e floor → HashReady s → key.chars <:+ i.toList → WindowEnv i b A → EntryOriginIn i A key → floor≤key.col → KeyHistory i s A key → RCursor i s b e floor target
  | keyFlow {A n key r colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → CollectionCut i s r → NativeEnv i s A → NativeLayout i s r → Parked s 0 key →
      LineSpan key r → KeyProgram r colon →
      Schedule (add A (.implicitValue key colon)) target none n after e floor → HashBoundary r → key.chars <:+ i.toList → WindowEnv i b A → EntryOriginIn i A key → floor≤key.col → KeyHistory i s A key → RCursor i s b e floor target

lemma step_scheduled_key {floor : Nat} {target : Warrant} {docEnd : SurfPos} {i : String} {s t : ScannerState} {b e : SurfPos} {A : Warrant}
    {key q colon after : SurfPos} {ev : List Event} {n : Option SurfPos}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b docEnd) (hendoc : docEnd.chars.length≤e.chars.length) (hpos : InBody i s b)
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hline : LineSpan key q)
    (hprog : KeyProgram q colon) (htail : Schedule (add A (.implicitValue key colon)) target none n after e floor)
    (hkeysrc : key.chars <:+ i.toList) (henv : WindowEnv i b A) (hor : EntryOriginIn i A key) (hfloor : floor≤key.col) (hhist : KeyHistory i s A key) (hs : scanNextToken s=.ok (some t)) : RCursor i t b e floor target := by
  have hkey := key_start_stop hk
  have hcolstop := skipSep_stop (lit_sepStop hl (by decide))
  have htaille := Nat.le_trans hendoc (schedule_suffix htail).length_le
  have hclen := (glit_suffix hl).length_le
  rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
  · have hmode := mode_trivia hm (boundary_same_skip hb hbc) hkey hcolstop
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hbc hl hc hs
    have hact := mode_prepare hmode hbc.depth hp hcorr hlin
    exact RCursor.block (m:=none) (run_original_implicit_colon path hbc hp hs hcorr hl hd hact hk)
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail (hash_colon (ad_corr hcorr) hl hc hd) ((glit_suffix hl).trans (hlin.suffix.trans hkeysrc)) (henv.add_nonkey ⟨hkeysrc,hlin.suffix.trans hkeysrc⟩ (by intro k he; cases he) (by intro k he; cases he) (by intro k he; cases he))
  · have haStop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
    have hmode := mode_trivia hm (boundary_same_skip hb hba) hkey haStop
    have hrl := Nat.le_trans (Nat.le_trans htaille hclen) (key_suffix hrest).length_le
    have hhistNext := hhist.transport (key_piece_stamp path hba hprod hs)
    cases hprod with
    | ordinary ho hsp hbound =>
      cases ho with
      | tag h ht =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.tag h ht) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.tag h ht) hs hbound) hkeysrc henv hor hfloor hhistNext
      | anchor h =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.anchor h) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.anchor h) hs hbound) hkeysrc henv hor hfloor hhistNext
      | alias h ht =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.alias h ht) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.alias h ht) hs hbound) hkeysrc henv hor hfloor hhistNext
      | single h hn ht =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.singleQuote h hn ht) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.singleQuote h hn ht) hs hbound) hkeysrc henv hor hfloor hhistNext
      | double h ht =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.doubleQuote h ht) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.doubleQuote h ht) hs hbound) hkeysrc henv hor hfloor hhistNext
      | seq h he ht =>
        obtain ⟨hcut,hnenv,hpark⟩ := enter_key_collection path hba hmode hlin (.seq h rfl he ht) hs
        exact .keyFlow hk hc hl hcut hnenv (seq_key path hba h he ht hs) hpark (hlin.trans hsp) hrest htail hbound hkeysrc henv hor hfloor hhistNext
      | map h he ht =>
        obtain ⟨hcut,hnenv,hpark⟩ := enter_key_collection path hba hmode hlin (.map h rfl he ht) hs
        exact .keyFlow hk hc hl hcut hnenv (map_key path hba h he ht hs) hpark (hlin.trans hsp) hrest htail hbound hkeysrc henv hor hfloor hhistNext
    | plain hg hf =>
      obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hba (.keyPlain hg hf) hs
      have hqa : a=skipSep (surf i s) := haStop.symm.trans hba.aligned
      have hfree := body_free path hdoc hpos hp hcorr hqa (plain_one_strict hg) hrl
      obtain ⟨ha,hh⟩ := run_key_plain_held path hba hmode hlin hg hf hfree hs
      exact .key hk hc hl ha (.held hh) (hlin.trans (plain_one hg)) hrest htail (hash_key_plain path hba hg hf hfree hs) hkeysrc henv hor hfloor hhistNext

lemma step_scheduled_productive {floor : Nat} {target : Warrant} {docEnd : SurfPos} {i : String} {s t : ScannerState} {b e : SurfPos}
    {A B : Warrant} {m n k : Option SurfPos} {q r : SurfPos}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b docEnd) (hendoc : docEnd.chars.length≤e.chars.length) (hpos : InBody i s b)
    (hb : AtBoundary i s A q) (hphase : NativePhase i s m)
    (hprod : SProductive i A B m n q r floor) (htail : Schedule B target n k r e floor)
    (hinput : q.chars <:+ i.toList) (henv : WindowEnv i b A) (hs : scanNextToken s=.ok (some t)) : RCursor i t b e floor target := by
  have hend := Nat.le_trans hendoc (schedule_suffix htail).length_le
  have hrsub := (hprod.suffix).trans hinput
  cases hprod with
  | ordinary ho hbound _ =>
    cases ho with
    | tag _ _ h hs' =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.tag h hs') hs
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv
    | anchor _ _ h =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.anchor h) hs
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv
    | alias _ _ h ht =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.alias h ht) hs
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv
    | single _ _ h hn ht =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.singleQuote h hn ht) hs
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv
    | double _ _ h ht =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.doubleQuote h ht) hs
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv
    | seq ha hc h he ht =>
      obtain ⟨hcut,hnenv⟩ := enter_collection path hb (.seq h rfl he ht) hs
      exact .flow hcut hnenv (seq_value path hb ha hc h he ht hs) htail hbound henv
    | map ha hc h he ht =>
      obtain ⟨hcut,hnenv⟩ := enter_collection path hb (.map h rfl he ht) hs
      exact .flow hcut hnenv (map_value path hb ha hc h he ht hs) htail hbound henv
  | nodePlain ha hc hg hcomment hfollow _ _ =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.nodePlain ha hc hg hcomment hfollow) hs
    have hq := (skipSep_stop (plain_multi_sepStop hg)).symm.trans hb.aligned
    have hfree := body_free path hdoc hpos hp hcorr hq (plain_multi_strict hg) hend
    have hscan := actual_plain_scan hb.depth hp hs hcorr (ctx:=.flowOut) hg hfree
    exact .block (run_plain_atom path hb ha hc hg hcomment hfollow hcorr hp hs hfree hscan)
      (plain_owned_phase path (hb.env _ ha) hc hb.aligned hcorr hp hs hg hcomment hfollow hfree hscan) htail
      (hash_node_plain path (hb.env _ ha) hc hb.aligned hcorr hp hs hg hcomment hfollow hfree hscan) hrsub henv
  | literal ha hc hg hsrc _ _ =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.literal ha hc hg hsrc) hs
    have hq : q.chars.head?=some '|' := by cases hg; rfl
    have he : c='|' := Option.some.inj (hh.symm.trans hq)
    subst c
    have hd := scalar_dispatch hb.depth hp hs (.inl rfl)
    exact RCursor.block (m:=none) (run_scalar_atom path hb ha hc hsrc hcorr hp hs (.inl rfl) hd)
      (L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_ska (.inl rfl) hd) htail (hash_scalar (.inl rfl) hd) hrsub henv
  | folded ha hc hg hsrc _ _ =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.folded ha hc hg hsrc) hs
    have hq : q.chars.head?=some '>' := by cases hg; rfl
    have he : c='>' := Option.some.inj (hh.symm.trans hq)
    subst c
    have hd := scalar_dispatch hb.depth hp hs (.inr rfl)
    exact RCursor.block (m:=none) (run_scalar_atom path hb ha hc hsrc hcorr hp hs (.inr rfl) hd)
      (L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_ska (.inr rfl) hd) htail (hash_scalar (.inr rfl) hd) hrsub henv
  | dash hor hr hl hblank _ =>
    obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path hb (.dash hl hblank) hs
    have hq : q.chars='-'::r.chars := by cases hl; rfl
    have he : c='-' := by rw [hq] at hh; exact Option.some.inj hh.symm
    subst c
    have hd := dispatch_dash hb.depth hp hs hc hq hblank
    exact RCursor.block (m:=none) (run_dash_atom path hb hp hs hc hl hd)
      (L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed hd) htail (hash_dash (ad_corr hc) hl hblank hd) hrsub (henv.add_nonkey hinput (by intro k he; cases he) (by intro k he; cases he) (by intro k he; cases he))
  | question hor hr hl hf _ =>
    obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path hb (.question hl hf) hs
    have hq : q.chars='?'::r.chars := by cases hl; rfl
    have he : c='?' := by rw [hq] at hh; exact Option.some.inj hh.symm
    subst c
    have hblank : blankHead r.chars=true := by cases hl; exact blankBool_head hf.2
    have hd := dispatch_question hb.depth hp hs hc hq hblank
    exact RCursor.block (m:=none) (run_question_atom path hb hp hs hc hl hd)
      (L4YAML.Proofs.PreprocessIndentStable.scanKey_simpleKeyAllowed hd) htail (hash_question (ad_corr hc) hl hblank hd) hrsub
      (henv.add_key hinput (by
        have he : q=skipSep (surf i s) := (skipSep_stop (lit_sepStop hl (by decide))).symm.trans hb.aligned
        rcases hpos with h|h
        · rw [he,h]; exact Nat.le_refl _
        · rw [he]; exact Nat.le_of_lt h))
  | explicitColon hor hr hl hf _ hlink _ =>
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hb hl hf hs
    have hready := phase_ready path hphase hr (by cases hl; simp)
    exact RCursor.block (m:=none) (run_effective_direct_colon path hb hp hs hcorr hl hd (renewed_direct hb.depth hready hp hcorr)).1
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail (hash_colon (ad_corr hcorr) hl hf hd) hrsub (henv.add_value hinput ⟨docEnd,s,p,A,m,r,hdoc,path,hp,hcorr,hb,hphase,hr,hl,
        henv.source,hlink,hf,henv.keyBound,Nat.le_trans hend (glit_suffix hl).length_le⟩)
  | emptyColon hor hr hl hf _ _ =>
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hb hl hf hs
    have hready := phase_ready path hphase hr (by cases hl; simp)
    exact RCursor.block (m:=none) (run_effective_direct_colon path hb hp hs hcorr hl hd (renewed_direct hb.depth hready hp hcorr)).2
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail (hash_colon (ad_corr hcorr) hl hf hd) hrsub (henv.add_nonkey hinput (by intro k he; cases he) (by intro k he; cases he) (by intro k he; cases he))
  | implicitPair hor hr hk hc hplan hl hfloor =>
    have hready := phase_ready path hphase hr (by
      have hlen := (implicit_key_requirements hk).2.2
      intro he; rw [he] at hlen; simp at hlen)
    obtain ⟨p,c,hp,hcorr,_⟩ := productive_native_landing path hb (.implicitPair hk hc hplan hl) hs
    have hhist : KeyHistory i s A _ := ⟨s,p,c,path,hp,hcorr,hb,rfl⟩
    exact step_scheduled_key path hdoc hendoc hpos hk hc hl hb (.fresh rfl hready)
      (.refl _) (original_key_program hk hc) htail hinput henv hor hfloor hhist hs

/-- Native success preserves the actual grammar program and its renewal
    phase. No entry policy or scanner outcome is postulated. -/
lemma step_scheduled_body_at {floor : Nat} {target : Warrant} {docEnd : SurfPos} {i : String} {s t : ScannerState} {b e : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hdoc : DocumentWindow i b docEnd) (hendoc : docEnd.chars.length≤e.chars.length) (hpos : InBody i s b)
    (hinside : s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length)
    (h : RCursor i s b e floor target) (hs : scanNextToken s=.ok (some t)) :
    AtBoundary i s target e ∨ RCursor i t b e floor target := by
  cases h with
  | block hb hphase hlin hhash hinput henv =>
    rcases next_scheduled_window hlin hb hphase hinput henv with ⟨hd,_,_⟩|⟨C,D,k,l,a,r,hba,hpa,hprod,hsrc,hsourceEnv,hrest⟩
    · exact .inl hd
    · exact .inr (step_scheduled_productive path hdoc hendoc hpos hba hpa hprod hrest hsrc hsourceEnv hs)
  | flow hcut henv hLayout ht hbound hsourceEnv =>
    have hf : s.inFlow=true := by have hp := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    rcases step_collection path hcut henv hdoc (hinside hf) (Nat.le_trans hendoc (schedule_suffix ht).length_le) hs with hb|⟨hc,he⟩
    · have hcorr := collection_close_corr path hcut hdoc (hinside hf) (Nat.le_trans hendoc (schedule_suffix ht).length_le) hs hb.depth
      obtain ⟨pre,hpre,_⟩ := hcorr.input_prefix
      have hsub : _ <:+ i.toList := ⟨pre,by rw [←prefix_input (.step path hs),hpre]⟩
      exact .inr (.block hb (phase_corr (.step path hs) hcorr) ht (from_boundary hcorr hbound) hsub hsourceEnv)
    · exact .inr (.flow hc he ⟨L4YAML.Tests.Guards.GrammarLayoutNativeStep.step hm path hf hLayout.1 hdoc hpos (Nat.le_trans hendoc (schedule_suffix ht).length_le) hs, StreamShield.protected_step path hf (collection_depth (.step path hs) hc) hLayout.2 hs⟩ ht hbound hsourceEnv)
  | key hk hc hl hb hm hline hprog ht hhash hkeysrc hsourceEnv hor hfloor hhist =>
    exact .inr (step_scheduled_key path hdoc hendoc hpos hk hc hl hb hm hline hprog ht hkeysrc hsourceEnv hor hfloor hhist hs)
  | keyFlow hk hc hl hcut henv hLayout hp hline hprog ht hbound hkeysrc hsourceEnv hor hfloor hhist =>
    have hf : s.inFlow=true := by have hp := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    have he := Nat.le_trans (Nat.le_trans (Nat.le_trans hendoc (schedule_suffix ht).length_le) (glit_suffix hl).length_le)
      (key_suffix hprog).length_le
    have hhistNext := hhist.transport (flow_stamp path hf hs)
    rcases step_key_collection path hcut henv hp hline hdoc (hinside hf) he hs with ⟨hb,hh⟩|⟨hc',he',hp'⟩
    · have hcorr := collection_close_corr path hcut hdoc (hinside hf) he hs hb.depth
      exact .inr (.key hk hc hl hb (.held hh) hline hprog ht (from_boundary hcorr hbound) hkeysrc hsourceEnv hor hfloor hhistNext)
    · exact .inr (.keyFlow hk hc hl hc' he' (L4YAML.Tests.Guards.GrammarLayoutNativeStep.step hm path hf hLayout hdoc hpos he hs) hp' hline hprog ht hbound hkeysrc hsourceEnv hor hfloor hhistNext)


lemma step_scheduled_body {i : String} {s t : ScannerState} {b e : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hinside : s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length)
    (h : RCursor i s b e) (hs : scanNextToken s=.ok (some t)) :
    AtBoundary i s (RootEnv b) e ∨ RCursor i t b e :=
  step_scheduled_body_at hm path hdoc (Nat.le_refl _) hpos hinside h hs

lemma scheduled_body_eof {floor : Nat} {target : Warrant} {i : String} {s : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (h : RCursor i s b e floor target) (hs : scanNextToken s=.ok none) : s.flowLevel=0 := by
  cases h with
  | block hb _ _ _ _ _ => exact hb.depth
  | flow ht _ _ _ _ _ => exact (collection_eof_impossible path ht hs).elim
  | key _ _ _ hb _ _ _ _ _ _ _ _ _ => exact hb.depth
  | keyFlow _ _ _ ht _ _ _ _ _ _ _ _ _ _ _ => exact (collection_eof_impossible path ht hs).elim

lemma cursor_hash {floor : Nat} {target : Warrant} {i : String} {s : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hcur : RCursor i s b e floor target) (hz : s.flowLevel=0) : HashReady s := by
  cases hcur with
  | block _ _ _ h _ _ => exact h
  | key _ _ _ _ _ _ _ _ h _ _ _ _ => exact h
  | flow hcut _ _ _ _ _ => have h := collection_depth path hcut; omega
  | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ => have h := collection_depth path hcut; omega

end L4YAML.Tests.Guards.GrammarLayoutBodyRun
