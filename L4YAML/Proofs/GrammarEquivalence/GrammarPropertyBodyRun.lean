module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPropertyScheduleNative
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPropertyKeyProgram
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyLayoutEntry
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
open L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram (HeldLine)
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarEntryRenewal L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase phase_ready phase_corr plain_owned_phase)
open L4YAML.Tests.Guards.GrammarPropertyNativeFlow L4YAML.Tests.Guards.GrammarPropertyLayoutEntry
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.HashBoundarySource L4YAML.Tests.Guards.GrammarHashReady L4YAML.Tests.Guards.GrammarHashReceipts
open L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarKeyStampReplay
namespace L4YAML.Tests.Guards.GrammarPropertyBodyRun

def FlowReceipt (i : String) (s : ScannerState) (r : SurfPos) : Prop := ∃ ev, PropertyLayout i s r ev

/-- The implicit key retains its real source mapping entry origin and
the exact native stack prepared at the first key fragment. Every later
fragment (including nested flow) sees that same stack. -/
def MapKeyReceipt (i : String) (s : ScannerState) (A : Warrant) (key : SurfPos) : Prop :=
  ∃ u p c, ScanPrefix i u ∧ scanNextToken_preprocess u=.ok (some (p,c)) ∧
    ScannerSurfCorr p key ∧ AtBoundary i u A key ∧ MapOrigin A key ∧
    (s=u ∨ s.indents=p.indents)

lemma MapKeyReceipt.prepare {i : String} {s p : ScannerState} {A : Warrant} {key q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : MapKeyReceipt i s A key)
    (hl : LineSpan key q) (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q) :
    ∃ u p0 c0, ScanPrefix i u ∧ scanNextToken_preprocess u=.ok (some (p0,c0)) ∧
      ScannerSurfCorr p0 key ∧ AtBoundary i u A key ∧ MapOrigin A key ∧ p.indents=p0.indents ∧
      p.currentIndent≤(key.col:Int) := by
  obtain ⟨u,p0,c0,hu,hp0,hc0,hb0,ho,hs⟩ := h
  have hnf := native_outside hb0.depth hp0
  have hbound := prepared_floor hu hp0 hnf
  rw [adOf_preserves_indent,adOf_preserves_col,←hc0.col_eq] at hbound
  have hsame : p.indents=p0.indents := by
    rcases hs with rfl|hi
    · rw [hp] at hp0
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hp0))
      rfl
    · have hsci : s.currentIndent=p0.currentIndent := by simp [ScannerState.currentIndent,hi]
      have hle : s.currentIndent≤(p.col:Int) := by rw [hsci,←hc.col_eq]; have := hl.col; omega
      have he := L4YAML.Tests.Guards.GrammarBlockOwnerNative.preprocess_keeps_owner hp hle
      have hkeep := L4YAML.Proofs.StreamAccum.preprocess_indents_eq_of_le hp (bundle_of_prefix path).mono (by rw [he]; omega)
      exact hkeep.trans hi
  refine ⟨u,p0,c0,hu,hp0,hc0,hb0,ho,hsame,?_⟩
  simpa [ScannerState.currentIndent,hsame] using hbound

lemma MapKeyReceipt.advance {i : String} {s p t : ScannerState} {A : Warrant} {key q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : MapKeyReceipt i s A key)
    (hl : LineSpan key q) (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hind : t.indents=p.indents) : MapKeyReceipt i t A key := by
  obtain ⟨u,p0,c0,hu,hp0,hc0,hb0,ho,he,_⟩ := h.prepare path hl hp hc
  exact ⟨u,p0,c0,hu,hp0,hc0,hb0,ho,.inr (hind.trans he)⟩

lemma MapKeyReceipt.flow {i : String} {s t : ScannerState} {A : Warrant} {key : SurfPos}
    (h : MapKeyReceipt i s A key) (hf : s.inFlow=true) (hs : scanNextToken s=.ok (some t)) :
    MapKeyReceipt i t A key := by
  obtain ⟨u,p,c,hu,hp,hc,hb,ho,hi⟩ := h
  refine ⟨u,p,c,hu,hp,hc,hb,ho,.inr ?_⟩
  rw [scanNextToken_indents_of_inFlow s t hf hs]
  rcases hi with rfl|he
  · simp [ScannerState.inFlow,hb.depth] at hf
  · exact he

lemma map_key_simple {i : String} {s t : ScannerState} {A : Warrant} {key q r : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (h : MapKeyReceipt i s A key)
    (hl : LineSpan key q) (ho : SimpleOrdinary q r) (hs : scanNextToken s=.ok (some t)) :
    MapKeyReceipt i t A key := by
  obtain ⟨p,c,hp,hc,hd,_,_,_⟩ := simple_ordinary_receipt path hb ho hs
  have he := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hd
  have had : (adOf p).indents=p.indents := by unfold adOf; split <;> rfl
  exact h.advance path hl hp hc (he.trans had)

lemma map_key_open {i : String} {s t : ScannerState} {A : Warrant} {key q r : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (h : MapKeyReceipt i s A key)
    (hl : LineSpan key q) (ho : FlowOrdinary q r) (hs : scanNextToken s=.ok (some t)) :
    MapKeyReceipt i t A key := by
  obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path hb (.ordinary ho.source) hs
  have hchar : c='[' ∨ c='{' := ho.head_strict.1.imp
    (fun he => Option.some.inj (hh.symm.trans he)) (fun he => Option.some.inj (hh.symm.trans he))
  obtain ⟨_,_,_,hcase⟩ := actual_outer_open hp hs hb.depth hchar
  have he : t.indents=p.indents := by
    rcases hcase with ⟨_,rfl⟩|⟨_,rfl⟩
    all_goals simp only [L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_preserves_indents,L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_preserves_indents]; unfold adOf; split <;> rfl
  exact h.advance path hl hp hc he

inductive RCursor (i : String) (s : ScannerState) (b e : SurfPos) (floor : Nat := 0) (target : Warrant := RootEnv b) : Prop where
  | block {A m n q} : AtBoundary i s A q → NativePhase i s m →
      Schedule A target m n q e floor → HashReady s → q.chars <:+ i.toList → WindowEnv i b A → RCursor i s b e floor target
  | flow {A n r} : CollectionCut i s r → NativeEnv i s A → (FlowReceipt i s r ∧ StreamShield.Protected s) →
      Schedule A target (some r) n r e floor → HashBoundary r → WindowEnv i b A → RCursor i s b e floor target
  | key {A n key q colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → AtBoundary i s A q → KeyMode s key q →
      LineSpan key q → KeyProgram key q colon →
      Schedule (add A (.implicitValue key colon)) target none n after e floor → HashReady s → key.chars <:+ i.toList → WindowEnv i b A → EntryOriginIn i A key → floor≤key.col → KeyHistory i s A key → MapKeyReceipt i s A key → RCursor i s b e floor target
  | keyFlow {A n key r colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → CollectionCut i s r → NativeEnv i s A → FlowReceipt i s r → Parked s 0 key →
      LineSpan key r → KeyProgram key r colon →
      Schedule (add A (.implicitValue key colon)) target none n after e floor → HashBoundary r → key.chars <:+ i.toList → WindowEnv i b A → EntryOriginIn i A key → floor≤key.col → KeyHistory i s A key → MapKeyReceipt i s A key → RCursor i s b e floor target

lemma mark_in_body {i : String} {s : ScannerState} {A : Warrant} {q b : SurfPos}
    (hb : AtBoundary i s A q) (hpos : InBody i s b) (hstop : skipSep q=q) : q.chars.length≤b.chars.length := by
  have he : q=skipSep (surf i s) := hstop.symm.trans hb.aligned
  rcases hpos with h|h
  · rw [he,h]; exact Nat.le_refl _
  · rw [he]; exact Nat.le_of_lt h

lemma step_scheduled_key {floor : Nat} {target : Warrant} {docEnd : SurfPos} {i : String} {s t : ScannerState} {b e : SurfPos} {A : Warrant}
    {key q colon after : SurfPos} {ev : List Event} {n : Option SurfPos}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b docEnd) (hendoc : docEnd.chars.length≤e.chars.length) (hpos : InBody i s b)
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hline : LineSpan key q)
    (hprog : KeyProgram key q colon) (htail : Schedule (add A (.implicitValue key colon)) target none n after e floor)
    (hkeysrc : key.chars <:+ i.toList) (henv : WindowEnv i b A) (hor : EntryOriginIn i A key) (hfloor : floor≤key.col) (hhist : KeyHistory i s A key) (hmaphist : MapKeyReceipt i s A key) (hs : scanNextToken s=.ok (some t)) : RCursor i t b e floor target := by
  have hkey := key_start_stop hk
  have hcolstop := skipSep_stop (lit_sepStop hl (by decide))
  have htaille := Nat.le_trans hendoc (schedule_suffix htail).length_le
  have hclen := (glit_suffix hl).length_le
  rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
  · have hmode := mode_trivia hm (boundary_same_skip hb hbc) hkey hcolstop
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hbc hl hc hs
    have hact := mode_prepare hmode hbc.depth hp hcorr hlin
    exact RCursor.block (m:=none) (run_original_implicit_colon path hbc hp hs hcorr hl hd hact hk)
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail (hash_colon (ad_corr hcorr) hl hc hd) ((glit_suffix hl).trans (hlin.suffix.trans hkeysrc)) (henv.add_nonkey ⟨hkeysrc,hlin.suffix.trans hkeysrc⟩ (mark_in_body hbc hpos hcolstop) (fun _ => colon_key_ready path hp hcorr hact.possible) (by intro k he; cases he) (by intro k he; cases he) (by intro k he; cases he))
  · have haStop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
    have hmode := mode_trivia hm (boundary_same_skip hb hba) hkey haStop
    have hrl := Nat.le_trans (Nat.le_trans htaille hclen) (key_suffix hrest).length_le
    have hhistNext := hhist.transport (key_piece_stamp path hba (key_productive_erase hprod) hs)
    cases hprod with
    | ordinary ho hsp hbound =>
      cases ho with
      | tag h ht _ _ =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.tag h ht) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.tag h ht) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.tag h ht) hs)
      | anchor h _ _ =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.anchor h) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.anchor h) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.anchor h) hs)
      | alias h ht _ _ _ =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.alias h ht) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.alias h ht) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.alias h ht) hs)
      | single h hn ht =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.singleQuote h hn ht) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.singleQuote h hn ht) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.singleQuote h hn ht) hs)
      | double h ht =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.doubleQuote h ht) hs
        exact .key hk hc hl ha (.held hh) (hlin.trans hsp) hrest htail (hash_simple path hba (.doubleQuote h ht) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.doubleQuote h ht) hs)
      | seq h he ht =>
        obtain ⟨hcut,hnenv,hpark⟩ := enter_key_collection path hba hmode hlin (.seq h rfl he ht) hs
        exact .keyFlow hk hc hl hcut hnenv ⟨_,seq_key path hba h he ht hs⟩ hpark (hlin.trans hsp) hrest htail hbound hkeysrc henv hor hfloor hhistNext (map_key_open path hba hmaphist hlin (.seq h rfl he ht) hs)
      | map h he ht =>
        obtain ⟨hcut,hnenv,hpark⟩ := enter_key_collection path hba hmode hlin (.map h rfl he ht) hs
        exact .keyFlow hk hc hl hcut hnenv ⟨_,map_key path hba h he ht hs⟩ hpark (hlin.trans hsp) hrest htail hbound hkeysrc henv hor hfloor hhistNext (map_key_open path hba hmaphist hlin (.map h rfl he ht) hs)
    | plain hg hf =>
      obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hba (.keyPlain hg hf) hs
      have hqa : a=skipSep (surf i s) := haStop.symm.trans hba.aligned
      have hfree := body_free path hdoc hpos hp hcorr hqa (plain_one_strict hg) hrl
      obtain ⟨ha,hh⟩ := run_key_plain_held path hba hmode hlin hg hf hfree hs
      obtain ⟨d,_,hd,_,_,_⟩ := actual_plain_receipt hba.depth hp hs hcorr (n:=0) (ctx:=.blockKey) hg hfree
      have hind := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hd
      have had : (adOf p).indents=p.indents := by unfold adOf; split <;> rfl
      exact .key hk hc hl ha (.held hh) (hlin.trans (plain_one hg)) hrest htail (hash_key_plain path hba hg hf hfree hs) hkeysrc henv hor hfloor hhistNext (hmaphist.advance path hlin hp hcorr (hind.trans had))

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
    | tag _ _ h hs' _ _ =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.tag h hs') hs
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv
    | anchor _ _ h _ _ =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.anchor h) hs
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv
    | alias _ _ h ht _ _ =>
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
      obtain ⟨hl,hp⟩ := seq_value path hb ha hc h he ht hs
      exact .flow hcut hnenv ⟨⟨_,hl⟩,hp⟩ htail hbound henv
    | map ha hc h he ht =>
      obtain ⟨hcut,hnenv⟩ := enter_collection path hb (.map h rfl he ht) hs
      obtain ⟨hl,hp⟩ := map_value path hb ha hc h he ht hs
      exact .flow hcut hnenv ⟨⟨_,hl⟩,hp⟩ htail hbound henv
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
  | dash hor hr hl hblank horigin _ =>
    obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path hb (.dash hl hblank) hs
    have hq : q.chars='-'::r.chars := by cases hl; rfl
    have he : c='-' := by rw [hq] at hh; exact Option.some.inj hh.symm
    subst c
    have hd := dispatch_dash hb.depth hp hs hc hq hblank
    exact RCursor.block (m:=none) (run_dash_atom path hb hp hs hc hl hd)
      (L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed hd) htail (hash_dash (ad_corr hc) hl hblank hd) hrsub (henv.add_nonkey hinput (mark_in_body hb hpos (skipSep_stop (lit_sepStop hl (by decide)))) (by intro h; cases h) (by intro k he; cases he) (by intro k he; cases he) (by intro k he; cases he))
  | question hor hr hl hf hmap _ =>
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
    have hact := mode_prepare (.fresh rfl hready) hb.depth hp hcorr (.refl _)
    exact RCursor.block (m:=none) (run_effective_direct_colon path hb hp hs hcorr hl hd (renewed_direct hb.depth hready hp hcorr)).1
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail (hash_colon (ad_corr hcorr) hl hf hd) hrsub (henv.add_value hinput (mark_in_body hb hpos (skipSep_stop (lit_sepStop hl (by decide)))) (colon_key_ready path hp hcorr hact.possible) ⟨docEnd,s,p,A,m,r,hdoc,path,hp,hcorr,hb,hphase,hr,hl,
        henv.source,hlink,hf,henv.keyBound,Nat.le_trans hend (glit_suffix hl).length_le⟩)
  | emptyColon hor hr hl hf _ _ =>
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hb hl hf hs
    have hready := phase_ready path hphase hr (by cases hl; simp)
    have hact := mode_prepare (.fresh rfl hready) hb.depth hp hcorr (.refl _)
    exact RCursor.block (m:=none) (run_effective_direct_colon path hb hp hs hcorr hl hd (renewed_direct hb.depth hready hp hcorr)).2
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail (hash_colon (ad_corr hcorr) hl hf hd) hrsub (henv.add_nonkey hinput (mark_in_body hb hpos (skipSep_stop (lit_sepStop hl (by decide)))) (fun _ => colon_key_ready path hp hcorr hact.possible) (by intro k he; cases he) (by intro k he; cases he) (by intro k he; cases he))
  | implicitPair hor hr hk hc hplan hl hmap hfloor =>
    have hready := phase_ready path hphase hr (by
      have hlen := (implicit_key_requirements hk).2.2
      intro he; rw [he] at hlen; simp at hlen)
    obtain ⟨p,c,hp,hcorr,_⟩ := productive_native_landing path hb (.implicitPair hk hc hplan hl) hs
    have hhist : KeyHistory i s A _ := ⟨s,p,c,path,hp,hcorr,hb,rfl⟩
    have hmaphist : MapKeyReceipt i s A _ := ⟨s,p,c,path,hp,hcorr,hb,hmap,.inl rfl⟩
    exact step_scheduled_key path hdoc hendoc hpos hk hc hl hb (.fresh rfl hready)
      (.refl _) (original_key_program hk hc) htail hinput henv hor hfloor hhist hmaphist hs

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
    · obtain ⟨ev,hp⟩ := hLayout.1
      obtain ⟨now,later,_,hl⟩ := GrammarPropertyNativeFlow.step hm path hf hp hdoc hpos (Nat.le_trans hendoc (schedule_suffix ht).length_le) hs
      exact .inr (.flow hc he ⟨⟨later,hl⟩, StreamShield.protected_step path hf (collection_depth (.step path hs) hc) hLayout.2 hs⟩ ht hbound hsourceEnv)
  | key hk hc hl hb hm hline hprog ht hhash hkeysrc hsourceEnv hor hfloor hhist hmaphist =>
    exact .inr (step_scheduled_key path hdoc hendoc hpos hk hc hl hb hm hline hprog ht hkeysrc hsourceEnv hor hfloor hhist hmaphist hs)
  | keyFlow hk hc hl hcut henv hLayout hp hline hprog ht hbound hkeysrc hsourceEnv hor hfloor hhist hmaphist =>
    have hf : s.inFlow=true := by have hp := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    have he := Nat.le_trans (Nat.le_trans (Nat.le_trans hendoc (schedule_suffix ht).length_le) (glit_suffix hl).length_le)
      (key_suffix hprog).length_le
    have hhistNext := hhist.transport (flow_stamp path hf hs)
    have hmapNext := hmaphist.flow hf hs
    rcases step_key_collection path hcut henv hp hline hdoc (hinside hf) he hs with ⟨hb,hh⟩|⟨hc',he',hp'⟩
    · have hcorr := collection_close_corr path hcut hdoc (hinside hf) he hs hb.depth
      exact .inr (.key hk hc hl hb (.held hh) hline hprog ht (from_boundary hcorr hbound) hkeysrc hsourceEnv hor hfloor hhistNext hmapNext)
    · obtain ⟨ev,hp⟩ := hLayout
      obtain ⟨now,later,_,hl'⟩ := GrammarPropertyNativeFlow.step hm path hf hp hdoc hpos he hs
      exact .inr (.keyFlow hk hc hl hc' he' ⟨later,hl'⟩ hp' hline hprog ht hbound hkeysrc hsourceEnv hor hfloor hhistNext hmapNext)


lemma step_scheduled_body {i : String} {s t : ScannerState} {b e : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hinside : s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length)
    (h : RCursor i s b e) (hs : scanNextToken s=.ok (some t)) :
    AtBoundary i s (RootEnv b) e ∨ RCursor i t b e :=
  step_scheduled_body_at hm path hdoc (Nat.le_refl _) hpos hinside h hs


lemma cursor_hash {floor : Nat} {target : Warrant} {i : String} {s : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hcur : RCursor i s b e floor target) (hz : s.flowLevel=0) : HashReady s := by
  cases hcur with
  | block _ _ _ h _ _ => exact h
  | key _ _ _ _ _ _ _ _ h _ _ _ _ => exact h
  | flow hcut _ _ _ _ _ => have h := collection_depth path hcut; omega
  | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ => have h := collection_depth path hcut; omega

end L4YAML.Tests.Guards.GrammarPropertyBodyRun
