module
public import L4YAML.Proofs.GrammarEquivalence.GrammarDanglingSource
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
open L4YAML.Tests.Guards.GrammarPropertyBodyRun
open L4YAML.Tests.Guards.GrammarDanglingTail L4YAML.Tests.Guards.GrammarDanglingSource
open L4YAML.Tests.Guards.GrammarCollectionLanding
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.IndentStackMono
open L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.GrammarDanglingBody

def BlockGood (s : ScannerState) : Prop :=
  GoodProps s.tokens s.currentIndent s.tokens.size ∧ danglingNodePos? s=none

lemma pushed_structural {s : ScannerState} {ts : Array GrammarDanglingTail.PT} {v : GrammarDanglingTail.PT}
    (he : s.tokens=ts.push v) (hn : v.val≠.placeholder)
    (hb : v.val.isNodeBody=false) (hp : v.val.isNodeProperty=false)
    (hf : v.val.isFlowClose=false) : BlockGood s := by
  constructor
  · rw [he]; exact GoodProps.push_nonprop hn hp
  · apply structural_clean
    intro j hj
    rw [he,Array.size_push,prevRealIdx?_push_top hn] at hj
    have hj' := Option.some.inj hj
    subst j
    rw [he,push_getElem!_top]
    exact ⟨hb,hp,hf⟩

lemma emit_structural {s t : ScannerState} {v : YamlToken}
    (he : t.tokens=(s.emit v).tokens) (hn : v≠.placeholder)
    (hb : v.isNodeBody=false) (hp : v.isNodeProperty=false) (hf : v.isFlowClose=false) :
    BlockGood t := by
  exact pushed_structural he hn hb hp hf

lemma value_good {s t : ScannerState} (h : scanValue s=.ok t) : BlockGood t :=
  emit_structural (L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h) (by decide) rfl rfl rfl

lemma dash_good {s t : ScannerState} (h : scanBlockEntry s=.ok t) : BlockGood t :=
  emit_structural (L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ h) (by decide) rfl rfl rfl

lemma question_good {s t : ScannerState} (h : scanKey s=.ok t) : BlockGood t :=
  emit_structural (L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ h) (by decide) rfl rfl rfl

lemma actual_body_good {s t : ScannerState} {c : Char}
    (hm : Mono t) (hd : scanNextToken_dispatchContent s c=.ok t)
    (hc : c≠'&') (ht : c≠'!')
    (hr : s.currentIndent<(s.currentPos.col:Int))
    (hg : GoodProps s.tokens s.currentIndent s.tokens.size) : BlockGood t := by
  refine ⟨?_,actual_body_clean hm hd hc ht hr hg⟩
  obtain ⟨v,hv,he⟩ := dispatchContent_tokens_push hd hc ht
  have hn : v≠.placeholder := by intro h; rw [h] at hv; contradiction
  have hp : v.isNodeProperty=false := by cases v <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty]
  rw [he]
  exact GoodProps.push_nonprop hn hp

lemma source_right {i : String} {s p : ScannerState} {A : Warrant} {o : Owner} {q : SurfPos} {c : Char}
    (hb : AtBoundary i s A q) (ha : A o) (hcu : Custody o q)
    (hc : ScannerSurfCorr p q) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    (adOf p).currentIndent<((adOf p).currentPos.col:Int) := first_map_right hb ha hcu hc hp

lemma close_nonprop {i : String} {s t : ScannerState} (path : ScanPrefix i s)
    (hf : 0<s.flowLevel) (hz : t.flowLevel=0) (hs : scanNextToken s=.ok (some t)) :
    ∀ j, prevRealIdx? t.tokens t.tokens.size=some j → t.tokens[j]!.val.isNodeProperty=false := by
  obtain ⟨p,c,hp,h1,hend⟩ := GrammarBlockKeyParkedStep.actual_outer_close hs hf hz
  rcases hend with rfl|rfl
  · intro j hj
    rw [scanFlowSequenceEnd_tokens,Array.size_push,prevRealIdx?_push_top (by simp)] at hj
    have he := Option.some.inj hj
    subst j
    rw [scanFlowSequenceEnd_tokens,push_getElem!_top]
    rfl
  · intro j hj
    rw [scanFlowMappingEnd_tokens,Array.size_push,prevRealIdx?_push_top (by simp)] at hj
    have he := Option.some.inj hj
    subst j
    rw [scanFlowMappingEnd_tokens,push_getElem!_top]
    rfl

inductive DCursor (i : String) (s : ScannerState) (b e : SurfPos) (floor : Nat := 0) (target : Warrant := RootEnv b) : Prop where
  | block {A m n q} : AtBoundary i s A q → NativePhase i s m →
      Schedule A target m n q e floor → HashReady s → q.chars <:+ i.toList → WindowEnv i b A → BlockGood s → DCursor i s b e floor target
  | flow {A n r} : CollectionCut i s r → NativeEnv i s A → (FlowReceipt i s r ∧ GrammarFlowDanglingPark.Protected s) →
      Schedule A target (some r) n r e floor → HashBoundary r → WindowEnv i b A → DCursor i s b e floor target
  | key {A n key q colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → AtBoundary i s A q → HeldLine s key →
      LineSpan key q → KeyProgram key q colon →
      Schedule (add A (.implicitValue key colon)) target none n after e floor → HashReady s → key.chars <:+ i.toList → WindowEnv i b A → EntryOriginIn i A key → floor≤key.col → KeyHistory i s A key → MapKeyReceipt i s A key → DCursor i s b e floor target
  | keyFlow {A n key r colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → CollectionCut i s r → NativeEnv i s A → FlowReceipt i s r → Parked s 0 key →
      LineSpan key r → KeyProgram key r colon →
      Schedule (add A (.implicitValue key colon)) target none n after e floor → HashBoundary r → key.chars <:+ i.toList → WindowEnv i b A → EntryOriginIn i A key → floor≤key.col → KeyHistory i s A key → MapKeyReceipt i s A key → DCursor i s b e floor target

lemma step_scheduled_key {floor : Nat} {target : Warrant} {docEnd : SurfPos} {i : String} {s t : ScannerState} {b e : SurfPos} {A : Warrant}
    {key q colon after : SurfPos} {ev : List Event} {n : Option SurfPos}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b docEnd) (hendoc : docEnd.chars.length≤e.chars.length) (hpos : InBody i s b)
    (hk : TImplicitKey key colon ev) (hc : colonAt colon=true) (hl : GLit ':' colon after)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hline : LineSpan key q)
    (hprog : KeyProgram key q colon) (htail : Schedule (add A (.implicitValue key colon)) target none n after e floor)
    (hkeysrc : key.chars <:+ i.toList) (henv : WindowEnv i b A) (hor : EntryOriginIn i A key) (hfloor : floor≤key.col) (hhist : KeyHistory i s A key) (hmaphist : MapKeyReceipt i s A key) (hs : scanNextToken s=.ok (some t)) : DCursor i t b e floor target := by
  have hkey := key_start_stop hk
  have hcolstop := skipSep_stop (lit_sepStop hl (by decide))
  have htaille := Nat.le_trans hendoc (schedule_suffix htail).length_le
  have hclen := (glit_suffix hl).length_le
  rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
  · have hmode := mode_trivia hm (boundary_same_skip hb hbc) hkey hcolstop
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hbc hl hc hs
    have hact := mode_prepare hmode hbc.depth hp hcorr hlin
    exact DCursor.block (m:=none) (run_original_implicit_colon path hbc hp hs hcorr hl hd hact hk)
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail (hash_colon (ad_corr hcorr) hl hc hd) ((glit_suffix hl).trans (hlin.suffix.trans hkeysrc)) (henv.add_nonkey ⟨hkeysrc,hlin.suffix.trans hkeysrc⟩ (mark_in_body hbc hpos hcolstop) (fun _ => colon_key_ready path hp hcorr hact.possible) (by intro k he; cases he) (by intro k he; cases he) (by intro k he; cases he)) (value_good hd)
  · have haStop := skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod))
    have hmode := mode_trivia hm (boundary_same_skip hb hba) hkey haStop
    have hrl := Nat.le_trans (Nat.le_trans htaille hclen) (key_suffix hrest).length_le
    have hhistNext := hhist.transport (key_piece_stamp path hba (key_productive_erase hprod) hs)
    cases hprod with
    | ordinary ho hsp hbound =>
      cases ho with
      | tag h ht _ _ =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.tag h ht) hs
        exact .key hk hc hl ha hh (hlin.trans hsp) hrest htail (hash_simple path hba (.tag h ht) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.tag h ht) hs)
      | anchor h _ _ =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.anchor h) hs
        exact .key hk hc hl ha hh (hlin.trans hsp) hrest htail (hash_simple path hba (.anchor h) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.anchor h) hs)
      | alias h ht _ _ _ =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.alias h ht) hs
        exact .key hk hc hl ha hh (hlin.trans hsp) hrest htail (hash_simple path hba (.alias h ht) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.alias h ht) hs)
      | single h hn ht =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.singleQuote h hn ht) hs
        exact .key hk hc hl ha hh (hlin.trans hsp) hrest htail (hash_simple path hba (.singleQuote h hn ht) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.singleQuote h hn ht) hs)
      | double h ht =>
        obtain ⟨ha,hh⟩ := run_key_simple path hba hmode hlin hsp (.doubleQuote h ht) hs
        exact .key hk hc hl ha hh (hlin.trans hsp) hrest htail (hash_simple path hba (.doubleQuote h ht) hs hbound) hkeysrc henv hor hfloor hhistNext (map_key_simple path hba hmaphist hlin (.doubleQuote h ht) hs)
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
      exact .key hk hc hl ha hh (hlin.trans (plain_one hg)) hrest htail (hash_key_plain path hba hg hf hfree hs) hkeysrc henv hor hfloor hhistNext (hmaphist.advance path hlin hp hcorr (hind.trans had))

lemma step_scheduled_productive {floor : Nat} {target : Warrant} {docEnd : SurfPos} {i : String} {s t : ScannerState} {b e : SurfPos}
    {A B : Warrant} {m n k : Option SurfPos} {q r : SurfPos}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b docEnd) (hendoc : docEnd.chars.length≤e.chars.length) (hpos : InBody i s b)
    (hb : AtBoundary i s A q) (hphase : NativePhase i s m)
    (hprod : SProductive i A B m n q r floor) (htail : Schedule B target n k r e floor)
    (hinput : q.chars <:+ i.toList) (henv : WindowEnv i b A) (hgood : BlockGood s) (hs : scanNextToken s=.ok (some t)) : DCursor i t b e floor target := by
  have hend := Nat.le_trans hendoc (schedule_suffix htail).length_le
  have hrsub := (hprod.suffix).trans hinput
  cases hprod with
  | ordinary ho hbound _ =>
    cases ho with
    | tag ha hcu h hs' _ hlead =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.tag h hs') hs
      have hhead : q.chars.head?=some '!' := by obtain ⟨_,_,rfl⟩ := tag_head h; rfl
      have hchar : c='!' := Option.some.inj (((peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq s p c hp)).symm.trans hhead)
      subst c
      have hf := property_lead_flags path hp hb ha henv hlead
      have had : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
      have hclean := actual_property_good (bundle_of_prefix (.step path hs)).mono hd (.inr rfl) (source_right hb ha hcu hc hp) (hgood.1.preprocess hp).ad (by rw [had]; exact hf.1) (by rw [had]; exact hf.2)
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv hclean
    | anchor ha hcu h _ hlead =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.anchor h) hs
      have hhead : q.chars.head?=some '&' := by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl
      have hchar : c='&' := Option.some.inj (((peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq s p c hp)).symm.trans hhead)
      subst c
      have hf := property_lead_flags path hp hb ha henv hlead
      have had : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
      have hclean := actual_property_good (bundle_of_prefix (.step path hs)).mono hd (.inl rfl) (source_right hb ha hcu hc hp) (hgood.1.preprocess hp).ad (by rw [had]; exact hf.1) (by rw [had]; exact hf.2)
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv hclean
    | alias ha hcu h ht _ _ =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.alias h ht) hs
      have hhead : q.chars.head?=some '*' := by obtain ⟨_,_,rfl⟩ := alias_head h; rfl
      have hchar : c='*' := Option.some.inj (((peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq s p c hp)).symm.trans hhead)
      subst c
      have hclean := actual_body_good (bundle_of_prefix (.step path hs)).mono hd (by decide) (by decide) (source_right hb ha hcu hc hp) (hgood.1.preprocess hp).ad
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv hclean
    | single ha hcu h hn ht =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.singleQuote h hn ht) hs
      have hhead : q.chars.head?=some '\'' := by cases h; cases ‹GLit '\'' q _›; rfl
      have hchar : c='\'' := Option.some.inj (((peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq s p c hp)).symm.trans hhead)
      subst c
      have hclean := actual_body_good (bundle_of_prefix (.step path hs)).mono hd (by decide) (by decide) (source_right hb ha hcu hc hp) (hgood.1.preprocess hp).ad
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv hclean
    | double ha hcu h ht =>
      obtain ⟨p,c,hp,hc,hd,hct,_,_⟩ := simple_ordinary_receipt path hb (.doubleQuote h ht) hs
      have hhead : q.chars.head?=some '"' := by cases h; cases ‹GLit '"' q _›; rfl
      have hchar : c='"' := Option.some.inj (((peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq s p c hp)).symm.trans hhead)
      subst c
      have hclean := actual_body_good (bundle_of_prefix (.step path hs)).mono hd (by decide) (by decide) (source_right hb ha hcu hc hp) (hgood.1.preprocess hp).ad
      exact .block (run_content_boundary path hb hp hs hd hct) (phase_corr (.step path hs) hct) htail (from_boundary hct hbound) hrsub henv hclean
    | seq ha hc h he ht =>
      obtain ⟨hcut,hnenv⟩ := enter_collection path hb (.seq h rfl he ht) hs
      obtain ⟨hl,_⟩ := seq_value path hb ha hc h he ht hs
      obtain ⟨p,c,hpre,hcorr,hh⟩ := productive_native_landing path hb (.ordinary (.flowSeq h rfl he ht)) hs
      have hch : q.chars.head?=some '[' := by cases h <;> cases ‹GLit '[' q _› <;> rfl
      have hchar := Option.some.inj (hh.symm.trans hch)
      subst c
      have hi := source_right hb ha hc hcorr hpre
      have hi' : p.currentIndent<(p.col:Int) := by
        change (adOf p).currentIndent < ((adOf p).col:Int) at hi
        rwa [adOf_preserves_col,adOf_preserves_indent] at hi
      have hp := GrammarFlowDanglingPark.start path hpre hs hb.depth (.inl rfl) hi' (hgood.1.preprocess hpre)
      exact .flow hcut hnenv ⟨⟨_,hl⟩,hp⟩ htail hbound henv
    | map ha hc h he ht =>
      obtain ⟨hcut,hnenv⟩ := enter_collection path hb (.map h rfl he ht) hs
      obtain ⟨hl,_⟩ := map_value path hb ha hc h he ht hs
      obtain ⟨p,c,hpre,hcorr,hh⟩ := productive_native_landing path hb (.ordinary (.flowMap h rfl he ht)) hs
      have hch : q.chars.head?=some '{' := by cases h <;> cases ‹GLit '{' q _› <;> rfl
      have hchar := Option.some.inj (hh.symm.trans hch)
      subst c
      have hi := source_right hb ha hc hcorr hpre
      have hi' : p.currentIndent<(p.col:Int) := by
        change (adOf p).currentIndent < ((adOf p).col:Int) at hi
        rwa [adOf_preserves_col,adOf_preserves_indent] at hi
      have hp := GrammarFlowDanglingPark.start path hpre hs hb.depth (.inr rfl) hi' (hgood.1.preprocess hpre)
      exact .flow hcut hnenv ⟨⟨_,hl⟩,hp⟩ htail hbound henv
  | nodePlain ha hc hg hcomment hfollow _ _ =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.nodePlain ha hc hg hcomment hfollow) hs
    have hq := (skipSep_stop (plain_multi_sepStop hg)).symm.trans hb.aligned
    have hfree := body_free path hdoc hpos hp hcorr hq (plain_multi_strict hg) hend
    have hscan := actual_plain_scan hb.depth hp hs hcorr (ctx:=.flowOut) hg hfree
    obtain ⟨d,he,hd,_,_,_⟩ := actual_plain_receipt hb.depth hp hs hcorr (ctx:=.flowOut) hg hfree
    obtain ⟨k,rest,hq0,hf⟩ := plain_facts (show SNsPlain _ .flowOut q r from hg)
    have hk : k=c := Option.some.inj (by rw [hq0] at hh; exact hh)
    subst d; subst k
    have hclean := actual_body_good (bundle_of_prefix (.step path hs)).mono hd hf.noAnchor hf.noTag (source_right hb ha hc hcorr hp) (hgood.1.preprocess hp).ad
    exact .block (run_plain_atom path hb ha hc hg hcomment hfollow hcorr hp hs hfree hscan)
      (plain_owned_phase path (hb.env _ ha) hc hb.aligned hcorr hp hs hg hcomment hfollow hfree hscan) htail
      (hash_node_plain path (hb.env _ ha) hc hb.aligned hcorr hp hs hg hcomment hfollow hfree hscan) hrsub henv hclean
  | literal ha hc hg hsrc _ _ =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.literal ha hc hg hsrc) hs
    have hq : q.chars.head?=some '|' := by cases hg; rfl
    have he : c='|' := Option.some.inj (hh.symm.trans hq)
    subst c
    have hd := scalar_dispatch hb.depth hp hs (.inl rfl)
    exact DCursor.block (m:=none) (run_scalar_atom path hb ha hc hsrc hcorr hp hs (.inl rfl) hd)
      (L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_ska (.inl rfl) hd) htail (hash_scalar (.inl rfl) hd) hrsub henv (actual_body_good (bundle_of_prefix (.step path hs)).mono hd (by decide) (by decide) (source_right hb ha hc hcorr hp) (hgood.1.preprocess hp).ad)
  | folded ha hc hg hsrc _ _ =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.folded ha hc hg hsrc) hs
    have hq : q.chars.head?=some '>' := by cases hg; rfl
    have he : c='>' := Option.some.inj (hh.symm.trans hq)
    subst c
    have hd := scalar_dispatch hb.depth hp hs (.inr rfl)
    exact DCursor.block (m:=none) (run_scalar_atom path hb ha hc hsrc hcorr hp hs (.inr rfl) hd)
      (L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_ska (.inr rfl) hd) htail (hash_scalar (.inr rfl) hd) hrsub henv (actual_body_good (bundle_of_prefix (.step path hs)).mono hd (by decide) (by decide) (source_right hb ha hc hcorr hp) (hgood.1.preprocess hp).ad)
  | dash hor hr hl hblank horigin _ =>
    obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path hb (.dash hl hblank) hs
    have hq : q.chars='-'::r.chars := by cases hl; rfl
    have he : c='-' := by rw [hq] at hh; exact Option.some.inj hh.symm
    subst c
    have hd := dispatch_dash hb.depth hp hs hc hq hblank
    exact DCursor.block (m:=none) (run_dash_atom path hb hp hs hc hl hd)
      (L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed hd) htail (hash_dash (ad_corr hc) hl hblank hd) hrsub (henv.add_nonkey hinput (mark_in_body hb hpos (skipSep_stop (lit_sepStop hl (by decide)))) (by intro h; cases h) (by intro k he; cases he) (by intro k he; cases he) (by intro k he; cases he)) (dash_good hd)
  | question hor hr hl hf hmap _ =>
    obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path hb (.question hl hf) hs
    have hq : q.chars='?'::r.chars := by cases hl; rfl
    have he : c='?' := by rw [hq] at hh; exact Option.some.inj hh.symm
    subst c
    have hblank : blankHead r.chars=true := by cases hl; exact blankBool_head hf.2
    have hd := dispatch_question hb.depth hp hs hc hq hblank
    exact DCursor.block (m:=none) (run_question_atom path hb hp hs hc hl hd)
      (L4YAML.Proofs.PreprocessIndentStable.scanKey_simpleKeyAllowed hd) htail (hash_question (ad_corr hc) hl hblank hd) hrsub
      (henv.add_key hinput (by
        have he : q=skipSep (surf i s) := (skipSep_stop (lit_sepStop hl (by decide))).symm.trans hb.aligned
        rcases hpos with h|h
        · rw [he,h]; exact Nat.le_refl _
        · rw [he]; exact Nat.le_of_lt h)) (question_good hd)
  | explicitColon hor hr hl hf _ hlink _ =>
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hb hl hf hs
    have hready := phase_ready path hphase hr (by cases hl; simp)
    have hact := mode_prepare (.fresh rfl hready) hb.depth hp hcorr (.refl _)
    exact DCursor.block (m:=none) (run_effective_direct_colon path hb hp hs hcorr hl hd (renewed_direct hb.depth hready hp hcorr)).1
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail (hash_colon (ad_corr hcorr) hl hf hd) hrsub (henv.add_value hinput (mark_in_body hb hpos (skipSep_stop (lit_sepStop hl (by decide)))) (colon_key_ready path hp hcorr hact.possible) ⟨docEnd,s,p,A,m,r,hdoc,path,hp,hcorr,hb,hphase,hr,hl,
        henv.source,hlink,hf,henv.keyBound,Nat.le_trans hend (glit_suffix hl).length_le⟩) (value_good hd)
  | emptyColon hor hr hl hf _ _ =>
    obtain ⟨p,hp,hcorr,hd⟩ := actual_colon_receipt path hb hl hf hs
    have hready := phase_ready path hphase hr (by cases hl; simp)
    have hact := mode_prepare (.fresh rfl hready) hb.depth hp hcorr (.refl _)
    exact DCursor.block (m:=none) (run_effective_direct_colon path hb hp hs hcorr hl hd (renewed_direct hb.depth hready hp hcorr)).2
      (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd) htail (hash_colon (ad_corr hcorr) hl hf hd) hrsub (henv.add_nonkey hinput (mark_in_body hb hpos (skipSep_stop (lit_sepStop hl (by decide)))) (fun _ => colon_key_ready path hp hcorr hact.possible) (by intro k he; cases he) (by intro k he; cases he) (by intro k he; cases he)) (value_good hd)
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
    (h : DCursor i s b e floor target) (hs : scanNextToken s=.ok (some t)) :
    (AtBoundary i s target e ∧ BlockGood s) ∨ DCursor i t b e floor target := by
  cases h with
  | block hb hphase hlin hhash hinput henv hgood =>
    rcases next_scheduled_window hlin hb hphase hinput henv with ⟨hd,_,_⟩|⟨C,D,k,l,a,r,hba,hpa,hprod,hsrc,hsourceEnv,hrest⟩
    · exact .inl ⟨hd,hgood⟩
    · exact .inr (step_scheduled_productive path hdoc hendoc hpos hba hpa hprod hrest hsrc hsourceEnv hgood hs)
  | flow hcut henv hLayout ht hbound hsourceEnv =>
    have hf : s.inFlow=true := by have hp := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    rcases step_collection path hcut henv hdoc (hinside hf) (Nat.le_trans hendoc (schedule_suffix ht).length_le) hs with hb|⟨hc,he⟩
    · have hcorr := collection_close_corr path hcut hdoc (hinside hf) (Nat.le_trans hendoc (schedule_suffix ht).length_le) hs hb.depth
      obtain ⟨pre,hpre,_⟩ := hcorr.input_prefix
      have hsub : _ <:+ i.toList := ⟨pre,by rw [←prefix_input (.step path hs),hpre]⟩
      exact .inr (.block hb (phase_corr (.step path hs) hcorr) ht (from_boundary hcorr hbound) hsub hsourceEnv (by
        have hclean := GrammarFlowDanglingPark.protected_close path (by simpa [ScannerState.inFlow] using hf) hb.depth hLayout.2 hs
        have hnon := close_nonprop path (by simpa [ScannerState.inFlow] using hf) hb.depth hs
        exact ⟨good_of_clear hnon,hclean⟩))
    · obtain ⟨ev,hp⟩ := hLayout.1
      obtain ⟨now,later,_,hl⟩ := GrammarPropertyNativeFlow.step hm path hf hp hdoc hpos (Nat.le_trans hendoc (schedule_suffix ht).length_le) hs
      exact .inr (.flow hc he ⟨⟨later,hl⟩, GrammarFlowDanglingPark.protected_step path hf (collection_depth (.step path hs) hc) hLayout.2 hs⟩ ht hbound hsourceEnv)
  | key hk hc hl hb hm hline hprog ht hhash hkeysrc hsourceEnv hor hfloor hhist hmaphist =>
    exact .inr (step_scheduled_key path hdoc hendoc hpos hk hc hl hb (.held hm) hline hprog ht hkeysrc hsourceEnv hor hfloor hhist hmaphist hs)
  | keyFlow hk hc hl hcut henv hLayout hp hline hprog ht hbound hkeysrc hsourceEnv hor hfloor hhist hmaphist =>
    have hf : s.inFlow=true := by have hp := collection_depth path hcut; simp [ScannerState.inFlow]; omega
    have he := Nat.le_trans (Nat.le_trans (Nat.le_trans hendoc (schedule_suffix ht).length_le) (glit_suffix hl).length_le)
      (key_suffix hprog).length_le
    have hhistNext := hhist.transport (flow_stamp path hf hs)
    have hmapNext := hmaphist.flow hf hs
    rcases step_key_collection path hcut henv hp hline hdoc (hinside hf) he hs with ⟨hb,hh⟩|⟨hc',he',hp'⟩
    · have hcorr := collection_close_corr path hcut hdoc (hinside hf) he hs hb.depth
      exact .inr (.key hk hc hl hb hh hline hprog ht (from_boundary hcorr hbound) hkeysrc hsourceEnv hor hfloor hhistNext hmapNext)
    · obtain ⟨ev,hp⟩ := hLayout
      obtain ⟨now,later,_,hl'⟩ := GrammarPropertyNativeFlow.step hm path hf hp hdoc hpos he hs
      exact .inr (.keyFlow hk hc hl hc' he' ⟨later,hl'⟩ hp' hline hprog ht hbound hkeysrc hsourceEnv hor hfloor hhistNext hmapNext)


lemma step_scheduled_body {i : String} {s t : ScannerState} {b e : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (hpos : InBody i s b)
    (hinside : s.inFlow=true → (skipSep (surf i s)).chars.length<b.chars.length)
    (h : DCursor i s b e) (hs : scanNextToken s=.ok (some t)) :
    (AtBoundary i s (RootEnv b) e ∧ BlockGood s) ∨ DCursor i t b e :=
  step_scheduled_body_at hm path hdoc (Nat.le_refl _) hpos hinside h hs

lemma cursor_hash {floor : Nat} {target : Warrant} {i : String} {s : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hcur : DCursor i s b e floor target) (hz : s.flowLevel=0) : HashReady s := by
  cases hcur with
  | block _ _ _ h _ _ _ => exact h
  | key _ _ _ _ _ _ _ _ h _ _ _ _ => exact h
  | flow hcut _ _ _ _ _ => have h := collection_depth path hcut; omega
  | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ => have h := collection_depth path hcut; omega


end L4YAML.Tests.Guards.GrammarDanglingBody
