module
import all L4YAML.Proofs.Serialization.TraceOf.ContentBridge
public import L4YAML.Proofs.GrammarEquivalence.GrammarPreprocessTab
public import L4YAML.Proofs.GrammarEquivalence.GrammarBadTabPhase
public import L4YAML.Proofs.GrammarEquivalence.StreamTabSites

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarEntryOrigin L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutStreamRun
open L4YAML.Tests.Guards.GrammarLayoutStreamPlan L4YAML.Tests.Guards.GrammarLayoutBodyRun
open L4YAML.Tests.Guards.GrammarBadTabLanding L4YAML.Tests.Guards.GrammarBadTabPhase
open L4YAML.Tests.Guards.GrammarSourceTabFloor L4YAML.Tests.Guards.GrammarPreprocessTab
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarFlowSeparationNative
open L4YAML.Tests.Guards.GrammarLayoutKeyProgram L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarEntryRenewal
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarFullPreprocessTab

lemma anchor_nonwhite {i : String} {q r : SurfPos}
    (h : LastNonWhite q r) (hs : q.chars<:+i.toList) : SourceAnchor i r := by
  obtain ⟨pre,hpre⟩ := hs
  obtain ⟨mid,c,hm,hc⟩ := h
  exact .inr (.inr ⟨pre++mid,c,by rw [←hpre,hm,List.append_assoc],hc⟩)

lemma owner_anchor {i : String} {b q : SurfPos} {A : Warrant} {o : Owner}
    (henv : WindowEnv i b A) (ha : A o) (hstart : OwnerStart o q) : SourceAnchor i q := by
  have hs := henv.source o ha
  cases hstart with
  | root => exact henv.rootAnchor _ ha
  | sequence h | explicitKey h | explicitValue h | emptyValue h =>
    exact anchor_nonwhite (GLit_last h (by decide)) hs
  | implicitValue h _ => exact anchor_nonwhite (GLit_last h (by decide)) hs.2

lemma custody_source {i : String} {o : Owner} {q : SurfPos}
    (hs : OwnerInput i o) (h : Custody o q) : q.chars<:+i.toList := by
  obtain ⟨a,ha,hpath⟩ := h
  obtain ⟨hs',hf⟩ := owner_start_tab_floor ha hs
  exact (prep_steps_tab_floor hpath hs' (owner_start_ge ha) hf).1

lemma gap_anchor {i : String} {b gap : SurfPos} {A : Warrant} {o : Owner}
    (henv : WindowEnv i b A) (ha : A o)
    (h : OwnerStart o gap ∨ ∃ p, Custody o p ∧ LastNonWhite p gap) : SourceAnchor i gap := by
  rcases h with hs|⟨p,hcu,hp⟩
  · exact owner_anchor henv ha hs
  · exact anchor_nonwhite hp (custody_source (henv.source o ha) hcu)

lemma anchor_cannot_inside_white_line {i : String} {a gap q : SurfPos}
    (ha : a.chars<:+i.toList) (hg : gap.chars<:+i.toList)
    (hz : a.col=0) (hf : GStar SSWhite a q) (hinline : GStar SSWhite gap q)
    (hpos : 0<gap.col) (hneq : q.chars≠[]) (hanchor : SourceAnchor i gap) : False := by
  obtain ⟨ws,hws,hall,hcol⟩ := GStar_SSWhite_chars' hf
  obtain ⟨tail,htail,_,hc⟩ := GStar_SSWhite_chars' hinline
  have hlen : gap.chars.length<a.chars.length := by
    rw [hws,htail,List.length_append,List.length_append]
    omega
  obtain ⟨mid,hm⟩ := List.suffix_of_suffix_length_le hg ha (by omega)
  have hm' : a.chars=mid++gap.chars := hm.symm
  have hmid : mid≠[] := by
    intro h; rw [h,List.nil_append] at hm'; have he := congrArg List.length hm'; omega
  have hdet : ws=mid++tail := List.append_cancel_right (by rw [←hws,hm',htail,List.append_assoc])
  rcases hanchor with h0|h0|⟨pre,c,hpre,hn⟩
  · omega
  · have hq := (GStar_SSWhite_suffix hinline).length_le
    rw [h0] at hq
    exact hneq (List.eq_nil_of_length_eq_zero (by simpa using hq))
  · obtain ⟨ap,hap⟩ := ha
    have he : ap++mid=pre++[c] := List.append_cancel_right (by rw [List.append_assoc,←hm',hap,hpre]; simp [List.append_assoc])
    have hl := congrArg List.getLast? he
    rw [List.getLast?_append] at hl
    cases hlast : mid.getLast? with
    | none => exact hmid ((List.getLast?_eq_none_iff).mp hlast)
    | some d =>
      simp [hlast] at hl
      subst d
      have hwhite := hall c (by rw [hdet]; exact List.mem_append.mpr (.inl (List.mem_of_getLast? hlast)))
      rw [hn] at hwhite; contradiction

lemma top_source_tabs_false {i : String} {s : ScannerState} {A : Warrant} {b q : SurfPos}
    {o : Owner} (hin : s.input=i) (henv : WindowEnv i b A) (ha : A o)
    (ho : o.floor=0) (hn : s.currentIndent<0) (htop : TopOrigin o q)
    (hbad : BadTab s q) (hfull : FullLineBad s q)
    (hoff : ∀ c, q.chars.head?=some c → ¬OffLine c) : False := by
  obtain ⟨a,start,gap,c,hcu,hstart,hgap,hsep,htab,hanchor⟩ := htop
  have haSrc := custody_source (henv.source o ha) hcu
  have hsSrc := hstart.trans haSrc
  have hgSrc := hgap.trans hsSrc
  have hanchor' := gap_anchor henv ha hanchor
  rcases hfull with ⟨line,hls,hz,hw⟩|⟨d,hd,hOff⟩
  · have hls' : line.chars<:+i.toList := by simpa [hin] using hls
    have hmain (hinline : SSeparateInLine gap q) (hpos : 0<gap.col) : False :=
      anchor_cannot_inside_white_line hls' hgSrc hz hw (whites_of_separateInLine hinline) hpos hbad.headNonempty hanchor'
    have hcase (hs : SSeparateLines 0 gap q) : False := by
      obtain ⟨hpos,hi⟩ := bad_tab_top_inline_frontier hin hsSrc hgap (by rwa [ho] at htab) hs hn hbad
      exact hmain hi hpos
    have hkey (hinline : SSeparateInLine gap q) : False := by
      by_cases hz' : gap.col=0
      · have htabbed := bad_tab_triggers_top hin hsSrc hgap hz' (whites_of_separateInLine hinline) hbad
        have he := htab ho htabbed
        have hfail := hbad.stream hn
        rw [he] at hfail; contradiction
      · exact hmain hinline (by omega)
    cases c <;> rw [ho] at hsep <;> first | exact hcase hsep | exact hkey hsep
  · exact (hoff d hd hOff).elim

lemma plain_first_head_onLine {ctx : YamlContext} {q r : SurfPos} {c : Char}
    (h : SNsPlainFirst ctx q r) (hc : q.chars.head?=some c) : ¬OffLine c := by
  cases h with
  | nonIndicator ch rest col hsafe hind =>
    simp at hc; subst ch
    have hn : isNsChar c := by cases ctx <;> first | exact hsafe | exact hsafe.1
    unfold OffLine
    rw [(isPrintable_iff c).mpr hn.2.2.1]
    simp [hn.2.2.2]
  | dashSafe _ _ _ _ => simp at hc; subst c; unfold OffLine; decide
  | colonSafe _ _ _ _ => simp at hc; subst c; unfold OffLine; decide
  | questionSafe _ _ _ _ => simp at hc; subst c; unfold OffLine; decide

lemma plain_multi_onLine {n : Nat} {ctx : YamlContext} {q r : SurfPos} {c : Char}
    (h : SNsPlainMultiLine n ctx q r) (hc : q.chars.head?=some c) : ¬OffLine c := by
  cases h
  rename_i m h1 hs
  cases h1
  exact plain_first_head_onLine (by assumption) hc

lemma plain_one_onLine {ctx : YamlContext} {q r : SurfPos} {c : Char}
    (h : SNsPlainOneLine ctx q r) (hc : q.chars.head?=some c) : ¬OffLine c := by
  cases h
  exact plain_first_head_onLine (by assumption) hc

open L4YAML.Tests.Guards.GrammarHashReady

lemma productive_preprocess_tab {i : String} {s : ScannerState} {A B : Warrant}
    {m n : Option SurfPos} {b q r : SurfPos} {l c : Nat}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (h : SProductive i A B m n q r)
    (henv : WindowEnv i b A) : scanNextToken_preprocess s≠.error (.tabInIndentation l c) := by
  intro he
  have hstop := productive_sepStop h.source
  have hfloor := productive_bad_tab_frontier path hb h henv.source he
  have hbad := bad_at_selected path hb hstop he
  obtain ⟨p,hp⟩ := corr_of_prefix path
  have hfull := bad_preprocess_full_line path hb.depth hp he
  rw [←surf_of_corr (prefix_input path) hp,←hb.aligned,skipSep_stop hstop] at hfull
  have hn : s.currentIndent<0 := by unfold NativeFloor at hfloor; omega
  cases h with
  | ordinary ho _ _ => exact (ordinary_preprocess_tab path hb ho henv.source l c he).elim
  | dash hor _ _ _ _ | question hor _ _ _ _ | explicitColon hor _ _ _ _ _ _ | emptyColon hor _ _ _ _ _ | implicitPair hor _ _ _ _ _ _ =>
    exact (entry_preprocess_tab path hb hstop hor l c he).elim
  | nodePlain ha hcu hp' _ _ htop _ =>
    have ho := (warrant_floor_at_custody (hb.env _ ha) hcu hb.aligned).1
    exact top_source_tabs_false (prefix_input path) henv ha (ho.symm.trans hfloor) hn htop hbad hfull (fun d hd => plain_multi_onLine hp' hd)
  | literal ha hcu hg _ htop _ =>
    have ho := (warrant_floor_at_custody (hb.env _ ha) hcu hb.aligned).1
    apply top_source_tabs_false (prefix_input path) henv ha (ho.symm.trans hfloor) hn htop hbad hfull
    intro d hd
    have hh : q.chars.head?=some '|' := by cases hg; rfl
    rw [hh] at hd; cases hd; unfold OffLine; decide
  | folded ha hcu hg _ htop _ =>
    have ho := (warrant_floor_at_custody (hb.env _ ha) hcu hb.aligned).1
    apply top_source_tabs_false (prefix_input path) henv ha (ho.symm.trans hfloor) hn htop hbad hfull
    intro d hd
    have hh : q.chars.head?=some '>' := by cases hg; rfl
    rw [hh] at hd; cases hd; unfold OffLine; decide


open L4YAML.Tests.Guards.GrammarFloorInterior

lemma key_ordinary_onLine {q r : SurfPos} {c : Char} (h : KeyOrdinary q r)
    (hc : q.chars.head?=some c) : ¬OffLine c := by
  cases h with
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hc; subst c; unfold OffLine; decide
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hc; subst c; unfold OffLine; decide
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hc; subst c; unfold OffLine; decide
  | seq h _ _ => rw [(seq_source_head_strict h).1] at hc; cases hc; unfold OffLine; decide
  | map h _ _ => rw [(map_source_head_strict h).1] at hc; cases hc; unfold OffLine; decide
  | single h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hc; subst c; unfold OffLine; decide
  | double h _ => cases h; cases ‹GLit '"' q _›; simp at hc; subst c; unfold OffLine; decide

lemma key_productive_onLine {q r : SurfPos} {c : Char} (h : KeyProductive q r)
    (hc : q.chars.head?=some c) : ¬OffLine c := by
  cases h with
  | ordinary h _ _ => exact key_ordinary_onLine h hc
  | plain h _ => exact plain_one_onLine h hc

lemma key_line_preprocess_tab {i : String} {s : ScannerState} {A : Warrant}
    {key q colon : SurfPos} {ev : List Event} {l c : Nat}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q)
    (hk : TImplicitKey key colon ev) (hlin : LineSpan key q)
    (hor : EntryOriginIn i A key) (hsrc : key.chars<:+i.toList)
    (hstop : SepStop q) (hoff : ∀ d, q.chars.head?=some d → ¬OffLine d) :
    scanNextToken_preprocess s≠.error (.tabInIndentation l c) := by
  intro he
  have hkStop := nsP_sepStop ((key_head hk).mono (fun _ _ => flowP_ns))
  obtain ⟨pre,hpre,hno,hcol⟩ := hlin
  cases pre with
  | nil =>
    have hq : key=q := by cases key; cases q; simp_all
    subst q
    exact entry_preprocess_tab path hb hkStop hor l c he
  | cons d tl =>
    obtain ⟨x,hx⟩ := corr_of_prefix path
    have hfull := bad_preprocess_full_line path hb.depth hx he
    rw [←surf_of_corr (prefix_input path) hx,←hb.aligned,skipSep_stop hstop] at hfull
    rcases hfull with ⟨a,ha,hz,hw⟩|⟨d,hd,hOff⟩
    · have hsrc' : a.chars<:+i.toList := by simpa [prefix_input path] using ha
      obtain ⟨ws,hws,hall,hcol'⟩ := GStar_SSWhite_chars' hw
      have hlen : key.chars.length≤a.chars.length := by rw [hws,hpre,List.length_append,List.length_append]; omega
      obtain ⟨before,hbefore⟩ := List.suffix_of_suffix_length_le hsrc hsrc' hlen
      have heq : ws=before++d::tl := List.append_cancel_right (by rw [←hws,←hbefore,hpre,List.append_assoc])
      have hd := hall d (by rw [heq]; exact List.mem_append.mpr (.inr (by simp)))
      have hhead : key.chars.head?=some d := by rw [hpre]; rfl
      obtain ⟨cs,col⟩ := key
      cases cs with
      | nil => simp at hhead
      | cons x xs =>
        simp at hhead; subst x
        exact hkStop.1 (by simpa [isWhiteSpaceBool,isSpaceBool,isTabBool] using hd)
    · exact (hoff d hd hOff).elim

lemma body_preprocess_tab {i : String} {s : ScannerState} {b e : SurfPos}
    (hm : Member i) (path : ScanPrefix i s) (hcur : RCursor i s b e) (l c : Nat) :
    AtBoundary i s (RootEnv b) e ∨ scanNextToken_preprocess s≠.error (.tabInIndentation l c) := by
  cases hcur with
  | block hb hphase hlin hhash hsrc henv =>
    rcases next_scheduled_window hlin hb hphase hsrc henv with ⟨hd,_,_⟩|⟨_,_,_,_,_,_,hba,_,hprod,_,hw,_⟩
    · exact .inl hd
    · exact .inr (productive_preprocess_tab path hba hprod hw)
  | flow ht _ _ _ _ _ =>
    exact .inr (member_flow_preprocess_tab hm path (by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega) l c)
  | key hk hcolon hl hb hmode hline hprog ht hhash hkeysrc henv hor _ hhist =>
    rcases key_next hprog hb hline with ⟨hbc,hlin⟩|⟨a,r,hba,hlin,hprod,hrest⟩
    · have hstop := GrammarLicensedExecution.lit_sepStop hl (by decide)
      exact .inr (key_line_preprocess_tab path hbc hk hlin hor hkeysrc hstop
        (by intro d hd; cases hl; simp at hd; subst d; unfold OffLine; decide))
    · exact .inr (key_line_preprocess_tab path hba hk hlin hor hkeysrc (productive_sepStop (KeyProductive.source (A:=fun _ => True) hprod))
        (fun d hd => key_productive_onLine hprod hd))
  | keyFlow _ _ _ ht _ _ _ _ _ _ _ _ _ _ _ =>
    exact .inr (member_flow_preprocess_tab hm path (by have hdep := collection_depth path ht; simp [ScannerState.inFlow]; omega) l c)

lemma bad_boundary {i : String} {s : ScannerState} {q : SurfPos} {ready : Bool} {l c : Nat}
    (path : ScanPrefix i s) (hb : RStreamBoundary i s ready q)
    (hstop : skipSep q=q) (he : scanNextToken_preprocess s=.error (.tabInIndentation l c)) :
    BadTab s q := by
  obtain ⟨x,hx⟩ := corr_of_prefix path
  have hbad := bad_preprocess hx he
  rw [←surf_of_corr (prefix_input path) hx,←hb.aligned,hstop] at hbad
  exact hbad

lemma bad_col_zero {s : ScannerState} {q : SurfPos} (h : BadTab s q) (hz : q.col=0) : False := by
  obtain ⟨a,_,hw,ht,_⟩ := h.bad
  obtain ⟨ws,hws,_,hcol⟩ := GStar_SSWhite_chars' hw
  have he : ws=[] := List.eq_nil_of_length_eq_zero (by omega)
  rw [he,List.nil_append] at hws
  have hstop := h.stop
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => simp [hws] at ht
  | cons d tl =>
    rw [hws] at ht
    simp at ht; subst d
    exact hstop.1 (.inr rfl)


lemma boundary_preprocess_tab {i : String} {s : ScannerState} {ready : Bool} {q f : SurfPos}
    (hm : Member i) (path : ScanPrefix i s)
    (ht : RStreamPlan ready q f) (hend : f.chars=[]) (hb : RStreamBoundary i s ready q)
    (l c : Nat) : scanNextToken_preprocess s≠.error (.tabInIndentation l c) := by
  induction ht with
  | @nil ready q =>
    intro he
    have hs : skipSep q=q := by cases q; simp_all [skipSep,skip]
    exact (bad_boundary path hb hs he).headNonempty hend
  | trivia hsub he hline _ ih =>
    exact ih hend ⟨hb.depth,he.symm.trans hb.aligned,hb.root,hsub.trans hb.suffix,hb.hash,atLine_anchor hline⟩
  | @directive ready q r f h hc _ _ =>
    intro he
    have hstop : skipSep q=q := by obtain ⟨d,cs,col,rfl,hd⟩ := directive_head h; subst d; rfl
    exact bad_col_zero (bad_boundary path hb hstop he) hc
  | start h _ _ _ =>
    intro he
    cases h
    exact bad_col_zero (bad_boundary path hb rfl he) rfl
  | finish h _ _ _ =>
    intro he
    cases h
    exact bad_col_zero (bad_boundary path hb rfl he) rfl
  | @body q r f ev hbody hcompleted ht ih =>
    obtain ⟨k,hlin,_⟩ := hcompleted
    have hw := warrant_at_marker (.root q) path hb.depth (hb.root rfl).1 hb.aligned
    have hba : AtBoundary i s (RootEnv q) q := ⟨fun o ho => ho.symm ▸ hw,hb.aligned,hb.depth⟩
    have hsrc := hb.suffix.trans (behindMark_suffix i.toList)
    have hcur : RCursor i s q r := RCursor.block (m:=none) hba (hb.root rfl).2 hlin hb.hash hsrc (WindowEnv.root hsrc hb.anchor)
    rcases body_preprocess_tab hm path hcur l c with hd|hn
    · exact ih hend ⟨hd.depth,hd.aligned,by simp,(schedule_suffix hlin).trans hb.suffix,hb.hash,bare_end_anchor hbody⟩
    · exact hn
  | forget _ ih => exact ih hend ⟨hb.depth,hb.aligned,by simp,hb.suffix,hb.hash,hb.anchor⟩

lemma member_preprocess_tab {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (l c : Nat) :
    scanNextToken_preprocess s≠.error (.tabInIndentation l c) := by
  cases stream_cursor hm path with
  | boundary hb ht he => exact boundary_preprocess_tab hm path ht he hb l c
  | body hdoc _ _ hcur ht he hsub =>
    rcases body_preprocess_tab hm path hcur l c with hd|hn
    · exact boundary_preprocess_tab hm path ht he ⟨hd.depth,hd.aligned,by simp,hsub,cursor_hash path hcur hd.depth,doc_window_end_anchor hdoc⟩ l c
    · exact hn

lemma prep_tab_closed : StreamTabSites.PrepTab := by
  intro i s hm path
  constructor
  intro e he
  cases e <;> first | exact True.intro | exact (member_preprocess_tab hm path _ _ he).elim

lemma scan0 : L4YAML.Tests.Guards.IffGapCensus.ScansAt 0 :=
  StreamTabSites.exact_tab_preprocess.mpr prep_tab_closed

end L4YAML.Tests.Guards.GrammarFullPreprocessTab
