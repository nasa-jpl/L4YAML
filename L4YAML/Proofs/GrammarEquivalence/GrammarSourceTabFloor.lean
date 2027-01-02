module
import all L4YAML.Proofs.Serialization.TraceOf.ContentBridge
public import L4YAML.Proofs.GrammarEquivalence.GrammarBadTabLanding
public import L4YAML.Proofs.Serialization.TraceOf.ContentBridge

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Tests.Guards.GrammarEntryTab L4YAML.Tests.Guards.GrammarBadTabLanding
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.GrammarSourceTabFloor

/-- Any actual tab in a contiguous source-white prefix of this landing is
at or to the right of the licensed owner's floor. The source suffix and
exact span length prevent a fabricated prehistory or column. -/
def TabFloor (i : String) (n : Nat) (q : SurfPos) : Prop :=
  ∀ (a : SurfPos) (ws : List Char), a.chars<:+i.toList →
    a.chars=ws++q.chars → (∀ c∈ws, isWhiteSpaceBool c=true) →
    q.col=a.col+ws.length → a.chars.head?=some '\t' → n≤a.col

lemma TabFloor.zero (i : String) (q : SurfPos) : TabFloor i 0 q := by
  intro a ws _ _ _ _ _; exact Nat.zero_le _

lemma tab_floor_last_nonwhite {i : String} {n : Nat} {q r : SurfPos}
    (hs : q.chars<:+i.toList) (hl : LastNonWhite q r) (hn : n≤r.col) :
    TabFloor i n r := by
  intro a ws ha hw hall hcol htab
  cases ws with
  | nil => simp at hcol; omega
  | cons d tl =>
    have he : d='\t' := by rw [hw] at htab; simpa using htab
    subst d
    obtain ⟨pre,hpre⟩ := hs
    obtain ⟨mid,c,hm,hc⟩ := hl
    have hi : i.toList=(pre++mid++[c])++r.chars := by
      rw [←hpre,hm]; simp [List.append_assoc]
    obtain ⟨ap,hap⟩ := ha
    have hraw : ap++'\t'::tl=pre++mid++[c] := List.append_cancel_right (by rw [List.append_assoc,←hw,hap,hi])
    have hend : EndsNonWhite (pre++mid++[c]) :=
      .inr ⟨pre++mid,c,rfl,
        (by intro e; subst c; cases hc),
        (by intro e; subst c; cases hc)⟩
    have hsub : '\t'::tl<:+(pre++mid++[c])++List.replicate 0 ' ' := ⟨ap,by simpa using hraw⟩
    exact (no_tab_suffix_spaces hend hsub
      (fun ch hm => by simpa [isWhiteSpaceBool,isSpaceBool,isTabBool] using hall ch hm) (by simp)).elim

lemma tab_floor_inline {i : String} {n : Nat} {q r : SurfPos}
    (hs : q.chars<:+i.toList) (hq : n≤q.col) (hf : TabFloor i n q)
    (h : GStar SSWhite q r) : TabFloor i n r := by
  intro a ws ha hw hall hcol htab
  by_cases hge : q.col≤a.col
  · omega
  · obtain ⟨tail,htail,_,hcol'⟩ := GStar_SSWhite_chars' h
    have hlen : q.chars.length≤a.chars.length := by
      rw [hw,htail,List.length_append,List.length_append]; omega
    obtain ⟨pre,hpre⟩ := List.suffix_of_suffix_length_le hs ha hlen
    have he : a.chars=pre++q.chars := hpre.symm
    have hws : ws=pre++tail := List.append_cancel_right (by rw [←hw,he,htail,List.append_assoc])
    have hcolq : q.col=a.col+pre.length := by rw [hws,List.length_append] at hcol; omega
    exact hf a pre ha he (fun c hc => hall c (by rw [hws]; simp [hc])) hcolq htab

lemma tab_floor_line_prefix {i : String} {n : Nat} {q r : SurfPos}
    (hs : q.chars<:+i.toList) (hline : AtLine q) (h : SFlowLinePrefix n q r) :
    TabFloor i n r := by
  intro a ws ha hw hall hcol htab
  by_cases hn : n≤a.col
  · exact hn
  · exfalso
    cases h with
    | mk _ _ hi ho =>
      rename_i mid
      have hz : q.col=0 := by
        rcases hline with h|h
        · exact h
        · have hin := indent_chars hi
          rw [h] at hin
          have hlen := congrArg List.length hin
          simp at hlen
          omega
      have hmc : mid.col=n := by rw [sindent_col hi,hz]; simp
      have hw' := L4YAML.Proofs.Acceptance.GOpt_sepInLine_to_gstar ho
      obtain ⟨tail,htail,_,hc'⟩ := GStar_SSWhite_chars' hw'
      have hlen : mid.chars.length≤a.chars.length := by
        rw [htail,hw,List.length_append,List.length_append]; omega
      have hmid : mid.chars<:+i.toList := (sIndent_suffix hi).trans hs
      obtain ⟨pre,hpre⟩ := List.suffix_of_suffix_length_le hmid ha hlen
      have hpre' : a.chars=pre++mid.chars := hpre.symm
      have hplen : pre.length=n-a.col := by
        have he : ws=pre++tail := List.append_cancel_right (by rw [←hw,hpre',htail,List.append_assoc])
        rw [he,List.length_append] at hcol
        omega
      have hqa : a.chars<:+q.chars := List.suffix_of_suffix_length_le ha hs (by
        rw [hpre',indent_chars hi,List.length_append,List.length_append,List.length_replicate]; omega)
      obtain ⟨front,hfront⟩ := hqa
      have hcat : front++pre=List.replicate n ' ' := List.append_cancel_right
        (by rw [List.append_assoc,←hpre',hfront,indent_chars hi])
      have hnonempty : pre≠[] := by intro he; simp [he] at hplen; omega
      cases pre with
      | nil => contradiction
      | cons d tl =>
        rw [hpre'] at htab
        simp at htab; subst d
        have hm : '\t'∈List.replicate n ' ' := by rw [←hcat]; simp
        simp at hm


open L4YAML.Tests.Guards.GrammarFlowSeparationNative
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarLicensedExecution

lemma tab_floor_sep_lines {i : String} {n : Nat} {q r : SurfPos}
    (hs : q.chars<:+i.toList) (hg : n≤q.col) (hf : TabFloor i n q)
    (h : SSeparateLines n q r) : TabFloor i n r := by
  cases h with
  | inline _ h => exact tab_floor_inline hs hg hf (whites_of_separateInLine h)
  | commented _ _ h hs' =>
    exact tab_floor_line_prefix ((sslComments_suffix h).trans hs) (sslcomments_atLine h) hs'

lemma tab_floor_sep {i : String} {n : Nat} {c : YamlContext} {q r : SurfPos}
    (hs : q.chars<:+i.toList) (hg : n≤q.col) (hf : TabFloor i n q)
    (h : SSeparate n c q r) : TabFloor i n r := by
  cases c <;> first | exact tab_floor_sep_lines hs hg hf h |
    exact tab_floor_inline hs hg hf (whites_of_separateInLine h)

lemma owner_start_tab_floor {i : String} {o : Owner} {q : SurfPos}
    (h : OwnerStart o q) (hs : OwnerInput i o) :
    q.chars<:+i.toList ∧ TabFloor i o.floor q := by
  have hg := owner_start_ge h
  cases h with
  | root => exact ⟨hs,TabFloor.zero _ _⟩
  | sequence hl | explicitKey hl | explicitValue hl | emptyValue hl =>
    exact ⟨(glit_suffix hl).trans hs,tab_floor_last_nonwhite hs (GLit_last hl (by decide)) hg⟩
  | implicitValue hl _ =>
    exact ⟨(glit_suffix hl).trans hs.2,tab_floor_last_nonwhite hs.2 (GLit_last hl (by decide)) hg⟩

lemma prep_steps_tab_floor {i : String} {n : Nat} {q r : SurfPos}
    (h : GStar (PrepStep n) q r) (hs : q.chars<:+i.toList)
    (hg : n≤q.col) (hf : TabFloor i n q) :
    r.chars<:+i.toList ∧ TabFloor i n r := by
  induction h with
  | nil => exact ⟨hs,hf⟩
  | cons q m r h1 h2 ih =>
    cases h1 with
    | sep h =>
      exact ih ((sSeparate_suffix h).trans hs) (sep_ge h hg) (tab_floor_sep hs hg hf h)
    | propertiesSep hp hsep =>
      have hps := (tprops_suffix hp).trans hs
      have hpg := props_ge hg hp
      have hpf := tab_floor_last_nonwhite hs (props_last hp) hpg
      exact ih ((sSeparate_suffix hsep).trans hps) (sep_ge hsep hpg) (tab_floor_sep hps hpg hpf hsep)

lemma custody_tab_floor {i : String} {o : Owner} {q : SurfPos}
    (h : Custody o q) (hs : OwnerInput i o) : TabFloor i o.floor q := by
  obtain ⟨a,ho,hp⟩ := h
  obtain ⟨ha,hf⟩ := owner_start_tab_floor ho hs
  exact (prep_steps_tab_floor hp ha (owner_start_ge ho) hf).2

/-- Native rejection and the source owner's floor are incompatible,
except at the stream-level declared tab restriction which is handled by
the source's TopTabOk or a lexically permitted head. -/
lemma bad_tab_at_floor_false {i : String} {s : ScannerState} {q : SurfPos} {n : Nat}
    (hin : s.input=i) (hn : NativeFloor s=n)
    (hf : TabFloor i n q) (hroot : n=0 → tabNextOk q.chars=true)
    (hb : BadTab s q) : False := by
  obtain ⟨a,ha,hw,ht,hzone⟩ := hb.bad
  obtain ⟨ws,hws,hall,hcol⟩ := GStar_SSWhite_chars' hw
  have htab := hf a ws (by simpa [hin] using ha) hws hall hcol ht
  unfold NativeFloor at hn
  have hneg : s.currentIndent<0 := by
    rcases hzone with ⟨_,h⟩|h <;> omega
  have hz : n=0 := by omega
  have he := hb.stream hneg
  rw [hroot hz] at he
  cases he


/-- Exact converse of lineTabLed_split: the source span ends with the
whole physical line's white prefix, and that prefix contains a tab. -/
lemma lineTabLed_of_split {a q : SurfPos} {pre ws : List Char}
    (h : a.chars=pre++ws++q.chars) (hlen : ws.length=q.col)
    (hw : ∀ c∈ws, isWhiteSpaceBool c=true) (ht : '\t'∈ws) :
    lineTabLed a q=true := by
  have hspan : span a q=pre++ws := by
    unfold span
    rw [h,List.length_append,List.length_append,show pre.length+ws.length+q.chars.length-q.chars.length=pre.length+ws.length by omega]
    simp [←List.append_assoc]
  have hdrop : (pre++ws).drop ((pre++ws).length-q.col)=ws := by
    rw [←hlen,List.length_append,show pre.length+ws.length-ws.length=pre.length by omega]
    simp
  unfold lineTabLed
  rw [hspan,hdrop]
  simp only [List.length_append,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem]
  refine ⟨⟨by omega,?_⟩,ht⟩
  intro c hc
  simpa [isWhiteSpaceBool,isSpaceBool,isTabBool] using hw c hc

/-- A bad native tab at a landing whose original separator includes its
whole physical line prefix necessarily triggers the actual grammar's
TopTabOk condition. No successful preprocessing hypothesis is used. -/
lemma bad_tab_triggers_top {i : String} {s : ScannerState} {start mid q : SurfPos}
    (hin : s.input=i) (hs : start.chars<:+i.toList)
    (hmid : mid.chars<:+start.chars) (hz : mid.col=0)
    (hw : GStar SSWhite mid q) (hb : BadTab s q) :
    lineTabLed start q=true := by
  obtain ⟨ws,hws,hall,hcol⟩ := GStar_SSWhite_chars' hw
  obtain ⟨a,ha,hbad,htab,_⟩ := hb.bad
  obtain ⟨bad,hbadchars,hbadwhite,hbadcol⟩ := GStar_SSWhite_chars' hbad
  have ha' : a.chars<:+i.toList := by simpa [hin] using ha
  have hble : a.chars.length≤mid.chars.length := by
    rw [hbadchars,hws,List.length_append,List.length_append]; omega
  obtain ⟨front,hfront⟩ := List.suffix_of_suffix_length_le ha' (hmid.trans hs) hble
  have he : ws=front++bad := List.append_cancel_right (by rw [←hws, hfront.symm, hbadchars, List.append_assoc])
  have ht : '\t'∈bad := by
    cases bad with
    | nil =>
      simp at hbadchars
      exact ((L4YAML.Tests.Guards.GrammarFlowSeparationNative.stop_ws hb.stop).2 (hbadchars ▸ htab)).elim
    | cons d tl => rw [hbadchars] at htab; simp at htab; subst d; simp
  obtain ⟨pre,hpre⟩ := hmid
  exact lineTabLed_of_split (by rw [hws] at hpre; simpa [List.append_assoc] using hpre.symm)
    (by omega) hall (by rw [he]; simp [ht])


lemma flow_prefix_whites {n : Nat} {a q : SurfPos} (h : SFlowLinePrefix n a q) :
    GStar SSWhite a q := by
  cases h with
  | mk _ _ hi ho =>
    exact GStar_trans (SIndent_gives_GStar_SSWhite hi) (L4YAML.Proofs.Acceptance.GOpt_sepInLine_to_gstar ho)

/-- The stream-level grammar guard excludes a native bad tab on every
comment-delimited separation, and on inline separation that begins at
column zero. Only inline gaps already following real content remain for
the actual scanner's needIndentCheck phase proof. -/
lemma bad_tab_top_inline_frontier {i : String} {s : ScannerState} {start gap q : SurfPos}
    (hin : s.input=i) (hs : start.chars<:+i.toList)
    (hgap : gap.chars<:+start.chars) (htop : TopTabOk 0 start q)
    (hsep : SSeparateLines 0 gap q) (hn : s.currentIndent<0)
    (hb : BadTab s q) : 0<gap.col ∧ SSeparateInLine gap q := by
  have hbad := hb.stream hn
  cases hsep with
  | inline _ h =>
    refine ⟨?_,h⟩
    by_cases hz : gap.col=0
    · have hled := bad_tab_triggers_top hin hs hgap hz (whites_of_separateInLine h) hb
      rw [htop rfl hled] at hbad
      cases hbad
    · omega
  | commented _ _ hc hp =>
    rename_i mid
    have hline := sslcomments_atLine hc
    have hz : mid.col=0 := by
      rcases hline with he|he
      · exact he
      · have hsub := (GStar_SSWhite_suffix (flow_prefix_whites hp)).length_le
        rw [he] at hsub
        have hzero : q.chars.length=0 := by simpa using hsub
        exact (hb.headNonempty (List.eq_nil_of_length_eq_zero hzero)).elim
    have hled := bad_tab_triggers_top hin hs ((sslComments_suffix hc).trans hgap) hz
      (flow_prefix_whites hp) hb
    rw [htop rfl hled] at hbad
    cases hbad

end L4YAML.Tests.Guards.GrammarSourceTabFloor
