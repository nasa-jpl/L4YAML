module
public import L4YAML.Proofs.GrammarEquivalence.GrammarIndicatorTab
public import L4YAML.Proofs.Production.PreprocessProduction

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.PreprocessProduction L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.LandingTab
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarEntryTab L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBadTabLanding

/-- The sole preprocessing tab error has an actual terminal byte, with
a rejected tab in its contiguous source whitespace and the native floor
from the current scanner. This witness is meaningful even though preprocessing
did not produce a successful state. -/
structure BadTab (s : ScannerState) (r : SurfPos) : Prop where
  headNonempty : r.chars≠[]
  stop : SepStop r
  physical : ∃ p : ScannerState, ScannerSurfCorr p r ∧ p.input=s.input
  bad : ∃ a : SurfPos, a.chars<:+s.input.toList ∧ GStar SSWhite a r ∧
    a.chars.head?=some '\t' ∧
    ((s.inFlow=false ∧ s.currentIndent<0) ∨ (a.col:Int)≤s.currentIndent)
  stream : s.currentIndent<0 → tabNextOk r.chars=false

lemma spaces_input (s : ScannerState) : (skipSpaces s).input=s.input := by
  unfold skipSpaces
  generalize s.inputEnd-s.offset=fuel
  induction fuel generalizing s with
  | zero => simp [skipSpacesLoop]
  | succ f ih => unfold skipSpacesLoop; split <;> first | rw [ih,advance_input] | rfl

lemma bad_ws {s : ScannerState} {q : SurfPos} {e : ScanError}
    (hc : ScannerSurfCorr s q) (he : skipToContentWs s=.error e) :
    ∃ r, skipSep q=r ∧ BadTab s r := by
  unfold skipToContentWs at he
  dsimp only [] at he
  split at he
  · split at he
    · rename_i hbad
      split at he
      · rename_i htab
        split at he
        · simp at he
        · rename_i c hnotHash hpeek
          split at he
          · simp at he
          · rename_i hnobreak
            split at he
            · simp at he
            · rename_i hstream
              obtain ⟨n,a,ha,hca⟩ := skipSpaces_corr s q hc
              obtain ⟨r,hw,hcr⟩ := skipWhitespace_corr (skipSpaces s) a hca
              have htab' : a.chars.head?=some '\t' := (peek_eq_head_of_corr hca).symm.trans htab
              have hhead : r.chars.head?=some c := (peek_eq_head_of_corr hcr).symm.trans hpeek
              have hnw := skipWhitespace_peek_not_ws (skipSpaces s) c hpeek
              have hnot : ¬(c=' ' ∨ c='\t') := by
                intro h; rcases h with rfl|rfl <;> cases hnw
              have hnb : ¬(c='\n' ∨ c='\r') := by
                intro h; rcases h with rfl|rfl <;> simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hnobreak
              have hhash : c≠'#' := by intro h; subst c; exact hnotHash rfl
              have hstop : SepStop r := by
                obtain ⟨cs,col⟩ := r
                cases cs with
                | nil => simp at hhead
                | cons d tl => simp at hhead; subst d; exact ⟨hnot,hnb,hhash⟩
              have hflow : (skipSpaces s).inFlow=s.inFlow := by unfold ScannerState.inFlow; rw [skipSpaces_preserves_flowLevel]
              have hci := (keeps_skipSpacesLoop (s.inputEnd-s.offset) s).currentIndent
              change (skipSpaces s).currentIndent=s.currentIndent at hci
              have hzone : (s.inFlow=false ∧ s.currentIndent<0) ∨ (a.col:Int)≤s.currentIndent := by
                rw [hflow,hci,←hca.col_eq] at hbad
                simpa using hbad
              obtain ⟨pre,hpre,_⟩ := hca.input_prefix
              have hsub : a.chars<:+s.input.toList := ⟨pre,by rw [←spaces_input s,hpre]⟩
              refine ⟨r,(sindent_skip ha).trans ((gstar_sswhite_skip hw).trans (skipSep_stop hstop)),
                ⟨(by intro hn; simp [hn] at hhead),hstop,⟨_,hcr,(skipWhitespace_input _).trans (spaces_input s)⟩,⟨a,hsub,hw,htab',hzone⟩,?_⟩⟩
              intro hneg
              rw [hci] at hstream
              obtain ⟨cs,col⟩ := r
              cases cs with
              | nil => simp at hhead
              | cons d tl =>
                simp at hhead; subst d
                simp [tabNextOk,hhash,beq_iff_eq] at *
                simp_all
        · simp at he
      · simp at he
    · simp at he
  · simp at he


lemma bad_ws_source {s : ScannerState} {q : SurfPos} {e : ScanError}
    (hc : ScannerSurfCorr s q) (he : skipToContentWs s=.error e) :
    ∃ r, skipSep q=r ∧ BadTab s r ∧ GStar SSWhite q r ∧ s.needIndentCheck=true := by
  unfold skipToContentWs at he
  dsimp only [] at he
  split at he
  · rename_i hnic
    split at he
    · rename_i hbad
      split at he
      · rename_i htab
        split at he
        · simp at he
        · rename_i c hnotHash hpeek
          split at he
          · simp at he
          · rename_i hnobreak
            split at he
            · simp at he
            · rename_i hstream
              obtain ⟨n,a,ha,hca⟩ := skipSpaces_corr s q hc
              obtain ⟨r,hw,hcr⟩ := skipWhitespace_corr (skipSpaces s) a hca
              have htab' : a.chars.head?=some '\t' := (peek_eq_head_of_corr hca).symm.trans htab
              have hhead : r.chars.head?=some c := (peek_eq_head_of_corr hcr).symm.trans hpeek
              have hnw := skipWhitespace_peek_not_ws (skipSpaces s) c hpeek
              have hnot : ¬(c=' ' ∨ c='\t') := by
                intro h; rcases h with rfl|rfl <;> cases hnw
              have hnb : ¬(c='\n' ∨ c='\r') := by
                intro h; rcases h with rfl|rfl <;> simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hnobreak
              have hhash : c≠'#' := by intro h; subst c; exact hnotHash rfl
              have hstop : SepStop r := by
                obtain ⟨cs,col⟩ := r
                cases cs with
                | nil => simp at hhead
                | cons d tl => simp at hhead; subst d; exact ⟨hnot,hnb,hhash⟩
              have hflow : (skipSpaces s).inFlow=s.inFlow := by unfold ScannerState.inFlow; rw [skipSpaces_preserves_flowLevel]
              have hci := (keeps_skipSpacesLoop (s.inputEnd-s.offset) s).currentIndent
              change (skipSpaces s).currentIndent=s.currentIndent at hci
              have hzone : (s.inFlow=false ∧ s.currentIndent<0) ∨ (a.col:Int)≤s.currentIndent := by
                rw [hflow,hci,←hca.col_eq] at hbad
                simpa using hbad
              obtain ⟨pre,hpre,_⟩ := hca.input_prefix
              have hsub : a.chars<:+s.input.toList := ⟨pre,by rw [←spaces_input s,hpre]⟩
              refine ⟨r,(sindent_skip ha).trans ((gstar_sswhite_skip hw).trans (skipSep_stop hstop)),
                ⟨(by intro hn; simp [hn] at hhead),hstop,⟨_,hcr,(skipWhitespace_input _).trans (spaces_input s)⟩,⟨a,hsub,hw,htab',hzone⟩,?_⟩,?_,hnic⟩
              · intro hneg
                rw [hci] at hstream
                obtain ⟨cs,col⟩ := r
                cases cs with
                | nil => simp at hhead
                | cons d tl =>
                  simp at hhead; subst d
                  simp [tabNextOk,hhash,beq_iff_eq] at *
                  simp_all
              · exact GStar_trans (SIndent_gives_GStar_SSWhite ha) hw
        · simp at he
      · simp at he
    · simp at he
  · simp at he


lemma BadTab.transport {s t : ScannerState} {r : SurfPos} (h : BadTab t r)
    (hi : t.input=s.input) (hc : t.currentIndent=s.currentIndent)
    (hf : t.inFlow=s.inFlow) : BadTab s r := by
  obtain ⟨hne,hstop,⟨p,hp,hpi⟩,⟨a,ha,hw,ht,hz⟩,hs⟩ := h
  rw [hi] at ha
  rw [hc,hf] at hz
  exact ⟨hne,hstop,⟨p,hp,hpi.trans hi⟩,⟨a,ha,hw,ht,hz⟩,by rw [←hc]; exact hs⟩

lemma bad_loop {s : ScannerState} {q : SurfPos} {e : ScanError} {fuel : Nat}
    (hc : ScannerSurfCorr s q) (he : skipToContentLoop s fuel=.error e) :
    BadTab s (skipSep q) := by
  induction fuel generalizing s q with
  | zero => simp [skipToContentLoop] at he
  | succ fuel ih =>
    unfold skipToContentLoop at he
    dsimp only [] at he
    split at he
    · rename_i er hw
      obtain ⟨r,hr,hbad⟩ := bad_ws hc hw
      rwa [hr]
    · rename_i w hw
      obtain ⟨a,hwhite,hca⟩ := skipToContentWs_ok_corr s q w hc hw
      obtain ⟨b,hcomment,hcb,_⟩ := skipToContentComment_corr w a hca
      split at he
      · rename_i c hpeek
        split at he
        · rename_i hb
          obtain ⟨z,hbreak,_,hcz⟩ := consumeNewline_break_prod _ b c hcb hpeek hb
          have hskip := (gstar_sswhite_skip hwhite).trans (optText_comment_skip hcomment (.break _ _ hbreak))
          let t := consumeNewline (skipToContentComment w)
          have hin : t.input=s.input := by
            unfold t
            rw [L4YAML.Proofs.ScannerWhitespace.consumeNewline_preserves_input,
              L4YAML.Proofs.TabIndentBridge.skipToContentComment_input,skipToContentWs_input _ _ hw]
          have hind : t.indents=s.indents := by
            unfold t
            rw [consumeNewline_indents,skipToContentComment_preserves_indents,skipToContentWs_preserves_indents _ _ hw]
          have hci : t.currentIndent=s.currentIndent := by unfold ScannerState.currentIndent; rw [hind]
          have hf : t.inFlow=s.inFlow := by
            unfold t ScannerState.inFlow
            rw [consumeNewline_preserves_flowLevel,skipToContentComment_preserves_flowLevel,
              skipToContentWs_preserves_flowLevel _ _ hw]
          rw [hskip]
          split at he
          · exact (ih (corr_of_simpleKeyAllowed_update true hcz) he).transport hin hci hf
          · exact (ih hcz he).transport hin hci hf
        · simp at he
      · simp at he

lemma bad_preprocess {s : ScannerState} {q : SurfPos} {l c : Nat}
    (hc : ScannerSurfCorr s q)
    (he : scanNextToken_preprocess s=.error (.tabInIndentation l c)) :
    BadTab s (skipSep q) := by
  unfold scanNextToken_preprocess at he
  cases h : skipToContent s with
  | error e =>
    exact bad_loop hc h
  | ok w =>
    simp only [bind,Except.bind,h] at he
    repeat' split at he <;> simp_all [pure,Except.pure]


open L4YAML.Tests.Guards.GrammarFlowCommentNative (GStar_SSWhite_chars)
open L4YAML.Tests.Guards.GrammarEntryOrigin L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)

lemma white_prefix_spaces {pre : List Char}
    (hend : pre=[] ∨ ∃ c rest, pre=c::rest ∧ c≠' ' ∧ c≠'\t') :
    ∀ (n : Nat) (ws : List Char), ws <+: List.replicate n ' '++pre →
      (∀ c∈ws, c=' ' ∨ c='\t') → ∀ c∈ws, c=' ' := by
  intro n
  induction n with
  | zero =>
    intro ws h hw c hm
    simp only [List.replicate_zero,List.nil_append] at h
    rcases hend with rfl|⟨d,rest,rfl,hn1,hn2⟩
    · have := h.length_le; simp at this; simp_all
    · cases ws with
      | nil => simp at hm
      | cons a tl =>
        obtain ⟨he,_⟩ := List.cons_prefix_cons.mp h
        subst a
        exact (hw d (by simp)).elim (fun e => (hn1 e).elim) (fun e => (hn2 e).elim)
  | succ n ih =>
    intro ws h hw c hm
    cases ws with
    | nil => simp at hm
    | cons a tl =>
      simp only [List.replicate_succ,List.cons_append] at h
      obtain ⟨he,hpre⟩ := List.cons_prefix_cons.mp h
      subst a
      rcases List.mem_cons.mp hm with rfl|hm
      · rfl
      · exact ih tl hpre (fun d hd => hw d (by simp [hd])) c hm

lemma no_tab_suffix_spaces {pre ws : List Char} {n : Nat}
    (hend : EndsNonWhite pre) (h : ws <:+ pre++List.replicate n ' ')
    (hw : ∀ c∈ws, c=' ' ∨ c='\t') : '\t'∉ws := by
  have he : pre.reverse=[] ∨ ∃ c rest, pre.reverse=c::rest ∧ c≠' ' ∧ c≠'\t' := by
    rcases hend with rfl|⟨p,c,rfl,h1,h2⟩
    · exact .inl rfl
    · exact .inr ⟨c,p.reverse,by simp [List.reverse_append],h1,h2⟩
  have hr := h.reverse
  rw [List.reverse_append,List.reverse_replicate] at hr
  intro ht
  have hspace := white_prefix_spaces he n ws.reverse hr
    (fun c hm => hw c (by simpa using hm)) '\t' (by simpa using ht)
  cases hspace

lemma bad_before_spaces {s : ScannerState} {q : SurfPos} {pre : List Char} {n : Nat}
    (hb : BadTab s q) (hpre : s.input.toList=pre++List.replicate n ' '++q.chars)
    (hend : EndsNonWhite pre) : False := by
  obtain ⟨a,ha,hw,ht,_⟩ := hb.bad
  obtain ⟨ap,hap⟩ := ha
  obtain ⟨ws,hws,hall⟩ := L4YAML.Proofs.Acceptance.GStar_SSWhite_chars hw
  have hraw : ap++ws=pre++List.replicate n ' ' :=
    List.append_cancel_right (by rw [List.append_assoc,←hws,hap,hpre])
  have hsub : ws<:+pre++List.replicate n ' ' := ⟨ap,hraw⟩
  have hstop := (L4YAML.Tests.Guards.GrammarFlowSeparationNative.stop_ws hb.stop).2
  have hmem : '\t'∈ws := by
    cases ws with
    | nil => simp at hws; exact (hstop (hws ▸ ht)).elim
    | cons c tl => rw [hws] at ht; simp at ht; subst c; simp
  exact no_tab_suffix_spaces hend hsub (fun c hc => by simpa [isWhiteSpaceBool,isSpaceBool,isTabBool] using hall c hc) hmem

lemma entry_cannot_bad_tab {i : String} {s : ScannerState} {A : Warrant} {q : SurfPos}
    (hin : s.input=i) (hor : EntryOriginIn i A q) (hb : BadTab s q) : False := by
  obtain ⟨p,hcp,hpi⟩ := hb.physical
  have hip := hpi.trans hin
  obtain ⟨a,ho,ha,henv⟩ := hor
  cases ho with
  | line hline hi =>
    rename_i n
    obtain ⟨pre,hpre,hbytes,hcol⟩ := source_before hcp hip ha hi
    have hz : a.col=0 := by
      rcases hline with h|h
      · exact h
      · exact (hb.headNonempty (by have he := indent_chars hi; rw [h] at he; simp at he; exact he.2)).elim
    have hn : p.col=n := by rw [←hcp.col_eq,sindent_col hi,hz]; simp
    exact bad_before_spaces hb (by rwa [←hpi]) (line_before_spaces rfl (hn ▸ hcol))
  | compact hown hstart hcomp hi =>
    rename_i n
    obtain ⟨pre,hpre,hbytes,hcol⟩ := source_before hcp hip ha hi
    obtain ⟨before,c,hc',hn1,hn2⟩ := compact_prefix henv hown hstart hcomp
    have hs : i.toList=(pre++a.chars) := by rw [←hip,indent_chars hi]; simpa [List.append_assoc] using hpre
    have he : pre=before++[c] := List.append_cancel_right (by rw [←hs,hc',List.append_assoc]; rfl)
    exact bad_before_spaces hb (by rwa [←hpi]) (.inr ⟨before,c,he,hn1,hn2⟩)


open L4YAML.Proofs.SurfaceSpan






end L4YAML.Tests.Guards.GrammarBadTabLanding
