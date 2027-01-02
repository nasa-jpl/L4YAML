module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowCommentNative

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarFlowCommentNative
open L4YAML.Tests.Guards.GrammarFlowSeparationNative
namespace L4YAML.Tests.Guards.GrammarBorrowedWhite

/-- Two walks of ordinary whitespace from one source point: the shorter
native-borrowed prefix can be peeled from the grammar's maximal run.
A physical scanner cursor cannot have crossed a nonwhite character. -/
lemma white_peel {a m r : SurfPos} (h : GStar SSWhite a m) (hr : GStar SSWhite a r)
    (hsp : r.chars.head? ≠ some ' ') (htab : r.chars.head? ≠ some '\t') : GStar SSWhite m r := by
  induction h with
  | nil => exact hr
  | cons a b m hch hrest ih =>
    cases hr with
    | nil =>
      cases hch with
      | space => exact False.elim (hsp rfl)
      | tab => exact False.elim (htab rfl)
    | cons a' b' r hch' hrest' =>
      have he : b=b' := by cases hch <;> cases hch' <;> rfl
      subst b'
      exact ih hrest'

lemma white_peel_stop {a m r : SurfPos} (h : GStar SSWhite a m) (hr : GStar SSWhite a r)
    (hs : SepStop r) : GStar SSWhite m r := by
  obtain ⟨hsp,htab⟩ := stop_ws hs
  exact white_peel h hr hsp htab

lemma comment_from_borrowed {s : ScannerState} {q a m : SurfPos}
    (hc : ScannerSurfCorr s q) (hwhite : GStar SSWhite q a) (hborrow : q=a → CommentOk s)
    (hcomment : SCNbCommentText a m) (hstop : ∀ c, m.chars.head?=some c → isLineBreakBool c=true)
    (hf : s.inFlow=true) :
    ∃ w, skipToContentWs s=.ok w ∧
      ScannerSurfCorr (skipToContentComment w) m ∧ Keeps s (skipToContentComment w) := by
  obtain ⟨rest,col,ha⟩ := anchor_hash hcomment
  subst a
  obtain ⟨w,hw,hcw,hkeep⟩ := ws_before_comment_or_break hc hwhite rfl (.inl rfl) hf
  have hp := (peek_of_corr hcw).1
  have hok : CommentOk w := by
    cases hwhite with
    | nil =>
      have hs := (peek_of_corr hc).1
      have hss : skipSpaces s=s := by unfold skipSpaces; cases s.inputEnd-s.offset <;> simp [skipSpacesLoop,hs]
      have hww : skipWhitespace s=s := by unfold skipWhitespace; cases s.inputEnd-s.offset <;> simp [skipWhitespaceLoop,hs,isWhiteSpaceBool,isSpaceBool,isTabBool]
      have he : w=s := by
        unfold skipToContentWs at hw
        rw [hss,hww] at hw
        split at hw
        · simp [hf,hs,hww] at hw; exact hw.symm
        · simpa using hw.symm
      subst w; exact hborrow rfl
    | cons a b d hwhite hrest =>
      obtain ⟨ch,hpb,hw'⟩ := peekBack_white_of_whites hc hcw (skipToContentWs_input _ _ hw) (.mk _ _ _ hwhite hrest)
      exact .inr (.inr ⟨ch,hpb,by simp [hw']⟩)
  cases hcomment with
  | mk _ _ _ ht =>
    have hc' := advance_corr hcw (by decide) (by decide)
    obtain ⟨hfin,hk⟩ := collect_comment_source ht hstop w.advance ""
      (w.advance.inputEnd-w.advance.offset) hc' (by have := fuel_of_corr hc'; omega)
    have hb : (w.col == 0 || match w.peekBack? with | some c => isWhiteSpaceBool c || isLineBreakBool c || c == '\uFEFF' | none => true)=true := by
      rcases hok with he|he|⟨ch,he,hb⟩
      · simp [he]
      · simp [he]
      · simp [he,hb]
    generalize hcl : collectCommentTextLoop w.advance "" (w.advance.inputEnd-w.advance.offset) = pair at hfin hk
    obtain ⟨text,sc'⟩ := pair
    have hskip : skipToContentComment w = {sc' with comments := sc'.comments.push (w.currentPos,text)} := by
      unfold skipToContentComment
      simp only [hp,hcl]
      split <;> simp_all
    refine ⟨w,hw,?_,?_⟩
    · rw [hskip]; exact corr_of_comments hfin _
    · rw [hskip]; exact (hkeep.trans (keeps_advance w)).trans ⟨hk.1,hk.2.1,hk.2.2⟩


lemma native_line_step_borrowed {s : ScannerState} {q phys r : SurfPos}
    (hc : ScannerSurfCorr s phys) (hborrow : GStar SSWhite q phys) (hprev : q ≠ phys → CommentOk s) (hf : s.inFlow=true) (h : Line q r) :
    ∃ t, ScannerSurfCorr t r ∧ t.inFlow=true ∧ Keeps s t ∧
      ∀ fuel, skipToContentLoop s (fuel+1)=skipToContentLoop t fuel := by
  cases h with
  | blank hw hb =>
    rename_i a
    obtain ⟨c,rest,he,hlb⟩ := hb.head
    have hhead : a.chars.head?=some c := by rw [he]; rfl
    have hsp : a.chars.head? ≠ some ' ' := by intro hs; rw [hhead] at hs; cases hs; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hlb
    have htab : a.chars.head? ≠ some '\t' := by intro hs; rw [hhead] at hs; cases hs; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hlb
    have hw' := white_peel hborrow hw hsp htab
    obtain ⟨w,hws,hcw,hk⟩ := ws_before_comment_or_break hc hw' hhead (.inr hlb) hf
    have hp := (peek_eq_head_of_corr hcw).trans hhead
    have hh : c ≠ '#' := by intro he; subst c; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hlb
    have hid : skipToContentComment w=w := by simp [skipToContentComment,hp,hh]
    obtain ⟨hc',hk'⟩ := consumeNewline_accepts w hb hcw
    have hflow : (consumeNewline w).inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [consumeNewline_preserves_flowLevel,skipToContentWs_preserves_flowLevel _ _ hws]; exact hf
    exact ⟨_,hc',hflow,hk.trans hk',fun fuel => by simp [skipToContentLoop,hws,hid,hp,hlb,hflow]⟩
  | comment hsep hcm hb =>
    rename_i a b
    obtain ⟨c,rest,he,hlb⟩ := hb.head
    have hhead : b.chars.head?=some c := by rw [he]; rfl
    have hstop : ∀ d, b.chars.head?=some d → isLineBreakBool d=true := by
      intro d hd; rw [hhead] at hd; cases hd; exact hlb
    obtain ⟨cs,col,ha⟩ := anchor_hash hcm
    subst a
    have hw' := white_peel hborrow (whites_of_separateInLine hsep) (by simp) (by simp)
    have hprev' : phys=⟨'#'::cs,col⟩ → CommentOk s := by
      intro he
      by_cases hq : q=phys
      · subst phys; subst q
        cases hsep with
        | whites _ _ hp => cases hp; cases ‹SSWhite _ _›
        | startOfLine => exact .inl hc.col_eq.symm
      · exact hprev hq
    obtain ⟨w,hws,hcw,hk⟩ := comment_from_borrowed hc hw' hprev' hcm hstop hf
    have hp := (peek_eq_head_of_corr hcw).trans hhead
    obtain ⟨hc',hk'⟩ := consumeNewline_accepts (skipToContentComment w) hb hcw
    have hflow : (consumeNewline (skipToContentComment w)).inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [consumeNewline_preserves_flowLevel,skipToContentComment_preserves_flowLevel,skipToContentWs_preserves_flowLevel _ _ hws]; exact hf
    exact ⟨_,hc',hflow,hk.trans hk',fun fuel => by simp [skipToContentLoop,hws,hp,hlb,hflow]⟩



/-- The original source prefix, not a guessed scanner flag, explains the
character behind a physical cursor that has borrowed ordinary white. -/
lemma borrowed_comment_ok {s : ScannerState} {q phys : SurfPos}
    (hc : ScannerSurfCorr s phys) (hsrc : q.chars <:+ s.input.toList)
    (hw : GStar SSWhite q phys) (hne : q ≠ phys) : CommentOk s := by
  obtain ⟨pre,hpre⟩ := hsrc
  obtain ⟨ws,hws,hall⟩ := GStar_SSWhite_chars hw
  have hn : ws ≠ [] := by
    intro he
    subst ws
    simp at hws
    cases hw with
    | nil => exact hne rfl
    | cons a b d hch hrest =>
      have hh := (gstar_suffix (fun _ _ h => sswhite_suffix h) hrest).length_le
      have hlen := congrArg List.length hws
      cases hch <;> simp at hlen hh <;> omega
  obtain ⟨pre₁,hpre₁,hoff⟩ := hc.input_prefix
  have hsplit : pre₁=pre++ws := by
    apply List.append_cancel_right (bs := phys.chars)
    rw [←hpre₁,List.append_assoc,←hws,hpre]
  have hn₁ : pre₁ ≠ [] := by rw [hsplit]; simp [hn]
  have hlast : pre₁.getLast hn₁=ws.getLast hn := by subst pre₁; simp [List.getLast_append_of_ne_nil,hn]
  exact .inr (.inr ⟨_,peekBack_eq_last_prefix hpre₁ hoff hn₁,by rw [hlast]; simp [hall _ (List.getLast_mem hn)]⟩)

/-- Native preprocessing of a source separator when an earlier lexical
step has already consumed some of its ordinary whitespace. -/
lemma borrowed_normalized_loop {n : Nat} {q phys a r : SurfPos} {s : ScannerState} {c : Char}
    (h : GStar Line q a) (fuel : Nat)
    (hc : ScannerSurfCorr s phys) (hborrow : GStar SSWhite q phys)
    (hsrc : q.chars <:+ s.input.toList)
    (hq : n ≤ q.col) (hf : s.inFlow=true) (hi : s.currentIndent < (n : Int))
    (hwhite : FinalWhite n a r) (hstop : SepStop r) (hhead : r.chars.head?=some c)
    (hfu : fuel ≥ phys.chars.length+1) :
    ∃ w, skipToContentLoop s fuel=.ok w ∧ ScannerSurfCorr w r ∧ Keeps s w := by
  cases h with
  | nil =>
    have hwr := white_peel_stop hborrow (final_white hwhite) hstop
    have hcol : n ≤ phys.col := Nat.le_trans hq (L4YAML.Proofs.Serialization.TraceOf.whites_col hborrow)
    exact normalized_loop (.nil phys) fuel hc hf hi (.inl ⟨hcol,hwr⟩) hstop hhead hfu
  | cons q b d hl hr =>
    obtain ⟨t,hct,hft,hkt,he⟩ := native_line_step_borrowed hc hborrow (borrowed_comment_ok hc hsrc hborrow) hf hl
    have hlt : b.chars.length < phys.chars.length := by
      cases hl with
      | blank hw hb =>
        rename_i a
        obtain ⟨c,cs,he,hlb⟩ := hb.head
        have hs : a.chars.head? ≠ some ' ' := by intro hs; rw [he] at hs; simp at hs; subst c; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hlb
        have ht : a.chars.head? ≠ some '	' := by intro hs; rw [he] at hs; simp at hs; subst c; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hlb
        have hp := white_peel hborrow hw hs ht
        have hlen := (gstar_suffix (fun _ _ h => sswhite_suffix h) hp).length_le
        have hb' := hb.length_lt
        omega
      | comment hsep hcm hb =>
        obtain ⟨cs,col,he⟩ := anchor_hash hcm
        subst he
        have hp := white_peel hborrow (whites_of_separateInLine hsep) (by simp) (by simp)
        have hlen := (gstar_suffix (fun _ _ h => sswhite_suffix h) hp).length_le
        have hcm' := (scNbCommentText_suffix hcm).length_le
        have hb' := hb.length_lt
        omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨w,hw,hcw,hkw⟩ := normalized_loop hr fuel hct hft (by rw [hkt.currentIndent]; exact hi) hwhite hstop hhead (by omega)
      exact ⟨w,(he fuel).trans hw,hcw,hkt.trans hkw⟩

lemma flow_preprocess_borrowed {s : ScannerState} {q phys r : SurfPos} {n : Nat} {c : Char}
    (hc : ScannerSurfCorr s phys) (hborrow : GStar SSWhite q phys) (hsrc : q.chars <:+ s.input.toList) (hsep : GOpt (SSeparateLines n) q r)
    (hq : n≤q.col) (hf : s.inFlow=true) (hi : s.currentIndent < (n : Int))
    (hstop : SepStop r) (hhead : r.chars.head?=some c) :
    ∃ p, scanNextToken_preprocess s=.ok (some (p,c)) ∧ ScannerSurfCorr p r := by
  have hcol : n ≤ phys.col := Nat.le_trans hq (L4YAML.Proofs.Serialization.TraceOf.whites_col hborrow)
  cases hsep with
  | none => exact final_preprocess_from_source hc (.inl ⟨hcol,white_peel_stop hborrow (.nil _) hstop⟩) hf hi hstop hhead
  | some _ h =>
    cases h with
    | inline _ hsep => exact final_preprocess_from_source hc (.inl ⟨hcol,white_peel_stop hborrow (whites_of_separateInLine hsep) hstop⟩) hf hi hstop hhead
    | commented _ _ hcom hpre =>
      have hne : r.chars≠[] := by intro he; simp [he] at hhead
      obtain ⟨ha,hna⟩ := prefix_nonempty_nonlf hpre hne hstop
      have hnorm := normalize_lines (raw_comments hcom ha) hna
      obtain ⟨w,hw,hcw,hk⟩ := borrowed_normalized_loop hnorm (s.inputEnd-s.offset+1) hc hborrow hsrc hq hf hi (.inr hpre) hstop hhead
        (by have := fuel_of_corr hc; omega)
      have hsk : skipToContent s=.ok w := hw
      have hfw : w.inFlow=true := by
        unfold ScannerState.inFlow at *
        rw [skipToContent_preserves_flowLevel _ _ hsk]; exact hf
      have hpk := (peek_eq_head_of_corr hcw).trans hhead
      have hmore := peek_some_hasMore w c hpk
      have hm : w.hasMore=true := by simp [ScannerState.hasMore,hmore]
      let p := closeStaleExplicitKey (saveSimpleKey w)
      have hpeek : p.peek?=some c := by
        unfold p
        rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek]
        exact hpk
      have hcp : ScannerSurfCorr p r := L4YAML.Proofs.ScanStrictCoupling.closeStaleExplicitKey_corr _ _
        (L4YAML.Proofs.StructureCoupling.saveSimpleKey_corr _ _ hcw)
      refine ⟨p,?_,hcp⟩
      simp [scanNextToken_preprocess,bind,Except.bind,pure,Except.pure,hsk,hm,hfw,p,hpeek]



open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarFlowLayout
open L4YAML.Tests.Guards.GrammarFlowLayoutNative
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
/-- The original source cursor is retained even when the scanner borrows
white after a plain scalar. Actual input ownership supplies the comment
predecessor and exact layout without separator-erasure guesses. -/
def BorrowedLayoutCut (i : String) (s : ScannerState) : Prop :=
  ∃ (n : Nat) (q f : SurfPos), s.currentIndent < (n : Int) ∧ n≤q.col ∧
    Path n q f ∧ q.chars <:+ i.toList ∧ GStar SSWhite q (surf i s) ∧ skipSep q ≠ skipSep f

lemma BorrowedLayoutCut.erase {i : String} {s : ScannerState} (h : BorrowedLayoutCut i s) : LayoutCut i s := by
  obtain ⟨n,q,f,hi,hq,hp,_,hw,hn⟩ := h
  exact ⟨n,q,f,hi,hq,hp,gstar_sswhite_skip hw,hn⟩
lemma borrowed_layout_preprocess {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (h : BorrowedLayoutCut i s) (hf : s.inFlow=true) :
    ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧
      ScannerSurfCorr p (skipSep (surf i s)) ∧ c≠'#' := by
  obtain ⟨n,q,f,hi,hq,hPath,hsuffix,hborrow,hne⟩ := h
  obtain ⟨sp,hsp⟩ := corr_of_prefix path
  have hc : ScannerSurfCorr s (surf i s) := by rw [surf_of_corr (prefix_input path) hsp]; exact hsp
  have hs : q.chars <:+ s.input.toList := by rw [prefix_input path]; exact hsuffix
  have he : skipSep q = skipSep (surf i s) := gstar_sswhite_skip hborrow
  have hsep := flow_real_separation hPath hq hne
  have hstop : SepStop (skipSep q) := skip_normal false q.chars q.col
  have hn := next_nonempty hPath hne
  obtain ⟨c,hhead⟩ : ∃ c, (skipSep q).chars.head?=some c := by
    cases hh : (skipSep q).chars with
    | nil => exact False.elim (hn hh)
    | cons c r => exact ⟨c,rfl⟩
  obtain ⟨p,hp,hcorr⟩ := flow_preprocess_borrowed hc hborrow hs hsep hq hf hi hstop hhead
  have hh : c ≠ '#' := by
    generalize hR : skipSep q=R at hhead hstop
    obtain ⟨cs,col⟩ := R
    cases cs with
    | nil => simp at hhead
    | cons d ds => simp at hhead; subst d; exact hstop.2.2
  exact ⟨p,c,hp,he ▸ hcorr,hh⟩


open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarAcceptancePlan






end L4YAML.Tests.Guards.GrammarBorrowedWhite
