module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowSeparationNative

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarFlowSeparationNative
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarRoleNative
namespace L4YAML.Tests.Guards.GrammarFlowCommentNative

/-- A real comment or blank line pays the tab check regardless of its
indentation. This is the other branch of the shared native preprocessing
gate, not an assumed successful whitespace walk. -/
lemma ws_before_comment_or_break {s : ScannerState} {q r : SurfPos} {c : Char}
    (hc : ScannerSurfCorr s q) (hw : GStar SSWhite q r)
    (hhead : r.chars.head?=some c) (htrivia : c='#' ∨ isLineBreakBool c=true)
    (hf : s.inFlow=true) :
    ∃ t, skipToContentWs s=.ok t ∧ ScannerSurfCorr t r ∧ Keeps s t := by
  have hsp : r.chars.head? ≠ some ' ' := by
    intro he
    have hh := Option.some.inj (hhead.symm.trans he)
    subst c; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at htrivia
  have htab : r.chars.head? ≠ some '\t' := by
    intro he
    have hh := Option.some.inj (hhead.symm.trans he)
    subst c; simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at htrivia
  unfold skipToContentWs
  split
  · have hf' : (skipSpaces s).inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [skipSpaces_preserves_flowLevel]; exact hf
    have hk : Keeps s (skipSpaces s) := keeps_skipSpacesLoop _ s
    obtain ⟨z,hz,hwhite,hs, _⟩ := skipSpacesLoop_prefix_accepts 0 s q q r (s.inputEnd-s.offset)
      (.zero _) hw hc hsp (by have := fuel_of_corr hc; omega)
    obtain ⟨hfin,hkeep⟩ := skipWhitespace_accepts (skipSpaces s) hwhite hz hsp htab
    have hp := (peek_eq_head_of_corr hfin).trans hhead
    simp only [hf',Bool.not_true,Bool.false_and,Bool.false_or]
    split
    · split
      · rw [hp]
        rcases htrivia with rfl|hb
        · exact ⟨_,rfl,hfin,hk.trans hkeep⟩
        · have he : c='\n' ∨ c='\r' := by
            simpa [isLineBreakBool,isLineFeedBool,isCarriageReturnBool,Bool.or_eq_true,beq_iff_eq] using hb
          rcases he with rfl|rfl <;> exact ⟨_,rfl,hfin,hk.trans hkeep⟩
      · rename_i hntab
        have he : (skipSpaces s).peek? ≠ some '\t' := by simpa using hntab
        cases hwhite with
        | nil => exact ⟨_,rfl,hz,hk⟩
        | cons _ _ _ hch _ =>
          cases hch with
          | space rest col => simp at hs
          | tab rest col =>
            have ht := peek_eq_head_of_corr hz
            change (skipSpacesLoop s (s.inputEnd-s.offset)).peek? ≠ some '\t' at he
            exact False.elim (he (by simpa using ht))
    · exact ⟨_,rfl,hfin,hk.trans hkeep⟩
  · obtain ⟨hfin,hk⟩ := skipWhitespace_accepts s hw hc hsp htab
    exact ⟨_,rfl,hfin,hk⟩

lemma collect_comment_source {sp sp' : SurfPos} (h : GStar SCommentChar sp sp')
    (hstop : ∀ c, sp'.chars.head? = some c → isLineBreakBool c = true) :
    ∀ (sc : ScannerState) (text : String) (fuel : Nat),
      ScannerSurfCorr sc sp → sp.chars.length ≤ fuel →
      ScannerSurfCorr (collectCommentTextLoop sc text fuel).2 sp' ∧
        Keeps sc (collectCommentTextLoop sc text fuel).2 := by
  induction h with
  | nil s =>
    intro sc text fuel hcorr _
    cases fuel with
    | zero => simp only [collectCommentTextLoop]; exact ⟨hcorr, Keeps.refl sc⟩
    | succ f =>
      obtain ⟨chars, col⟩ := s
      cases chars with
      | nil => simp only [collectCommentTextLoop, peek_none_of_corr hcorr]; exact ⟨hcorr, Keeps.refl sc⟩
      | cons c tl =>
        have hpk := (peek_of_corr hcorr).1
        simp only [collectCommentTextLoop, hpk, hstop c rfl, ite_true]
        exact ⟨hcorr, Keeps.refl sc⟩
  | cons s₁ s₂ s₃ hstep _ ih =>
    intro sc text fuel hcorr hfuel
    cases hstep with
    | mk c rest col hc =>
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        have hpk := (peek_of_corr hcorr).1
        have hcc : isLineBreakBool c = false := by
          unfold isCommentTextChar at hc
          have he := isLineBreak_iff c
          cases hbb : isLineBreakBool c <;> simp_all
        have hnl : c ≠ '\n' := by intro e; subst e; exact absurd hcc (by decide)
        have hcr : c ≠ '\r' := by intro e; subst e; exact absurd hcc (by decide)
        obtain ⟨hc', hk⟩ := ih hstop sc.advance (text.push c) f (advance_corr hcorr hnl hcr)
          (by dsimp only at hfuel ⊢; simp only [List.length_cons] at hfuel; omega)
        simp only [collectCommentTextLoop, hpk, hcc, Bool.false_eq_true, ite_false]
        exact ⟨hc', (keeps_advance sc).trans hk⟩


lemma GStar_SSWhite_chars {s s' : SurfPos} (h : GStar SSWhite s s') :
    ∃ ws : List Char, s.chars = ws ++ s'.chars ∧ ∀ c ∈ ws, isWhiteSpaceBool c = true := by
  induction h with
  | nil s => exact ⟨[], rfl, by simp⟩
  | cons s₁ s₂ s₃ hstep _ ih =>
    obtain ⟨ws, hws, hall⟩ := ih
    cases hstep with
    | space rest col =>
      refine ⟨' ' :: ws, ?_, ?_⟩
      · dsimp only at hws ⊢; rw [hws]; rfl
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · decide
        · exact hall c hc
    | tab rest col =>
      refine ⟨'\t' :: ws, ?_, ?_⟩
      · dsimp only at hws ⊢; rw [hws]; rfl
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc
        · decide
        · exact hall c hc

lemma corr_of_comments {sc : ScannerState} {sp : SurfPos} (hcorr : ScannerSurfCorr sc sp)
    (cs : Array (YamlPos × String)) : ScannerSurfCorr { sc with comments := cs } sp :=
  ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix, hcorr.indent_cols_nonneg, hcorr.line_col⟩

/-- After `skipWhitespace` over a non-empty white run, the character behind the scanner is white. -/
lemma peekBack_white_of_whites {sc sc₁ : ScannerState} {s s₁ : SurfPos}
    (hcorr : ScannerSurfCorr sc s) (hc₁ : ScannerSurfCorr sc₁ s₁) (hin : sc₁.input = sc.input)
    (hw : GPlus SSWhite s s₁) :
    ∃ w, sc₁.peekBack? = some w ∧ isWhiteSpaceBool w = true := by
  obtain ⟨ws, hws, hall⟩ := GStar_SSWhite_chars (GPlus.toGStar hw)
  have hne : ws ≠ [] := by
    rintro rfl
    cases hw with
    | mk s₂ _ hstep hrest =>
      have hlen := GStar_SSWhite_length hrest
      have hlw := congrArg List.length hws
      cases hstep <;> simp at hlw hlen <;> omega
  obtain ⟨pre, hsplit, hoff⟩ := hcorr.input_prefix
  obtain ⟨pre₁, hsplit₁, hoff₁⟩ := hc₁.input_prefix
  have hpre₁ : pre₁ = pre ++ ws := by
    have h2 : sc₁.input.toList = (pre ++ ws) ++ s₁.chars := by
      rw [hin, hsplit, hws, List.append_assoc]
    exact List.append_cancel_right (hsplit₁.symm.trans h2)
  have hne₁ : pre₁ ≠ [] := by rw [hpre₁]; simp [hne]
  refine ⟨pre₁.getLast hne₁, peekBack_eq_last_prefix hsplit₁ hoff₁ hne₁, ?_⟩
  have hlast : pre₁.getLast hne₁ = ws.getLast hne := by
    subst hpre₁
    first
      | exact List.getLast_append_of_ne_nil _ hne
      | exact List.getLast_append_of_ne_nil hne
      | simp [List.getLast_append_of_ne_nil, hne]
  rw [hlast]
  exact hall _ (List.getLast_mem hne)

lemma anchor_hash {a m : SurfPos} (h : SCNbCommentText a m) : ∃ rest col, a=⟨'#'::rest,col⟩ := by cases h; exact ⟨_,_,rfl⟩

/-- Consume an actual original comment, including the exact raw-separator
gate. A positive-column hash is justified by the source-provided nonempty
white run rather than by a permissive logical skip. -/
lemma comment_from_source {s : ScannerState} {q a m : SurfPos}
    (hc : ScannerSurfCorr s q) (hsep : SSeparateInLine q a)
    (hcomment : SCNbCommentText a m) (hstop : ∀ c, m.chars.head?=some c → isLineBreakBool c=true)
    (hf : s.inFlow=true) :
    ∃ w, skipToContentWs s=.ok w ∧
      ScannerSurfCorr (skipToContentComment w) m ∧ Keeps s (skipToContentComment w) := by
  obtain ⟨rest,col,ha⟩ := anchor_hash hcomment
  subst a
  obtain ⟨w,hw,hcw,hkeep⟩ := ws_before_comment_or_break hc (whites_of_separateInLine hsep) rfl (.inl rfl) hf
  have hp := (peek_of_corr hcw).1
  have hok : CommentOk w := by
    cases hsep with
    | whites _ _ hplus =>
      obtain ⟨ch,hpb,hwhite⟩ := peekBack_white_of_whites hc hcw (skipToContentWs_input _ _ hw) hplus
      exact .inr (.inr ⟨ch,hpb,by simp [hwhite]⟩)
    | startOfLine => exact .inl hcw.col_eq.symm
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

/-- A grammar comment/blank line whose line break has been coalesced exactly
as the native scanner's CR/LF rule. -/
inductive Line : SurfPos → SurfPos → Prop where
  | blank {s a m} : GStar SSWhite s a → SBBreakOk a m → Line s m
  | comment {s a b m} : SSeparateInLine s a → SCNbCommentText a b → SBBreakOk b m → Line s m

lemma Line.length_lt {s m : SurfPos} (h : Line s m) : m.chars.length < s.chars.length := by
  cases h with
  | blank hw hb => have h1 := (gstar_suffix (fun _ _ h => sswhite_suffix h) hw).length_le; have h2 := hb.length_lt; omega
  | comment hsep hc hb =>
    have h1 := (sSeparateInLine_suffix hsep).length_le
    have h2 := (scNbCommentText_suffix hc).length_le
    have h3 := hb.length_lt
    omega

/-- A real normalized line constructs one exact native loop iteration;
success of the remaining loop is neither assumed nor inferred. -/
lemma native_line_step {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hf : s.inFlow=true) (h : Line q r) :
    ∃ t, ScannerSurfCorr t r ∧ t.inFlow=true ∧ Keeps s t ∧
      ∀ fuel, skipToContentLoop s (fuel+1)=skipToContentLoop t fuel := by
  cases h with
  | blank hw hb =>
    rename_i a
    obtain ⟨c,rest,he,hlb⟩ := hb.head
    have hhead : a.chars.head?=some c := by rw [he]; rfl
    obtain ⟨w,hws,hcw,hk⟩ := ws_before_comment_or_break hc hw hhead (.inr hlb) hf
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
    obtain ⟨w,hws,hcw,hk⟩ := comment_from_source hc hsep hcm hstop hf
    have hp := (peek_eq_head_of_corr hcw).trans hhead
    obtain ⟨hc',hk'⟩ := consumeNewline_accepts (skipToContentComment w) hb hcw
    have hflow : (consumeNewline (skipToContentComment w)).inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [consumeNewline_preserves_flowLevel,skipToContentComment_preserves_flowLevel,skipToContentWs_preserves_flowLevel _ _ hws]; exact hf
    exact ⟨_,hc',hflow,hk.trans hk',fun fuel => by simp [skipToContentLoop,hws,hp,hlb,hflow]⟩

/-- Compose all real comment/blank lines with the final source prefix.
All native loop states and fuel consumption are constructed. -/
lemma normalized_loop {n : Nat} {q a : SurfPos} (h : GStar Line q a) :
    ∀ {s : ScannerState} {r : SurfPos} {c : Char} (fuel : Nat),
      ScannerSurfCorr s q → s.inFlow=true → s.currentIndent < (n : Int) →
      FinalWhite n a r → SepStop r → r.chars.head?=some c →
      fuel ≥ q.chars.length+1 →
      ∃ w, skipToContentLoop s fuel=.ok w ∧ ScannerSurfCorr w r ∧ Keeps s w := by
  induction h with
  | nil q =>
    intro s r c fuel hc hf hi hwhite hstop hhead hfu
    obtain ⟨w,hw,hcw,hk⟩ := ws_from_source hc hwhite hf hi hstop
    have hp := (peek_eq_head_of_corr hcw).trans hhead
    have hnb : isLineBreakBool c=false := by
      obtain ⟨cs,col⟩ := r
      cases cs with
      | nil => simp at hhead
      | cons d ds => simp at hhead; subst d; simp [SepStop] at hstop
                     simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool,hstop]
    have hh : c ≠ '#' := by
      obtain ⟨cs,col⟩ := r
      cases cs with
      | nil => simp at hhead
      | cons d ds => simp at hhead; subst d; simp [SepStop] at hstop; exact hstop.2.2
    have hid : skipToContentComment w=w := by simp [skipToContentComment,hp,hh]
    cases fuel with
    | zero => omega
    | succ f => exact ⟨w,by simp [skipToContentLoop,hw,hid,hp,hnb],hcw,hk⟩
  | cons a b d hl _ ih =>
    intro s r c fuel hc hf hi hwhite hstop hhead hfu
    obtain ⟨t,hct,hft,hkt,he⟩ := native_line_step hc hf hl
    have hlt := hl.length_lt
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨w,hw,hcw,hkw⟩ := ih f hct hft (by rw [hkt.currentIndent]; exact hi) hwhite hstop hhead (by omega)
      exact ⟨w,(he f).trans hw,hcw,hkt.trans hkw⟩

/-- Source lines before native normalization. EOF is not a line here:
this separator ends at a real significant token, so no comment ended the
input. -/
inductive RawLine : SurfPos → SurfPos → Prop where
  | blank {s a m} : GStar SSWhite s a → SBBreak a m → RawLine s m
  | comment {s a b m} : SSeparateInLine s a → SCNbCommentText a b → SBBreak b m → RawLine s m

lemma raw_slComment {s m : SurfPos} (h : SLComment s m) (hne : m.chars≠[]) : RawLine s m := by
  cases h
  rename_i a b hsep hopt hend
  have hb : SBBreak b m := by cases hend with
    | eof => simp at hne
    | «break» _ _ h => exact h
  cases hopt with
  | none => exact .blank (whites_of_separateInLine hsep) hb
  | some _ hc => exact .comment hsep hc hb

lemma raw_ssbComment {s m : SurfPos} (h : SSBComment s m) (hne : m.chars≠[]) : RawLine s m := by
  cases h with
  | noSep _ hend =>
    cases hend with
    | eof => simp at hne
    | «break» _ _ h => exact .blank (.nil _) h
  | withSep _ _ _ hsep hopt hend => exact raw_slComment (.mk _ _ _ _ hsep hopt hend) hne

lemma raw_comments {s m : SurfPos} (h : SSLComments s m) (hne : m.chars≠[]) : GStar RawLine s m := by
  have all : ∀ {a b : SurfPos}, GStar SLComment a b → b.chars≠[] → GStar RawLine a b := by
    intro a b h hb
    induction h with
    | nil => exact .nil _
    | cons a b d h hr ih =>
      have hm : b.chars≠[] := by
        intro he
        have hh := (gstar_suffix (fun _ _ h => slComment_suffix h) hr).length_le
        rw [he] at hh; simp at hh; exact hb (by simpa using hh)
      exact .cons _ _ _ (raw_slComment h hm) (ih hb)
  cases h with
  | startOfLine _ _ h => exact all h hne
  | withComment _ b _ hl hr =>
    have hm : b.chars≠[] := by
      intro he
      have hh := (gstar_suffix (fun _ _ h => slComment_suffix h) hr).length_le
      rw [he] at hh; simp at hh; exact hne (by simpa using hh)
    exact .cons _ _ _ (raw_ssbComment hl hm) (all hr hne)

/-- A CR followed by LF has one native break. If the source derivation
uses the lone-CR alternative, consume its following empty LF line as part
of the same native break. -/
lemma break_normalize {s m : SurfPos} (h : SBBreak s m) :
    SBBreakOk s m ∨ ∃ tail, m=⟨'\n'::tail,0⟩ ∧ SBBreakOk s ⟨tail,0⟩ := by
  cases h with
  | lf rest col => exact .inl (.lf rest col)
  | crLf rest col => exact .inl (.crLf rest col)
  | cr rest col =>
    cases rest with
    | nil => exact .inl (.cr [] col (by simp))
    | cons c cs =>
      by_cases he : c='\n'
      · subst c; exact .inr ⟨cs,rfl,.crLf cs col⟩
      · exact .inl (.cr (c::cs) col (by simp [he]))

lemma raw_normalize {s m : SurfPos} (h : RawLine s m) :
    Line s m ∨ ∃ tail, m=⟨'\n'::tail,0⟩ ∧ Line s ⟨tail,0⟩ := by
  cases h with
  | blank hw hb =>
    rcases break_normalize hb with h|⟨t,he,h⟩
    · exact .inl (.blank hw h)
    · exact .inr ⟨t,he,.blank hw h⟩
  | comment hs hc hb =>
    rcases break_normalize hb with h|⟨t,he,h⟩
    · exact .inl (.comment hs hc h)
    · exact .inr ⟨t,he,.comment hs hc h⟩

lemma line_lf {tail : List Char} {f : SurfPos} (h : Line ⟨'\n'::tail,0⟩ f) : f=⟨tail,0⟩ := by
  cases h with
  | blank hw hb =>
    cases hw with
    | nil => cases hb; rfl
    | cons _ _ _ hc _ => cases hc
  | comment hs hc hb =>
    cases hs with
    | whites _ _ hp => cases hp; cases ‹SSWhite _ _›
    | startOfLine => cases hc

/-- Coalesce every possible original CRLF split, using actual source lines.
The significant landing ensures the final prefix cannot stop at an LF. -/
lemma normalize_lines {s f : SurfPos} (h : GStar RawLine s f) (hf : f.chars.head? ≠ some '\n') :
    GStar Line s f := by
  induction h with
  | nil => exact .nil _
  | cons a b d hl hr ih =>
    have ht := ih hf
    rcases raw_normalize hl with h | ⟨tail,he,h⟩
    · exact .cons _ _ _ h ht
    · subst b
      cases ht with
      | nil => simp at hf
      | cons _ _ _ hnext hrest =>
        have he := line_lf hnext
        subst he
        exact .cons _ _ _ h hrest

lemma prefix_nonempty_nonlf {n : Nat} {a r : SurfPos}
    (h : SFlowLinePrefix n a r) (hr : r.chars≠[]) (hs : SepStop r) :
    a.chars≠[] ∧ a.chars.head?≠some '\n' := by
  have hlf : r.chars.head? ≠ some '\n' := by
    obtain ⟨cs,col⟩ := r
    cases cs with
    | nil => simp
    | cons ch ds => simp [SepStop] at hs; exact by simp [hs]
  have hw := flowLinePrefix_toGStar h
  cases hw with
  | nil => exact ⟨hr,hlf⟩
  | cons _ _ _ hch _ => cases hch <;> simp


open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarFlowLayout
open L4YAML.Tests.Guards.GrammarFlowLayoutNative
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere



lemma skip_normal (b : Bool) (cs : List Char) (col : Nat) : SepStop (skip b cs col) := by
  induction cs generalizing b col with
  | nil => cases b <;> simp [skip,SepStop]
  | cons c cs ih =>
    cases b
    · simp only [skip]
      split
      · exact ih _ _
      · rename_i h1
        split
        · exact ih _ _
        · rename_i h2
          split
          · exact ih _ _
          · rename_i h3; exact ⟨h1,h2,h3⟩
    · simp only [skip]; split <;> exact ih _ _

/-- A nonterminal source flow span cannot be separator-only to end of input.
This proof consumes its original lexical constructors, not a lexical mirror. -/
lemma next_nonempty {n : Nat} {q f : SurfPos} (h : Path n q f) (hne : skipSep q ≠ skipSep f) :
    (skipSep q).chars ≠ [] := by
  induction h with
  | nil => exact False.elim (hne rfl)
  | cons a b d he hr ih =>
    cases he with
    | sep h =>
      have he := sep_skip h
      rw [he] at hne ⊢
      exact ih hne
    | lit h hl =>
      cases h
      rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [skipSep,skip]
    | plain h =>
      have he := contentHead_sepStop (plain_contentHead h)
      rw [skipSep_stop he]
      obtain ⟨_,hf,_⟩ := plain_steps h
      cases hf <;> simp
    | dq h =>
      rw [skipSep_stop (contentHead_sepStop (dq_contentHead h))]
      cases h; rename_i hl ht hr; cases hl; simp
    | sq h =>
      rw [skipSep_stop (contentHead_sepStop (sq_contentHead h))]
      cases h; rename_i hl ht hr; cases hl; simp
    | tag h => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip]
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip]
    | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip]



open L4YAML.Proofs.Serialization.TraceOf (TFlowSequence TFlowMapping)
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)





end L4YAML.Tests.Guards.GrammarFlowCommentNative
