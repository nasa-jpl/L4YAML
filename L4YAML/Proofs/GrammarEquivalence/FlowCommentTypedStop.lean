module
public import L4YAML.Proofs.GrammarEquivalence.FlowCommentFoldLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainAcceptance

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCoupling
open L4YAML.Tests.Guards.FlowCommentSeparatorTransport
open L4YAML.Tests.Guards.FlowCommentFoldLanding
namespace L4YAML.Tests.Guards.FlowCommentTypedStop

/-- Retain precisely the consequential distinction: comment-only lines do
not carry an enclosing floor, but a real punctuation landing does. -/
def SafeBoundary (n : Nat) (a : SurfPos) : Prop :=
  Boundary a ∧ (a.chars.head? = some '#' ∨ n ≤ a.col)

/-- The source owns the exact first significant endpoint before any comment
text; the physical scanner can borrow a prefix of ordinary whitespace. -/
inductive Walk : SurfPos → SurfPos → Prop where
  | boundary {q a : SurfPos} : GStar SSWhite q a → Boundary a → Walk q a
  | blank {q r t a : SurfPos} : GStar SSWhite q r → SBBreakOk r t → Walk t a → Walk q a

lemma Walk.erase {q a : SurfPos} (h : Walk q a) : Trivia q := by
  induction h with
  | boundary hw hb => exact .boundary hw hb
  | blank hw hb _ ih => exact .blank hw hb ih

lemma Walk.peel {q p a : SurfPos} (h : Walk q a) (hw : GStar SSWhite q p) : Walk p a := by
  cases h with
  | boundary hwhite hb =>
    have hsp : a.chars.head? ≠ some ' ' := by cases hb <;> simp
    have htab : a.chars.head? ≠ some '\t' := by cases hb <;> simp
    exact .boundary (white_peel hw hwhite hsp htab) hb
  | blank hwhite hb ht =>
    rename_i r t
    obtain ⟨c,rest,he,hlb⟩ := SBBreakOk.head hb
    refine .blank (white_peel hw hwhite ?_ ?_) hb ht
    · rw [he]; simp [lineBreak_ne_space hlb]
    · rw [he]; simp [lineBreak_ne_tab hlb]

lemma Walk.after_break {p r a : SurfPos} (h : Walk p a) (hb : SBBreakOk p r) : Walk r a := by
  cases h with
  | boundary hw hbd =>
    cases hw with
    | nil => cases hbd <;> cases hb
    | cons _ _ _ hc _ => cases hc <;> cases hb
  | blank hw hbreak hrest =>
    cases hw with
    | nil => exact break_det hbreak hb ▸ hrest
    | cons _ _ _ hc _ => cases hc <;> cases hb

lemma after_lf {rest : List Char} {a : SurfPos} (h : Walk ⟨'\n'::rest,0⟩ a) : Walk ⟨rest,0⟩ a :=
  h.after_break (.lf _ _)

lemma Walk.prepend_break {s q r a : SurfPos}
    (hw : GStar SSWhite s q) (hb : SBBreak q r) (h : Walk r a) : Walk s a := by
  cases hb with
  | lf rest col => exact .blank hw (.lf _ _) h
  | crLf rest col => exact .blank hw (.crLf _ _) h
  | cr rest col =>
    cases rest with
    | nil => exact .blank hw (.cr _ _ (by simp)) h
    | cons c cs =>
      by_cases hc : c='\n'
      · subst c; exact .blank hw (.crLf _ _) (after_lf h)
      · exact .blank hw (.cr _ _ (by simp [hc])) h

lemma prepend_comment {n : Nat} {s a b r z : SurfPos}
    (hw : GStar SSWhite s a) (hc : GOpt SCNbCommentText a b)
    (hb : SBComment b r) (h : Walk r z) (hSafe : SafeBoundary n z) :
    ∃ t, Walk s t ∧ SafeBoundary n t := by
  cases hc with
  | some _ ht =>
    cases ht
    exact ⟨_,.boundary hw (.comment _ _),.comment _ _,.inl rfl⟩
  | none =>
    cases hb with
    | «break» => exact ⟨_,Walk.prepend_break hw (by assumption) h,hSafe⟩
    | eof => exact False.elim (h.erase.nonempty rfl)

lemma prepend_lines {n : Nat} {s r z : SurfPos} (h : GStar SLComment s r)
    (ht : Walk r z) (hs : SafeBoundary n z) :
    ∃ t, Walk s t ∧ SafeBoundary n t := by
  induction h with
  | nil => exact ⟨_,ht,hs⟩
  | cons _ _ _ hl _ ih =>
    obtain ⟨t,ht',hs'⟩ := ih ht
    cases hl with
    | mk _ _ _ hsep hcomment hbreak =>
      exact prepend_comment (whites_of_separateInLine hsep) hcomment hbreak ht' hs'

lemma prepend_comments {n : Nat} {s r z : SurfPos} (h : SSLComments s r)
    (ht : Walk r z) (hs : SafeBoundary n z) :
    ∃ t, Walk s t ∧ SafeBoundary n t := by
  cases h with
  | startOfLine _ _ hl => exact prepend_lines hl ht hs
  | withComment _ _ _ hb hl =>
    obtain ⟨t,hr,hs'⟩ := prepend_lines hl ht hs
    cases hb with
    | noSep _ hbreak => exact prepend_comment (.nil _) (.none _) hbreak hr hs'
    | withSep _ _ _ hsep hc hbreak => exact prepend_comment (whites_of_separateInLine hsep) hc hbreak hr hs'

lemma stop_walk {n : Nat} {q : SurfPos} (h : FStop n .flowIn q) (hq : n ≤ q.col) :
    ∃ a, Walk q a ∧ SafeBoundary n a := by
  obtain ⟨r,hsep,hl⟩ := h
  have hbd := boundary_of_litStop hl
  cases hsep with
  | none => exact ⟨_,.boundary (.nil _) hbd,hbd,.inr hq⟩
  | some _ hs =>
    change SSeparateLines n q r at hs
    cases hs with
    | inline _ hi =>
      have hw := whites_of_separateInLine hi
      exact ⟨_,.boundary hw hbd,hbd,.inr (Nat.le_trans hq (whites_col hw))⟩
    | commented _ _ hcom hp =>
      exact prepend_comments hcom (.boundary (flowLinePrefix_toGStar hp) hbd) ⟨hbd,.inr (L4YAML.Proofs.Serialization.TraceOf.flowLinePrefix_col hp)⟩

/-- The fold-loop certificate preserves the original endpoint exactly, not
just the fact that some boundary exists. -/
lemma fold_loop_target {q a : SurfPos} (ht : Walk q a) :
    ∀ (s : ScannerState) (fuel count : Nat), ScannerSurfCorr s q →
      q.chars.length < fuel →
      blankLineTabUnderFloor (foldQuotedNewlinesLoop s count fuel).1 = true ∨
      ScannerSurfCorr (skipWhitespace (foldQuotedNewlinesLoop s count fuel).1) a := by
  induction ht with
  | @boundary q a hw hb =>
    intro s fuel count hc hf
    cases fuel with
    | zero => omega
    | succ f =>
      have hsp : a.chars.head? ≠ some ' ' := by cases hb <;> simp
      have htab : a.chars.head? ≠ some '\t' := by cases hb <;> simp
      obtain ⟨hcr,_⟩ := skipWhitespace_accepts s hw hc hsp htab
      right
      cases hb <;> simp [foldQuotedNewlinesLoop,(peek_of_corr hcr).1,isLineBreakBool,
        isLineFeedBool,isCarriageReturnBool,hcr]
  | @blank q r t a hw hb _ ih =>
    intro s fuel count hc hf
    obtain ⟨c,rest,he,hlb⟩ := SBBreakOk.head hb
    have hnsp : r.chars.head? ≠ some ' ' := by
      rw [he]; simp [lineBreak_ne_space hlb]
    have hnt : r.chars.head? ≠ some '\t' := by
      rw [he]; simp [lineBreak_ne_tab hlb]
    obtain ⟨hc₁,_⟩ := skipWhitespace_accepts s hw hc hnsp hnt
    have hp := (peek_eq_head_of_corr hc₁).trans (show r.chars.head? = some c by rw [he]; rfl)
    obtain ⟨hc₂,_⟩ := consumeNewline_accepts (skipWhitespace s) hb hc₁
    have hlen := GStar_SSWhite_length hw
    have hlt := SBBreakOk.length_lt hb
    cases fuel with
    | zero => omega
    | succ f =>
      cases htab : blankLineTabUnderFloor s
      · simpa [foldQuotedNewlinesLoop,hp,hlb,htab] using ih _ f (count+1) hc₂ (by omega)
      · exact .inl (by simp [foldQuotedNewlinesLoop,hp,hlb,htab])

lemma successful_fold_safe {n : Nat} {q p r : SurfPos} {s t : ScannerState} {folded : String}
    (hstop : FStop n .flowIn q) (hq : n≤q.col) (hborrow : GStar SSWhite q p)
    (hc : ScannerSurfCorr s p) (hb : SBBreakOk p r)
    (hfold : foldQuotedNewlines s = .ok (folded,t)) :
    ∃ a, SafeBoundary n a ∧ ScannerSurfCorr t a := by
  obtain ⟨a,ht,hs⟩ := stop_walk hstop hq
  have ht' := (ht.peel hborrow).after_break hb
  obtain ⟨hc',_⟩ := consumeNewline_accepts s hb hc
  have hlen := fuel_of_corr hc'
  have hie : (consumeNewline s).inputEnd = s.inputEnd := consumeNewline_inputEnd _
  have hland := fold_success_landing hfold
  rcases fold_loop_target ht' (consumeNewline s) (s.inputEnd-(consumeNewline s).offset+1) 0 hc' (by omega) with htab | hct
  · rw [hland.1] at htab; cases htab
  · exact ⟨a,hs,hland.2.symm ▸ hct⟩

/-- An original flow stop preceded by a real line break is never a scalar
continuation. Both native fold outcomes rewind to the identical cursor,
with no assumed native success or refusal. -/
lemma flow_stop_rewinds {n : Nat} {q p r : SurfPos} {s : ScannerState}
    (hstop : FStop n .flowIn q) (hq : n≤q.col) (hborrow : GStar SSWhite q p)
    (hc : ScannerSurfCorr s p) (hb : SBBreakOk p r)
    (hfloor : s.currentIndent < (n : Int)) :
    ∀ (fuel ci : Nat) (content spaces : String),
      collectPlainScalarLoop s content spaces (fuel+1) true ci s.inputEnd =
        .ok {content,spaces,state:=s,terminated:=true} := by
  intro fuel ci content spaces
  obtain ⟨c,hpeek,hlb,hterm⟩ := break_peek_term hb hc true
  cases hf : foldQuotedNewlines s with
  | error e =>
    exact failed_fold_rewinds_of_flow_stop hstop hborrow hc hb hpeek (hterm content spaces) hf
  | ok pair =>
    obtain ⟨folded,t⟩ := pair
    obtain ⟨a,hs,hct⟩ := successful_fold_safe hstop hq hborrow hc hb hf
    have hci : t.currentIndent = s.currentIndent := by
      unfold ScannerState.currentIndent
      have he := L4YAML.Proofs.EmitterScannability.foldQuotedNewlines_preserves_indents s (folded,t) hf
      rw [he]
    simp only [collectPlainScalarLoop,hpeek,hterm content spaces,hlb,ite_true,hf]
    by_cases hcomment : a.chars.head? = some '#'
    · have hp := (peek_eq_head_of_corr hct).trans hcomment
      simp [hp]
    · have hge := hs.2.resolve_left hcomment
      have hcol := hct.col_eq
      have hgate : (decide (t.currentIndent ≥ 0) && decide ((t.col : Int) ≤ t.currentIndent)) = false := by
        refine Bool.and_eq_false_iff.mpr (Or.inr ?_)
        rw [decide_eq_false_iff_not]; omega
      have hLit : LitStop a := by
        rcases hs with ⟨hbd,_⟩
        cases hbd <;> simp_all [LitStop]
      have hpk : t.peek? ≠ some '#' := by rw [peek_eq_head_of_corr hct]; exact hcomment
      split
      · contradiction
      · simp only [hgate,Bool.false_eq_true,ite_false,bind,Except.bind]
        cases fuel with
        | zero => simp [collectPlainScalarLoop]
        | succ f =>
          rw [collectPlainScalarLoop_stops t _ "" f true ci s.inputEnd hct
            (L4YAML.Tests.Guards.GrammarPlainAcceptance.lit_stop_ok hLit) (fun h => Bool.noConfusion h)]
          simp

lemma lit_not_hash {q : SurfPos} (h : LitStop q) : q.chars.head? ≠ some '#' := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => simp
  | cons c r =>
    simp only [LitStop] at h
    rcases h with rfl|rfl|rfl|⟨rfl,_⟩ <;> simp

lemma separate_inline_not_hash {q r : SurfPos} (h : SSeparateInLine q r)
    (hcol : q.col > 0) : q.chars.head? ≠ some '#' := by
  cases h with
  | startOfLine => simp at hcol
  | whites _ _ hp => cases hp; cases ‹SSWhite _ _› <;> simp

lemma bcomment_not_hash {q r : SurfPos} (h : SBComment q r) : q.chars.head? ≠ some '#' := by
  cases h
  · cases ‹SBBreak _ _› <;> simp
  · simp

lemma stop_not_hash {n : Nat} {q : SurfPos} (h : FStop n .flowIn q)
    (hcol : q.col > 0) : q.chars.head? ≠ some '#' := by
  obtain ⟨r,hsep,hl⟩ := h
  cases hsep with
  | none => exact lit_not_hash hl
  | some _ h =>
    change SSeparateLines n q r at h
    cases h with
    | inline _ hi => exact separate_inline_not_hash hi hcol
    | commented _ _ hcom _ =>
      cases hcom with
      | startOfLine => simp at hcol
      | withComment _ _ _ hbc _ =>
        cases hbc with
        | noSep _ hb => exact bcomment_not_hash hb
        | withSep _ _ _ hsep _ _ => exact separate_inline_not_hash hsep hcol

/-- Every source flow stop at the end of real plain content is an actual
native terminal, including arbitrary comment and blank lines. It returns
the exact lexical content, preserves the scanner state bookkeeping, and
records the only bytes the lexer may borrow from the separator. -/
lemma source_terminal {n : Nat} {q : SurfPos} (hstop : FStop n .flowIn q)
    (hq : n≤q.col) (hcol : q.col>0) (s : ScannerState) (hc : ScannerSurfCorr s q)
    (hfloor : s.currentIndent < (n : Int)) (fuel ci : Nat) (content : String)
    (hfuel : q.chars.length < fuel) :
    ∃ res p, collectPlainScalarLoop s content "" fuel true ci s.inputEnd=.ok res ∧
      ScannerSurfCorr res.state p ∧ GStar SSWhite q p ∧ Keeps s res.state ∧ res.content=content := by
  obtain ⟨a,ht,hs⟩ := stop_walk hstop hq
  cases ht with
  | @boundary q a hw hb =>
    obtain ⟨w,spaces,k,heq,hcw,hkw,hk,hsp⟩ :=
      collectPlainScalarLoop_whites hw s content "" true ci s.inputEnd hc hcol
    obtain ⟨f,hf⟩ : ∃ f, fuel=(f+1)+k := ⟨fuel-k-1,by omega⟩
    refine ⟨{content,spaces,state:=w,terminated:=true},a,?_,hcw,hw,hkw,rfl⟩
    rw [hf,heq]
    by_cases hh : a.chars.head?=some '#'
    · have hlen : spaces.length>0 := by
        have hn : q≠a := by intro he; subst a; exact stop_not_hash hstop hcol hh
        have hstrict : a.chars.length < q.chars.length := by
          cases hw with
          | nil => exact (hn rfl).elim
          | cons _ _ _ h rest =>
            have hlen := GStar_SSWhite_length rest
            cases h <;> simp_all <;> omega
        simp at hsp
        omega
      exact collectPlainScalarLoop_stops w content spaces f true ci s.inputEnd hcw
        (hadWhite:=true) (by cases hb <;> simp_all [PlainStopOk]) (fun _ => hlen)
    · have hl : LitStop a := by cases hb <;> simp_all [LitStop]
      exact collectPlainScalarLoop_stops w content spaces f true ci s.inputEnd hcw
        (L4YAML.Tests.Guards.GrammarPlainAcceptance.lit_stop_ok hl) (fun h => Bool.noConfusion h)
  | @blank q p r a hw hb _ =>
    obtain ⟨w,spaces,k,heq,hcw,hkw,hk,_⟩ :=
      collectPlainScalarLoop_whites hw s content "" true ci s.inputEnd hc hcol
    obtain ⟨f,hf⟩ : ∃ f, fuel=(f+1)+k := ⟨fuel-k-1,by omega⟩
    refine ⟨{content,spaces,state:=w,terminated:=true},p,?_,hcw,hw,hkw,rfl⟩
    rw [hf,heq,← hkw.2.1]
    exact flow_stop_rewinds hstop hq hw hcw hb (by rw [hkw.currentIndent]; exact hfloor) f ci content spaces

end L4YAML.Tests.Guards.FlowCommentTypedStop
