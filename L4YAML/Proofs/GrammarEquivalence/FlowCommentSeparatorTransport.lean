module
public import L4YAML.Proofs.Production.Acceptance.Quoted
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow

@[expose] public section

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.SurfaceSpan

namespace L4YAML.Tests.Guards.FlowCommentSeparatorTransport

/-- Original flow grammar's terminal punctuation, plus the first comment
character. Colon has the original delimiter follower, not a plain colon. -/
inductive Boundary : SurfPos → Prop where
  | comment (r : List Char) (col : Nat) : Boundary ⟨'#'::r,col⟩
  | comma (r : List Char) (col : Nat) : Boundary ⟨','::r,col⟩
  | seqEnd (r : List Char) (col : Nat) : Boundary ⟨']'::r,col⟩
  | mapEnd (r : List Char) (col : Nat) : Boundary ⟨'}'::r,col⟩
  | colon (r : List Char) (col : Nat) (h : ColonFollow r) : Boundary ⟨':'::r,col⟩

/-- The lexical prefix of a source separator up to its first boundary.
Unlike scalar continuation lines, these trivia lines do not carry the
enclosing collection's indentation constraint. -/
inductive Trivia : SurfPos → Prop where
  | boundary {q r : SurfPos} : GStar SSWhite q r → Boundary r → Trivia q
  | blank {q r t : SurfPos} : GStar SSWhite q r → SBBreakOk r t → Trivia t → Trivia q

lemma boundary_of_litStop {p : SurfPos} (h : LitStop p) : Boundary p := by
  obtain ⟨cs,col⟩ := p
  cases cs with
  | nil => simp [LitStop] at h
  | cons c r =>
    simp only [LitStop] at h
    rcases h with rfl | rfl | rfl | ⟨rfl,hc⟩
    · exact .comma r col
    · exact .seqEnd r col
    · exact .mapEnd r col
    · exact .colon r col hc

/-- The native probe stops before a comment; it does not inspect its text. -/
lemma Trivia.nonempty {q : SurfPos} (h : Trivia q) : q.chars ≠ [] := by
  intro he
  cases h with
  | boundary hw hb =>
    have hlen := GStar_SSWhite_length hw
    cases hb <;> simp_all
  | blank hw hb _ =>
    have hlen := GStar_SSWhite_length hw
    have hlt := SBBreakOk.length_lt hb
    simp [he] at hlen
    simp [hlen] at hlt

lemma trivia_after_lf {rest : List Char} (h : Trivia ⟨'\n'::rest,0⟩) : Trivia ⟨rest,0⟩ := by
  cases h with
  | boundary hw hb =>
    cases hw with
    | nil => cases hb
    | cons _ _ _ h _ => cases h
  | blank hw hb ht =>
    cases hw with
    | nil => cases hb; exact ht
    | cons _ _ _ h _ => cases h

/-- A source CR followed by a source LF is one native CRLF break. This
normalization consumes exactly the redundant empty source line. -/
lemma Trivia.prepend_break {s q r : SurfPos} (hw : GStar SSWhite s q)
    (hb : SBBreak q r) (h : Trivia r) : Trivia s := by
  cases hb with
  | lf rest col => exact .blank hw (.lf _ _) h
  | crLf rest col => exact .blank hw (.crLf _ _) h
  | cr rest col =>
    cases rest with
    | nil => exact .blank hw (.cr _ _ (by simp)) h
    | cons c cs =>
      by_cases hc : c='\n'
      · subst c; exact .blank hw (.crLf _ _) (trivia_after_lf h)
      · exact .blank hw (.cr _ _ (by simp [hc])) h

lemma Trivia.prepend_comment {s a b r : SurfPos}
    (hw : GStar SSWhite s a) (hc : GOpt SCNbCommentText a b)
    (hb : SBComment b r) (h : Trivia r) : Trivia s := by
  cases hc with
  | some _ ht =>
    cases ht
    exact .boundary hw (.comment _ _)
  | none =>
    cases hb with
    | «break» => exact Trivia.prepend_break hw (by assumption) h
    | eof => exact False.elim (h.nonempty rfl)

lemma Trivia.prepend_lines {s r : SurfPos} (h : GStar SLComment s r)
    (ht : Trivia r) : Trivia s := by
  induction h with
  | nil => exact ht
  | cons _ _ _ hl _ ih =>
    cases hl with
    | mk _ _ _ hsep hcomment hbreak =>
      exact Trivia.prepend_comment (whites_of_separateInLine hsep) hcomment hbreak (ih ht)

lemma Trivia.prepend_comments {s r : SurfPos} (h : SSLComments s r)
    (ht : Trivia r) : Trivia s := by
  cases h with
  | startOfLine _ _ hl => exact Trivia.prepend_lines hl ht
  | withComment _ _ _ hb hl =>
    have hr := Trivia.prepend_lines hl ht
    cases hb with
    | noSep _ hbreak =>
      exact Trivia.prepend_comment (.nil _) (.none _) hbreak hr
    | withSep _ _ _ hsep hc hbreak =>
      exact Trivia.prepend_comment (whites_of_separateInLine hsep) hc hbreak hr

/-- The original FStop production gives an actual probe certificate.
A comment-only or whitespace-only line carries no continuation-floor premise;
the original terminal punctuation retains its real separation witness. -/
lemma trivia_of_flow_stop {n : Nat} {q : SurfPos} (h : FStop n .flowIn q) : Trivia q := by
  obtain ⟨r,hsep,hl⟩ := h
  cases hsep with
  | none => exact .boundary (.nil _) (boundary_of_litStop hl)
  | some _ hs =>
    change SSeparateLines n q r at hs
    cases hs with
    | inline _ hi =>
      exact .boundary (whites_of_separateInLine hi) (boundary_of_litStop hl)
    | commented _ _ hcom hp =>
      exact Trivia.prepend_comments hcom (.boundary (flowLinePrefix_toGStar hp) (boundary_of_litStop hl))

lemma white_peel {q p r : SurfPos} (h : GStar SSWhite q p) (hfull : GStar SSWhite q r)
    (hsp : r.chars.head? ≠ some ' ') (htab : r.chars.head? ≠ some '\t') : GStar SSWhite p r := by
  induction h with
  | nil => exact hfull
  | cons a b m hch hrest ih =>
    cases hfull with
    | nil =>
      cases hch with
      | space => exact False.elim (hsp rfl)
      | tab => exact False.elim (htab rfl)
    | cons a' b' r hch' hrest' =>
      have he : b=b' := by cases hch <;> cases hch' <;> rfl
      subst b'
      exact ih hrest'

lemma Trivia.peel {q p : SurfPos} (h : Trivia q) (hborrow : GStar SSWhite q p) : Trivia p := by
  cases h with
  | boundary hw hb =>
    cases hb <;> exact .boundary (white_peel hborrow hw (by simp) (by simp)) (by constructor <;> assumption)
  | blank hw hb ht =>
    obtain ⟨c,rest,he,hlb⟩ := SBBreakOk.head hb
    have hsp : _ := lineBreak_ne_space hlb
    have htab : _ := lineBreak_ne_tab hlb
    refine .blank (white_peel hborrow hw ?_ ?_) hb ht
    · rw [he]; simp [hsp]
    · rw [he]; simp [htab]

lemma break_det {p r t : SurfPos} (h : SBBreakOk p r) (h' : SBBreakOk p t) : r=t := by
  cases h <;> cases h' <;> simp_all

lemma Trivia.after_break {p r : SurfPos} (h : Trivia p) (hb : SBBreakOk p r) : Trivia r := by
  cases h with
  | boundary hw hbd =>
    cases hw with
    | nil => cases hbd <;> cases hb
    | cons _ _ _ hc _ => cases hc <;> cases hb
  | blank hw hbreak hrest =>
    cases hw with
    | nil => exact break_det hbreak hb ▸ hrest
    | cons _ _ _ hc _ => cases hc <;> cases hb

/-- A real separator-line certificate is sufficient for the native, ungated
probe; no guessed scanner success and no indentation oracle. -/
lemma probe_accepts {q : SurfPos} (h : Trivia q) :
    ∀ (s : ScannerState) (fuel : Nat), ScannerSurfCorr s q →
      q.chars.length < fuel → flowPlainSeparatorAhead s fuel = true := by
  induction h with
  | boundary hw hb =>
    intro sc fuel hc hf
    cases fuel with
    | zero => omega
    | succ f =>
      cases hb with
      | comment r col =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        simp [flowPlainSeparatorAhead,(peek_of_corr hc').1,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]
      | comma r col =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        simp [flowPlainSeparatorAhead,(peek_of_corr hc').1,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]
      | seqEnd r col =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        simp [flowPlainSeparatorAhead,(peek_of_corr hc').1,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]
      | mapEnd r col =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        simp [flowPlainSeparatorAhead,(peek_of_corr hc').1,isLineBreakBool,isLineFeedBool,isCarriageReturnBool]
      | colon r col hfol =>
        have hc' := (skipWhitespace_accepts sc hw hc (by simp) (by simp)).1
        have hp := (peek_of_corr hc').1
        have hnext : (skipWhitespace sc).peekAt? 1 = r.head? := by rw [peekAt_of_corr hc' 1]; cases r <;> rfl
        simp [flowPlainSeparatorAhead,hp,isLineBreakBool,isLineFeedBool,isCarriageReturnBool,collectPlainScalar_terminates?,hnext]
        cases r with
        | nil => rfl
        | cons c cs =>
          simp only [ColonFollow] at hfol
          rcases hfol with rfl | rfl | rfl | rfl | hfi
          · rfl
          · rfl
          · rfl
          · rfl
          · simp [(isFlowIndicator_iff _).mpr hfi]
  | @blank q r t hw hb _ ih =>
    intro sc fuel hc hf
    obtain ⟨c,rest,he,hlb⟩ := SBBreakOk.head hb
    have hnsp : r.chars.head? ≠ some ' ' := by
      rw [he]; simp [lineBreak_ne_space hlb]
    have hnt : r.chars.head? ≠ some '\t' := by
      rw [he]; simp [lineBreak_ne_tab hlb]
    obtain ⟨hc₁,_⟩ := skipWhitespace_accepts sc hw hc hnsp hnt
    have hp := (peek_eq_head_of_corr hc₁).trans (show r.chars.head? = some c by rw [he]; rfl)
    obtain ⟨hc₂,_⟩ := consumeNewline_accepts (skipWhitespace sc) hb hc₁
    have hlen := GStar_SSWhite_length hw
    have hlt := SBBreakOk.length_lt hb
    cases fuel with
    | zero => omega
    | succ f =>
      simp [flowPlainSeparatorAhead,hp,hlb,ih _ f hc₂ (by omega)]

/-- The repaired loop really stops at the pre-fold cursor on the whole
certified separator family, even if the old speculative scalar fold refuses.
Actual separator validation remains with the next scanner preprocessing. -/
lemma failed_fold_rewinds {q r : SurfPos} {s : ScannerState} {c : Char}
    {content spaces : String} {fuel ci : Nat} {e : ScanError}
    (hc : ScannerSurfCorr s q) (hb : SBBreakOk q r) (ht : Trivia r)
    (hp : s.peek?=some c) (hterm : collectPlainScalar_terminates? c s content spaces true=none)
    (hfold : foldQuotedNewlines s=.error e) :
    collectPlainScalarLoop s content spaces (fuel+1) true ci s.inputEnd =
      .ok {content,spaces,state:=s,terminated:=true} := by
  obtain ⟨d,ds,he,hlb⟩ := SBBreakOk.head hb
  have hdk : s.peek?=some d := (peek_eq_head_of_corr hc).trans (by rw [he]; rfl)
  have heq := Option.some.inj (hp.symm.trans hdk)
  subst d
  have hc' := (consumeNewline_accepts s hb hc).1
  have hlen := fuel_of_corr hc
  have hlt := SBBreakOk.length_lt hb
  have hprobe := probe_accepts ht (consumeNewline s) (s.inputEnd-s.offset+1) hc' (by omega)
  simp [collectPlainScalarLoop,hp,hterm,hlb,hfold,hprobe]

/-- The original flow-node stop production, not a new kind of evidence,
discharges the speculative-fold refusal. The actual physical scanner may
have borrowed white from that production before reaching the break. -/
lemma failed_fold_rewinds_of_flow_stop {n : Nat} {q p r : SurfPos}
    {s : ScannerState} {c : Char} {content spaces : String} {fuel ci : Nat} {e : ScanError}
    (hstop : FStop n .flowIn q) (hborrow : GStar SSWhite q p)
    (hc : ScannerSurfCorr s p) (hb : SBBreakOk p r)
    (hp : s.peek?=some c) (hterm : collectPlainScalar_terminates? c s content spaces true=none)
    (hfold : foldQuotedNewlines s=.error e) :
    collectPlainScalarLoop s content spaces (fuel+1) true ci s.inputEnd =
      .ok {content,spaces,state:=s,terminated:=true} :=
  failed_fold_rewinds hc hb ((trivia_of_flow_stop hstop).peel hborrow |>.after_break hb)
    hp hterm hfold

end L4YAML.Tests.Guards.FlowCommentSeparatorTransport
