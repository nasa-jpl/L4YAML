module
public import L4YAML.Proofs.GrammarEquivalence.FlowPlainSuccessfulStop
public import L4YAML.Proofs.GrammarEquivalence.FlowPlainExactMarker

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance L4YAML.Proofs.ScalarCoupling L4YAML.Proofs.ScalarProduction L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.FlowCommentSeparatorTransport
open L4YAML.Tests.Guards.FlowCommentFoldLanding
open L4YAML.Tests.Guards.FlowPlainExactMarker
namespace L4YAML.Tests.Guards.FlowPlainSuccessfulFold

/-- A source-owned whitespace/break path to a real scalar continuation.
No relation to the native currentIndent is asserted. -/
inductive LandingWalk : SurfPos → SurfPos → Prop where
  | final {q a : SurfPos} : GStar SSWhite q a → LandingWalk q a
  | blank {q r t a : SurfPos} : GStar SSWhite q r → SBBreakOk r t → LandingWalk t a → LandingWalk q a

lemma landing_walk {n : Nat} {q r a : SurfPos} (h : GStar (SLEmptyOk n) q r)
    (hp : SFlowLinePrefix n r a) : LandingWalk q a := by
  induction h with
  | nil => exact .final (flowLinePrefix_toGStar hp)
  | cons _ _ _ h _ ih =>
    cases h with
    | flow _ _ hw hb =>
      cases hw with
      | none => exact .blank (.nil _) hb (ih hp)
      | some _ h => exact .blank (flowLinePrefix_toGStar h) hb (ih hp)
    | flowLt _ _ hw hb =>
      obtain ⟨_,_,hind⟩ := hw
      exact .blank (sindent_to_gstar_sswhite hind) hb (ih hp)

/-- If the native speculative fold succeeds, it lands at the source's first
nonblank continuation byte. A strict tab gate is allowed to fail, never to
land elsewhere. -/
lemma fold_loop_landing {q a : SurfPos} (h : LandingWalk q a)
    (hsp : a.chars.head? ≠ some ' ') (htab : a.chars.head? ≠ some '\t')
    (hnb : ∀ c, a.chars.head?=some c → isLineBreakBool c=false) :
    ∀ (s : ScannerState) (fuel count : Nat), ScannerSurfCorr s q → q.chars.length < fuel →
      blankLineTabUnderFloor (foldQuotedNewlinesLoop s count fuel).1=true ∨
      ScannerSurfCorr (skipWhitespace (foldQuotedNewlinesLoop s count fuel).1) a := by
  induction h with
  | @final q a hw =>
    intro s fuel count hc hf
    cases fuel with
    | zero => omega
    | succ f =>
      obtain ⟨ha,_⟩ := skipWhitespace_accepts s hw hc hsp htab
      right
      cases hp : a.chars with
      | nil =>
        have hnone : (skipWhitespace s).peek?=none := (peek_eq_head_of_corr ha).trans (by rw [hp]; rfl)
        simpa [foldQuotedNewlinesLoop,hnone] using ha
      | cons c cs =>
        have hhead : a.chars.head?=some c := by rw [hp]; rfl
        have hpk := (peek_eq_head_of_corr ha).trans hhead
        simpa [foldQuotedNewlinesLoop,hpk,hnb c hhead] using ha
  | @blank q r t a hw hb _ ih =>
    intro s fuel count hc hf
    obtain ⟨c,rest,he,hlb⟩ := SBBreakOk.head hb
    have hnsp : r.chars.head? ≠ some ' ' := by rw [he]; simp [lineBreak_ne_space hlb]
    have hnt : r.chars.head? ≠ some '\t' := by rw [he]; simp [lineBreak_ne_tab hlb]
    obtain ⟨hc₁,_⟩ := skipWhitespace_accepts s hw hc hnsp hnt
    have hp := (peek_eq_head_of_corr hc₁).trans (show r.chars.head? = some c by rw [he]; rfl)
    obtain ⟨hc₂,_⟩ := consumeNewline_accepts (skipWhitespace s) hb hc₁
    have hlen := GStar_SSWhite_length hw
    have hlt := SBBreakOk.length_lt hb
    cases fuel with
    | zero => omega
    | succ f =>
      cases hstrict : blankLineTabUnderFloor s
      · simpa [foldQuotedNewlinesLoop,hp,hlb,hstrict] using ih hsp htab hnb _ f (count+1) hc₂ (by omega)
      · exact .inl (by simpa [foldQuotedNewlinesLoop,hp,hlb,hstrict])

/-- A real source continuation is not a separator. This is the exact
complement of the previous terminal probe and needs no floor assumption. -/
lemma probe_rejects_continuation {q a b : SurfPos} (h : LandingWalk q a)
    (hch : PlainCharOk true false a b) (hhash : a.chars.head? ≠ some '#') :
    ∀ (s : ScannerState) (fuel : Nat), ScannerSurfCorr s q → flowPlainSeparatorAhead s fuel=false := by
  induction h with
  | @final q a hw =>
    intro s fuel hc
    obtain ⟨hsp,htab,hnb⟩ := hch.landing_ok hhash
    obtain ⟨hca,_⟩ := skipWhitespace_accepts s hw hc hsp htab
    cases fuel with
    | zero => rfl
    | succ f =>
      cases hch with
      | safe aw ch rest col hSafe hcolon hnh =>
        obtain ⟨_,hlb,hfi,_,_⟩ := isPlainSafe_facts hSafe
        have hpk := (peek_of_corr hca).1
        have hchc : ch ≠ ',' ∧ ch ≠ ']' ∧ ch ≠ '}' := by
          refine ⟨?_,?_,?_⟩ <;> intro he <;> subst ch <;> simp [isFlowIndicatorBool] at hfi
        simp [flowPlainSeparatorAhead,hpk,hlb,hcolon,hnh,hchc.1,hchc.2.1,hchc.2.2]
      | colonSafe aw next rest col hSafe =>
        obtain ⟨hnw,hnb,hfi,hpr,hbom⟩ := isPlainSafe_facts hSafe
        have hp := (peek_of_corr hca).1
        have hnext : (skipWhitespace s).peekAt? 1 = some next := by rw [peekAt_of_corr hca 1]; rfl
        have hblank : isBlankBool next=false := by simp [isBlankBool,hnw,hnb]
        simp [flowPlainSeparatorAhead,hp,isLineBreakBool,isLineFeedBool,isCarriageReturnBool,collectPlainScalar_terminates?,hnext,hblank,hfi,hpr,hbom]
      | hash => exact False.elim (hhash rfl)
  | @blank q r t a hw hb _ ih =>
    intro s fuel hc
    obtain ⟨c,rest,he,hlb⟩ := SBBreakOk.head hb
    have hnsp : r.chars.head? ≠ some ' ' := by rw [he]; simp [lineBreak_ne_space hlb]
    have hnt : r.chars.head? ≠ some '\t' := by rw [he]; simp [lineBreak_ne_tab hlb]
    obtain ⟨hc₁,_⟩ := skipWhitespace_accepts s hw hc hnsp hnt
    have hp := (peek_eq_head_of_corr hc₁).trans (show r.chars.head? = some c by rw [he]; rfl)
    obtain ⟨hc₂,_⟩ := consumeNewline_accepts (skipWhitespace s) hb hc₁
    cases fuel with
    | zero => rfl
    | succ f => simp [flowPlainSeparatorAhead,hp,hlb,ih hch hhash _ f hc₂]

/-- Invert a successful native continuation fold. A speculative fold error
cannot be a source-certified continuation, and a successful fold must land
at the exact continuation; any underindented gate must have passed. -/
lemma invert_successful_fold {n : Nat} {sp sp₁ sp₂ a b : SurfPos} {sc : ScannerState}
    (hcorr : ScannerSurfCorr sc sp) (hb : SBBreakOk sp sp₁)
    (hblank : GStar (SLEmptyOk n) sp₁ sp₂) (hpre : SFlowLinePrefix n sp₂ a)
    (hch : PlainCharOk true false a b) (hhash : a.chars.head? ≠ some '#')
    {content spaces : String} {fuel ci ie : Nat} {result : PlainScalarResult}
    (hactual : collectPlainScalarLoop sc content spaces (fuel+1) true ci ie=.ok result) :
    ∃ folded t inner, ScannerSurfCorr t a ∧ Keeps sc t ∧
      collectPlainScalarLoop t (content++folded) "" fuel true ci ie=.ok inner ∧
      result=(if inner.content.length ≤ (content++folded).length then
        {content,spaces,state:=sc,terminated:=true} else inner) := by
  have walk := landing_walk hblank hpre
  obtain ⟨hc₁,_⟩ := consumeNewline_accepts sc hb hcorr
  obtain ⟨c,hpeek,hlb,hterm⟩ := break_peek_term hb hcorr true
  cases hf : foldQuotedNewlines sc with
  | error e =>
    have hprobe := probe_rejects_continuation walk hch hhash (consumeNewline sc) (ie-sc.offset+1) hc₁
    simp [collectPlainScalarLoop,hpeek,hterm content spaces,hlb,hf,hprobe] at hactual
  | ok pair =>
    obtain ⟨folded,t⟩ := pair
    obtain ⟨hsp,htab,hnb⟩ := hch.landing_ok hhash
    have hlen := fuel_of_corr hc₁
    have hie := consumeNewline_inputEnd sc
    have hland := fold_success_landing hf
    have hca : ScannerSurfCorr t a := by
      rcases fold_loop_landing walk hsp htab hnb (consumeNewline sc)
        (sc.inputEnd-(consumeNewline sc).offset+1) 0 hc₁ (by omega) with h | h
      · rw [hland.1] at h; cases h
      · exact hland.2.symm ▸ h
    have hk : Keeps sc t := ⟨
      L4YAML.Proofs.ScannerCorrectness.ScanHelpers.foldQuotedNewlines_preserves_tokens sc t folded hf,
      foldQuotedNewlines_inputEnd hf,
      L4YAML.Proofs.EmitterScannability.foldQuotedNewlines_preserves_indents sc (folded,t) hf⟩
    have hpk : t.peek? ≠ some '#' := by rw [peek_eq_head_of_corr hca]; exact hhash
    simp only [collectPlainScalarLoop,hpeek,hterm content spaces,hlb,ite_true,hf] at hactual
    split at hactual
    · contradiction
    · cases hr : collectPlainScalarLoop t (content++folded) "" fuel true ci ie with
      | error e => rw [hr] at hactual; cases hactual
      | ok inner =>
        rw [hr] at hactual
        dsimp only at hactual
        refine ⟨folded,t,inner,hca,hk,hr,?_⟩
        by_cases hle : inner.content.length ≤ (content++folded).length
        · rw [ite_eq_left hle] at hactual ⊢
          exact (Except.ok.inj hactual).symm
        · rw [ite_eq_right hle] at hactual ⊢
          exact (Except.ok.inj hactual).symm

end L4YAML.Tests.Guards.FlowPlainSuccessfulFold
