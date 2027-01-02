module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowLayoutNative

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarOwnedDispatch
open L4YAML.Tests.Guards.GrammarFlowLayoutNative
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarAlignedEntryPhase (SourceColonFollower)
open L4YAML.Tests.Guards.GrammarBracketReplay
namespace L4YAML.Tests.Guards.GrammarFlowSeparationNative

/-- Final whitespace in a real grammar separator is either on a line
already above the scope's floor or follows the original n-space prefix.
The scanner's tab check reads exactly this distinction. -/
def FinalWhite (n : Nat) (s m : SurfPos) : Prop :=
  (n ≤ s.col ∧ GStar SSWhite s m) ∨ SFlowLinePrefix n s m

lemma final_white {n : Nat} {s m : SurfPos}
    (h : FinalWhite n s m) : GStar SSWhite s m := by
  rcases h with ⟨_,h⟩|h
  · exact h
  · exact flowLinePrefix_toGStar h

lemma stop_ws {p : SurfPos} (h : SepStop p) : p.chars.head? ≠ some ' ' ∧ p.chars.head? ≠ some '\t' := by
  obtain ⟨cs,col⟩ := p
  cases cs with
  | nil => simp
  | cons c cs => simp [SepStop] at h; simp_all

/-- Exact native whitespace acceptance in either case, before knowing that
native preprocessing succeeds. The final source line pays its own tab gate. -/
lemma ws_from_source {s : ScannerState} {q r : SurfPos} {n : Nat}
    (hc : ScannerSurfCorr s q) (h : FinalWhite n q r)
    (hf : s.inFlow=true) (hi : s.currentIndent < (n : Int))
    (hstop : SepStop r) : ∃ t, skipToContentWs s=.ok t ∧ ScannerSurfCorr t r ∧ Keeps s t := by
  obtain ⟨hsp,htab⟩ := stop_ws hstop
  unfold skipToContentWs
  split
  · have hflow : (skipSpaces s).inFlow=true := by
      unfold ScannerState.inFlow at *
      rw [skipSpaces_preserves_flowLevel]; exact hf
    have hk : Keeps s (skipSpaces s) := keeps_skipSpacesLoop _ s
    have hm : ScannerSurfCorr (skipWhitespace (skipSpaces s)) r ∧
        ¬ (((skipSpaces s).col : Int) ≤ (skipSpaces s).currentIndent) ∧
        Keeps s (skipWhitespace (skipSpaces s)) := by
      rcases h with ⟨hq,hw⟩ | hpre
      · have hh := skipSpacesLoop_prefix_accepts 0 s q q r (s.inputEnd-s.offset)
          (.zero _) hw hc hsp (by have := fuel_of_corr hc; omega)
        obtain ⟨z,hz,hwhite,_,_⟩ := hh
        obtain ⟨hfin,hkeep⟩ := skipWhitespace_accepts (skipSpaces s) hwhite hz hsp htab
        have hc' := hz.col_eq
        have hcol := L4YAML.Proofs.ScannerCoupling.skipSpaces_corr s q hc
        obtain ⟨k',sp',hs',hc''⟩ := hcol
        have he := ScannerSurfCorr_unique hz hc''
        subst sp'
        have hinc := SIndent_col hs'
        refine ⟨hfin,?_,hk.trans hkeep⟩
        rw [hk.currentIndent,←hc''.col_eq]; omega
      · exact flowLinePrefix_accepts s hpre hc hsp htab hi
    simp only [hflow, Bool.not_true, Bool.false_and, Bool.false_or, decide_eq_true_eq, hm.2.1, ↓reduceIte]
    exact ⟨_,rfl,hm.1,hm.2.2⟩
  · obtain ⟨hc',hk⟩ := skipWhitespace_accepts s (final_white h) hc hsp htab
    exact ⟨_,rfl,hc',hk⟩

/-- Once the grammar has reached its final whitespace prefix, the entire
actual preprocessing operation succeeds at that precise source byte.
No successful-preprocess assumption is used. -/
lemma final_preprocess_from_source {s : ScannerState} {q r : SurfPos} {n : Nat} {c : Char}
    (hc : ScannerSurfCorr s q) (h : FinalWhite n q r)
    (hf : s.inFlow=true) (hi : s.currentIndent < (n : Int))
    (hstop : SepStop r) (hhead : r.chars.head?=some c) :
    ∃ p, scanNextToken_preprocess s=.ok (some (p,c)) ∧ ScannerSurfCorr p r := by
  obtain ⟨w,hw,hcw,hkeep⟩ := ws_from_source hc h hf hi hstop
  have hp := (peek_eq_head_of_corr hcw).trans hhead
  have hflow : w.inFlow=true := by
    unfold ScannerState.inFlow at *
    rw [skipToContentWs_preserves_flowLevel _ _ hw]; exact hf
  have hnb : isLineBreakBool c=false := by
    obtain ⟨cs,col⟩ := r
    cases cs with
    | nil => simp at hhead
    | cons d ds => simp at hhead; subst d; simp [SepStop] at hstop
                   simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool,hstop]
  have hhash : c ≠ '#' := by
    obtain ⟨cs,col⟩ := r
    cases cs with
    | nil => simp at hhead
    | cons d ds => simp at hhead; subst d; simp [SepStop] at hstop; exact hstop.2.2
  have hcomment : skipToContentComment w=w := by simp [skipToContentComment,hp,hhash]
  have hsk : skipToContent s=.ok w := by
    simp [skipToContent,skipToContentLoop,hw,hcomment,hp,hnb]
  let t := closeStaleExplicitKey (saveSimpleKey w)
  have hmore := L4YAML.Proofs.ScannerCoupling.peek_some_hasMore w c hp
  have hpeek : t.peek?=some c := by
    unfold t
    rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek]
    exact hp
  have hct : ScannerSurfCorr t r := L4YAML.Proofs.ScanStrictCoupling.closeStaleExplicitKey_corr _ _
    (L4YAML.Proofs.StructureCoupling.saveSimpleKey_corr _ _ hcw)
  have hm : w.hasMore=true := by simp [ScannerState.hasMore,hmore]
  refine ⟨t,?_,hct⟩
  unfold scanNextToken_preprocess
  simp [bind,Except.bind,pure,Except.pure,hsk,hm,hflow,t,hpeek]



end L4YAML.Tests.Guards.GrammarFlowSeparationNative
