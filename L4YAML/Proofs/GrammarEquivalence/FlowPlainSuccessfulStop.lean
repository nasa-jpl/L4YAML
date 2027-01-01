module
public import L4YAML.Proofs.GrammarEquivalence.FlowCommentTypedStop

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCoupling
open L4YAML.Tests.Guards.FlowCommentSeparatorTransport
open L4YAML.Tests.Guards.FlowCommentFoldLanding
open L4YAML.Tests.Guards.FlowCommentTypedStop
namespace L4YAML.Tests.Guards.FlowPlainSuccessfulStop

/-- On a successful native scalar result, a source-certified stop rewinds
exactly, even if the scanner's enclosing floor differs from the grammar's
index. A floor refusal is excluded by the actual successful result. -/
lemma stop_rewinds_success {n : Nat} {q p r : SurfPos} {s : ScannerState}
    (hstop : FStop n .flowIn q) (hborrow : GStar SSWhite q p)
    (hc : ScannerSurfCorr s p) (hb : SBBreakOk p r)
    {fuel ci : Nat} {content spaces : String} {result : PlainScalarResult}
    (hactual : collectPlainScalarLoop s content spaces (fuel+1) true ci s.inputEnd=.ok result) :
    result = {content,spaces,state:=s,terminated:=true} := by
  obtain ⟨c,hpeek,hlb,hterm⟩ := break_peek_term hb hc true
  cases hf : foldQuotedNewlines s with
  | error e =>
    have he := failed_fold_rewinds_of_flow_stop (content:=content) (spaces:=spaces) (fuel:=fuel) (ci:=ci)
      hstop hborrow hc hb hpeek (hterm content spaces) hf
    rw [hactual] at he
    exact Except.ok.inj he
  | ok pair =>
    obtain ⟨folded,t⟩ := pair
    obtain ⟨a,hbd,hct⟩ := successful_fold_boundary hstop hborrow hc hb hf
    simp only [collectPlainScalarLoop,hpeek,hterm content spaces,hlb,ite_true,hf] at hactual
    by_cases hcomment : a.chars.head?=some '#'
    · have hp := (peek_eq_head_of_corr hct).trans hcomment
      simp [hp] at hactual
      exact hactual.symm
    · have hLit : LitStop a := by cases hbd <;> simp_all [LitStop]
      have hpk : t.peek? ≠ some '#' := by rw [peek_eq_head_of_corr hct]; exact hcomment
      split at hactual
      · contradiction
      · cases hg : (decide (t.currentIndent ≥ 0) && decide ((t.col : Int) ≤ t.currentIndent))
        · simp only [hg,Bool.false_eq_true,ite_false,bind,Except.bind] at hactual
          cases fuel with
          | zero => simp [collectPlainScalarLoop] at hactual; exact hactual.symm
          | succ f =>
            rw [collectPlainScalarLoop_stops t _ "" f true ci s.inputEnd hct
              (L4YAML.Tests.Guards.GrammarPlainAcceptance.lit_stop_ok hLit) (fun h => Bool.noConfusion h)] at hactual
            simp at hactual
            exact hactual.symm
        · simp [hg,bind,Except.bind] at hactual

/-- Terminal preservation needs only the actual native success and exact
source terminal; no external scope floor or physical success oracle. -/
lemma source_terminal_success {n : Nat} {q : SurfPos} (hstop : FStop n .flowIn q)
    (hcol : q.col>0) (s : ScannerState) (hc : ScannerSurfCorr s q)
    (fuel ci : Nat) (content : String) (hfuel : q.chars.length < fuel)
    {result : PlainScalarResult} (hactual : collectPlainScalarLoop s content "" fuel true ci s.inputEnd=.ok result) :
    ∃ p, ScannerSurfCorr result.state p ∧ GStar SSWhite q p ∧ Keeps s result.state ∧ result.content=content := by
  have ht := trivia_of_flow_stop hstop
  cases ht with
  | @boundary q a hw hb =>
    obtain ⟨w,spaces,k,heq,hcw,hkw,hk,hsp⟩ :=
      collectPlainScalarLoop_whites hw s content "" true ci s.inputEnd hc hcol
    obtain ⟨f,hf⟩ : ∃ f, fuel=(f+1)+k := ⟨fuel-k-1,by omega⟩
    rw [hf,heq] at hactual
    have he : collectPlainScalarLoop w content spaces (f+1) true ci s.inputEnd =
        .ok {content,spaces,state:=w,terminated:=true} := by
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
    rw [hactual] at he; cases he
    exact ⟨a,hcw,hw,hkw,rfl⟩
  | @blank q p r hw hb _ =>
    obtain ⟨w,spaces,k,heq,hcw,hkw,hk,_⟩ :=
      collectPlainScalarLoop_whites hw s content "" true ci s.inputEnd hc hcol
    obtain ⟨f,hf⟩ : ∃ f, fuel=(f+1)+k := ⟨fuel-k-1,by omega⟩
    rw [hf,heq,← hkw.2.1] at hactual
    have he := stop_rewinds_success hstop hw hcw hb hactual
    cases he
    exact ⟨p,hcw,hw,hkw,rfl⟩

end L4YAML.Tests.Guards.FlowPlainSuccessfulStop
