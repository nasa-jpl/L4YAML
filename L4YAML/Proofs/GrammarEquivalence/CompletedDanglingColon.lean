module
public import L4YAML.Proofs.GrammarEquivalence.PropertyReservation

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.ScalarWalkColFloor
open L4YAML.Proofs.LineOpenGuard
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.DanglingStepCases
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.CompletedDanglingColon


lemma flow_dispatch_char {s q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some q)) :
    c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = ',' := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals try contradiction
  all_goals simp_all

/-- A nonstructural actual step never dispatches a space or tab. -/
lemma nonstructural_no_ws {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (hc : 0 < p.col) :
    isWhiteSpaceBool c = false := by
  obtain ⟨p',c',he,harms⟩ := step_arms hstep
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · have hh := structural_some_col hstr; omega
  · rcases flow_dispatch_char hflow with rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  · have hn := (dispatchContent_ok_charFacts hcontent).1
    cases h : isWhiteSpaceBool c
    · rfl
    · simp [isWhiteSpaceBool,isSpaceBool,isTabBool] at h
      exact (hn h).elim

/-- The completed-node stop class admits only a colon in a successful
block landing with its key flag down. -/
lemma node_stop_step_colon {s p q : ScannerState} {c : Char} {t : YamlToken}
    (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hpcol : 0 < p.col) (hpf : p.inFlow = false)
    (hflag : p.simpleKeyAllowed = false)
    (ht : lastRealTokenVal? p.tokens = some t) (htc : t.completesFlowValue = true)
    (hstop : NodeStop c) :
    c = ':' ∧ scanValue (adOf p) = .ok q := by
  obtain ⟨p',c',he,harms⟩ := step_arms hstep
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hs | hflow | hblock | ⟨hnstr,hcontent⟩
  · have he := structural_some_col hs; omega
  · rcases flow_dispatch_char hflow with rfl | rfl | rfl | rfl | rfl <;> exact (by simp [NodeStop,NodeTail,TailSuffix,OffLine] <;> decide : ¬ NodeStop _) hstop |>.elim
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨hc,_⟩ | ⟨hc,_⟩ | ⟨hc,hv⟩
    · exact (hstop.not_dash_or_question (.inl hc)).elim
    · exact (hstop.not_dash_or_question (.inr hc)).elim
    · exact ⟨hc,hv⟩
  · have hcc := (dispatchContent_ok_charFacts hcontent).2 hstop
    subst c
    have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hpf
    have hadska : (adOf p).simpleKeyAllowed = false := by unfold adOf; split <;> exact hflag
    have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
    have hlast : lastRealTokenVal? (adOf p).tokens = some t := by rw [hadtok]; exact ht
    have hbad : scanNextToken_checkAdjacentValue (adOf p) ':' ≠ .ok () := by
      simp [scanNextToken_checkAdjacentValue,hadf,hadska,hlast,htc]
    have hsuc := hstep
    unfold scanNextToken at hsuc
    rw [hpre] at hsuc
    simp only [bind,Except.bind] at hsuc
    cases hdn : scanNextToken_checkDanglingNode s p with
    | error e => rw [hdn] at hsuc; cases hsuc
    | ok u =>
      cases u
      rw [hdn] at hsuc
      simp only [bind,Except.bind] at hsuc
      cases hfv : scanNextToken_checkFlowValueIndent s p with
      | error e => rw [hfv] at hsuc; cases hsuc
      | ok u =>
        cases u
        rw [hfv,hnstr] at hsuc
        simp only [bind,Except.bind] at hsuc
        cases hnd : scanNextToken_checkNoPendingDirectives p with
        | error e => rw [hnd] at hsuc; cases hsuc
        | ok u =>
          cases u
          rw [hnd] at hsuc
          cases hbare : scanNextToken_checkBareDocument p with
          | error e => rw [hbare] at hsuc; cases hsuc
          | ok u =>
            cases u
            rw [hbare] at hsuc
            simp only [bind,Except.bind,pure,Except.pure] at hsuc
            cases hfl : scanNextToken_dispatchFlowIndicators (adOf p) ':' with
            | error e => unfold adOf at hfl; rw [hfl] at hsuc; cases hsuc
            | ok o =>
              cases o with
              | some r =>
                have hh := flow_dispatch_char hfl
                simp at hh
              | none =>
                have hfl' := hfl
                unfold adOf at hfl'
                rw [hfl'] at hsuc
                cases hb : scanNextToken_dispatchBlockIndicators (adOf p) ':' with
                | error e => unfold adOf at hb; rw [hb] at hsuc; cases hsuc
                | ok o =>
                  cases o with
                  | some r =>
                    have hb' := hb
                    unfold adOf at hb'
                    rw [hb'] at hsuc
                    obtain rfl := Option.some.inj (Except.ok.inj hsuc)
                    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨hh,_⟩ | ⟨hh,_⟩ | ⟨_,hval⟩
                    · cases hh
                    · cases hh
                    · exact ⟨rfl,hval⟩
                  | none =>
                    have hb' := hb
                    unfold adOf at hb'
                    rw [hb'] at hsuc
                    cases hcheck : scanNextToken_checkAdjacentValue (adOf p) ':' with
                    | error e => unfold adOf at hcheck; rw [hcheck] at hsuc; cases hsuc
                    | ok u => cases u; exact (hbad hcheck).elim



/-- The scanner-side rest-of-line theorem also closes the completed
node after multiline content; it does not need a same-line reservation. -/
lemma completed_rest_stop_next_colon {input : String} {s p q : ScannerState} {c : Char} {t : YamlToken}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : s.inFlow = false) (hcol : 0 < s.col)
    (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false)
    (hr : LastTokenReal s.tokens) (hd : danglingNodePos? s ≠ none)
    (ht : lastRealTokenVal? s.tokens = some t) (htc : t.completesFlowValue = true)
    (hrest : RestNodeStop s) : c = ':' ∧ scanValue (adOf p) = .ok q := by
  obtain ⟨hline,hc,htok,hind,hk,hpf⟩ := dangling_stale_landing path hstep hpre hf hcol hnic hska hr hd
  have hpc : 0 < p.col := by omega
  have hflag := successful_dangling_next hd hpre hstep
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hspc : 0 < sp.col := by rw [hcorr.col_eq]; exact hcol
  obtain ⟨mid,ws,land,hcases,hws,hcomment,hcp,hland,_⟩ :=
    preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
  have hpk := preprocess_peek_eq s p c hpre
  have hnw := nonstructural_no_ws hpre hstep hpc
  have hnw' : ¬(c = ' ' ∨ c = '\t') := by
    rintro (rfl | rfl) <;> cases hnw
  have hmd : mid = sp := by
    rcases hcases with ⟨_,_,_,hcross⟩ | ⟨he,_⟩
    · have he := (hcross (by omega) hpf).2.2.1
      rw [he] at hflag; cases hflag
    · exact he
  have hland' : land = ws := by
    rcases hland with h | h
    · exact h
    · rw [hpk] at h; cases h
  have hh : ws.chars.head? = some c := by
    rw [←hland']
    exact (L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcp).symm.trans hpk
  rw [hmd] at hws
  have hstop := (hrest.to_surface hcorr).across_whites hws hh hnw'
  exact node_stop_step_colon hstep hpre hpc hpf hflag (by rwa [htok]) htc hstop

end L4YAML.Tests.Guards.CompletedDanglingColon
