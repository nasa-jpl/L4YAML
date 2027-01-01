module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBadTabLanding

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.Acceptance
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.PreprocessProduction L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.LandingTab L4YAML.Proofs.LineOpenGuard L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarBadTabLanding L4YAML.Tests.Guards.GrammarEntryTab
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarBadTabPhase

/-- At an actual block cursor, indentation is armed only at a line start
or at the terminal residue of a scalar/directive/document marker. -/
def TabPhase (s : ScannerState) : Prop :=
  s.col=0 ∨ s.needIndentCheck=false ∨ RestStop (fun c => TailSuffix c ∨ OffLine c) s

lemma advanceN_nic (s : ScannerState) (n : Nat) : (s.advanceN n).needIndentCheck=s.needIndentCheck := by
  unfold ScannerState.advanceN
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    unfold ScannerState.advanceNLoop
    rw [ih,advance_preserves_needIndentCheck]

lemma native_tab_phase {i : String} {s : ScannerState}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) : TabPhase s := by
  cases path with
  | seed =>
    left
    unfold scanSeed
    split
    · simp only [ScannerState.consumeBOM, ScannerState.advance]
      repeat' split
      all_goals rfl
    · rfl
  | @step u t path hs =>
    obtain ⟨p,c,hp,hkind⟩ := step_kind hs
    rcases hkind with ⟨_,_,_,hd⟩|hm|⟨_,hf⟩|⟨_,hi⟩|⟨_,_,hc⟩
    · right; right
      obtain ⟨r,hcor⟩ := corr_of_prefix (.step path hs)
      apply restStop_of_peek_stop hcor.end_eq
      intro d hd'
      rcases L4YAML.Proofs.ColFloor.scanDirective_peek hd with hnil|⟨e,he,hbr⟩
      · rw [hnil] at hd'; contradiction
      · rw [hd'] at he; cases he
        refine ⟨?_,.inl (.inl hbr)⟩
        rintro (rfl|rfl) <;> cases hbr
    · rcases hm with ⟨_,rfl⟩|⟨_,hd⟩
      · right; left
        have hz' : p.flowLevel=0 := by
          change (scanDocumentStart p).flowLevel=0 at hz
          rw [L4YAML.Proofs.ScannerCorrectness.scanDocumentStart_preserves_flowLevel] at hz
          exact hz
        have hn := preprocess_nic_false_of_noflow _ _ _ hp (by simp [ScannerState.inFlow,hz'])
        unfold scanDocumentStart
        simp [advanceN_nic,ScannerState.emit,unwindIndents_preserves_needIndentCheck,hn]
      · right; right
        obtain ⟨r,hcor⟩ := corr_of_prefix (.step path hs)
        exact (scanDocumentEnd_restTailSuffix hcor.end_eq hd).mono (fun _ h => .inl h)
    · right; left
      rcases L4YAML.Proofs.StepFacts.flow_elim hf with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,he⟩
      · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel (adOf p)
        omega
      · rfl
      · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel (adOf p)
        omega
      · rfl
      · have hfl := scanFlowEntry_preserves_flowLevel _ _ he
        have hfa := flow_dispatch_open hf (by omega : (adOf p).flowLevel=0)
        omega
    · right; left
      have hf := dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
      have hz' : p.flowLevel=0 := by rw [adOf_flowLevel] at hf; omega
      have hnf : p.inFlow=false := by simp [ScannerState.inFlow,hz']
      have hn := preprocess_nic_false_of_noflow _ _ _ hp hnf
      have had : (adOf p).needIndentCheck=false := by unfold adOf; split <;> exact hn
      have hnf' : (adOf p).inFlow=false := by unfold adOf; split <;> exact hnf
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hi.2 with ⟨_,hd⟩|⟨_,hd⟩|⟨_,hd⟩
      · exact (scanBlockEntry_needIndentCheck hnf' hd).trans had
      · exact (scanKey_needIndentCheck hnf' hd).trans had
      · exact (scanValue_needIndentCheck hd).trans had
    · have hf := dispatchContent_preserves_flowLevel _ _ _ hc.2.2
      have hz' : p.flowLevel=0 := by rw [adOf_flowLevel] at hf; omega
      have hn := preprocess_nic_false_of_noflow _ _ _ hp (by simp [ScannerState.inFlow,hz'])
      have had : (adOf p).needIndentCheck=false := by unfold adOf; split <;> exact hn
      have hpeek : (adOf p).peek?=some c := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      by_cases hbs : c='|' ∨ c='>'
      · obtain ⟨r,hcor⟩ := corr_of_prefix (.step path hs)
        rcases dispatchContent_blockScalar_restOffLine hbs hcor.end_eq hc.2.2 with h|h
        · exact .inl h
        · exact .inr (.inr (h.mono (fun _ x => .inr x)))
      · right; left
        by_cases ha : c='&'
        · subst c
          exact (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hpeek hc.2.2).2.trans had
        · by_cases ht : c='!'
          · subst c
            exact (L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hpeek hc.2.2).2.trans had
          · exact dispatchContent_needIndentCheck_false hc.2.2 ha ht (fun h => hbs (.inl h)) (fun h => hbs (.inr h)) had

def FullLineBad (s : ScannerState) (r : SurfPos) : Prop :=
  (∃ a, a.chars<:+s.input.toList ∧ a.col=0 ∧ GStar SSWhite a r) ∨
  (∃ c, r.chars.head?=some c ∧ OffLine c)

lemma FullLineBad.transport {s t : ScannerState} {r : SurfPos}
    (h : FullLineBad t r) (hi : t.input=s.input) : FullLineBad s r := by
  rcases h with ⟨a,ha,hcol,hws⟩|h
  · exact .inl ⟨a,by rwa [←hi],hcol,hws⟩
  · exact .inr h

lemma bad_ws_full_line {s : ScannerState} {q : SurfPos} {e : ScanError}
    (hc : ScannerSurfCorr s q) (hphase : TabPhase s)
    (he : skipToContentWs s=.error e) : FullLineBad s (skipSep q) := by
  obtain ⟨r,hr,hbad,hw,hn⟩ := bad_ws_source hc he
  rw [hr]
  rcases hphase with hz|hn'|hstop
  · obtain ⟨pre,hpre,_⟩ := hc.input_prefix
    exact .inl ⟨q,⟨pre,hpre.symm⟩,hc.col_eq.trans hz,hw⟩
  · rw [hn] at hn'; contradiction
  · obtain ⟨cs,col⟩ := r
    cases cs with
    | nil => exact (hbad.headNonempty rfl).elim
    | cons d tl =>
      have hst := hbad.stop
      change ¬(d=' ' ∨ d='\t') ∧ ¬(d='\n' ∨ d='\r') ∧ d≠'#' at hst
      have hh := (hstop.to_surface hc).across_whites hw (by rfl : (d::tl).head?=some d) hst.1
      rcases hh with ⟨hbr|hhash⟩|hOff
      · rcases hst.2.1 with h
        simp [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] at hbr
        exact (h hbr).elim
      · exact (hst.2.2 hhash).elim
      · exact .inr ⟨d,rfl,hOff⟩

lemma bad_loop_full_line {s : ScannerState} {q : SurfPos} {e : ScanError} {fuel : Nat}
    (hc : ScannerSurfCorr s q) (hphase : TabPhase s) (he : skipToContentLoop s fuel=.error e) :
    FullLineBad s (skipSep q) := by
  induction fuel generalizing s q with
  | zero => simp [skipToContentLoop] at he
  | succ fuel ih =>
    unfold skipToContentLoop at he
    dsimp only [] at he
    split at he
    · rename_i er hw
      exact bad_ws_full_line hc hphase hw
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
          have hz : t.col=0 := by
            rw [←hcz.col_eq]
            cases hbreak <;> rfl
          rw [hskip]
          split at he
          · exact (ih (corr_of_simpleKeyAllowed_update true hcz) (.inl hz) he).transport hin
          · exact (ih hcz (.inl hz) he).transport hin
        · simp at he
      · simp at he

lemma bad_preprocess_full_line {i : String} {s : ScannerState} {q : SurfPos} {l c : Nat}
    (path : ScanPrefix i s) (hz : s.flowLevel=0) (hc : ScannerSurfCorr s q)
    (he : scanNextToken_preprocess s=.error (.tabInIndentation l c)) :
    FullLineBad s (skipSep q) := by
  unfold scanNextToken_preprocess at he
  cases h : skipToContent s with
  | error e => exact bad_loop_full_line hc (native_tab_phase path hz) h
  | ok w =>
    simp only [bind,Except.bind,h] at he
    repeat' split at he <;> simp_all [pure,Except.pure]

end L4YAML.Tests.Guards.GrammarBadTabPhase
