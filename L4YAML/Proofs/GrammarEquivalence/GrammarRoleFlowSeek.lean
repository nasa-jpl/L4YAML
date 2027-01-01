module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleFlowPlan

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleTape
open L4YAML.Tests.Guards.GrammarRoleCut
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleFlowPlan
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarRoleFlowSeek

def FlowChar (c : Char) : Prop := c = '[' ∨ c = ']' ∨ c = '{' ∨ c = '}' ∨ c = ','

inductive Piece : Char → SurfPos → SurfPos → List Bool → List Bool → Role → Role → Prop where
  | openSeq {s m stack before} : GLit '[' s m → Can (!stack.isEmpty) .starter before →
      Piece '[' s m stack (true::stack) before .fresh
  | closeSeq {s m stack before} : GLit ']' s m → (stack = [] → TrailingOk m.chars) →
      Piece ']' s m (true::stack) stack before .json
  | openMap {s m stack before} : GLit '{' s m → Can (!stack.isEmpty) .starter before →
      Piece '{' s m stack (false::stack) before .fresh
  | closeMap {s m stack before} : GLit '}' s m → (stack = [] → TrailingOk m.chars) →
      Piece '}' s m (false::stack) stack before .json
  | comma {s m stack before} : GLit ',' s m → (!stack.isEmpty) = true → before ≠ .fresh →
      Piece ',' s m stack stack before .fresh

lemma read_seek_flow {mode : Bool} {act : Action} {before : Role} {s m q : SurfPos} {c : Char}
    (h : Read mode s m act) (hn : Need mode before act) (hc : FlowChar c) (hq : skipSep s = q)
    (hch : q.chars.head? = some c) : (skipSep m = q ∧ (act = .trivia ∨ mode = false)) ∨ (c = ',' ∧ act = .comma ∧ GLit ',' q m) := by
  have he : (skipSep s).chars.head? = some c := hq ▸ hch
  cases h with
  | sep h => exact .inl ⟨(sep_skip h).symm.trans hq,Or.inl rfl⟩
  | inlineSep h => exact .inl ⟨(sepInLine_skip h).symm.trans hq,Or.inl rfl⟩
  | indent h => exact .inl ⟨(sindent_skip h).symm.trans hq,Or.inl rfl⟩
  | comments h => exact .inl ⟨(sslComments_skip h).symm.trans hq,Or.inl rfl⟩
  | lineComment h => exact .inl ⟨(slComment_skip h).symm.trans hq,Or.inl rfl⟩
  | docPrefix h =>
    cases h with
    | comments _ _ h => exact .inl ⟨(gstar_slComment_skip h).symm.trans hq,Or.inr hn⟩
    | bom _ _ _ _ =>
      simp [skipSep,skip] at he
      exfalso
      subst c
      simp [FlowChar] at hc
  | emptyNode h => cases h; exact .inl ⟨hq,Or.inl rfl⟩
  | plain h _ _ =>
    have hstop := contentHead_sepStop (plain_contentHead h)
    rw [skipSep_stop hstop] at he
    obtain ⟨_,hf,_⟩ := plain_steps h
    cases hf with
    | nonIndicator ch rest col _ hi =>
      simp at he
      subst ch
      rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact (hi (by decide)).elim
    | dashSafe _ _ _ _ => simp at he; subst c; simp [FlowChar] at hc
    | colonSafe _ _ _ _ => simp at he; subst c; simp [FlowChar] at hc
    | questionSafe _ _ _ _ => simp at he; subst c; simp [FlowChar] at hc
  | directive h =>
    cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | docStart h =>
    cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | docEnd h =>
    cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | quotedSingle h _ _ =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | quotedDouble h _ =>
    cases h with
    | mk _ _ _ hl _ _ => cases hl <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | literal h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | folded h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip] at he; subst c; simp [FlowChar] at hc
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip] at he; subst c; simp [FlowChar] at hc
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip] at he; subst c; simp [FlowChar] at hc
  | dash h => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | question h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | colon h _ => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | gluedColon h => cases h <;> simp [skipSep,skip] at he <;> subst c <;> simp [FlowChar] at hc
  | comma h =>
    have hstop : skipSep s = s := by cases h; simp [skipSep,skip]
    rw [hstop] at hq; subst q
    have hh : c = ',' := by cases h; simp at hch; exact hch.symm
    exact .inr ⟨hh,rfl,h⟩



lemma flow_agrees {s : ScannerState} {a : List Bool} (hs : agrees s a) (hf : FlowSync s) :
    s.inFlow = !a.isEmpty := by
  have hl := agreesSize hs hf
  unfold ScannerState.inFlow
  rw [hl]
  cases a <;> rfl

lemma starter_agrees {s : ScannerState} {a : List Bool} {u : Role}
    (hs : agrees s a) (hf : FlowSync s) (hr : RoleRel a (nativeRole s) u)
    (hc : Can (!a.isEmpty) .starter u) : Can s.inFlow .starter (nativeRole s) := by
  rw [flow_agrees hs hf]
  rcases hr with rfl | rfl
  · exact Or.inl rfl
  · exact hc


lemma piece_receipt {s : ScannerState} {q r : SurfPos} {a b : List Bool}
    {u v : Role} {c : Char} (h : Piece c q r a b u v)
    (hc : ScannerSurfCorr s q) (hs : agrees s a) (hf : FlowSync s)
    (hr : RoleRel a (nativeRole s) u) :
    FlowReceipt s c r b v := by
  cases h with
  | openSeq hl hcan => exact open_seq hc hl hs (starter_agrees hs hf hr hcan)
  | openMap hl hcan => exact open_map hc hl hs (starter_agrees hs hf hr hcan)
  | closeSeq hl ht =>
    apply close_seq hc hl hs hf
    have hlev := agreesSize hs hf
    by_cases h1 : s.flowLevel = 1
    · have hnil : b = [] := by
        have := agreesSize hs hf
        cases b <;> simp_all
      exact validateFlowClose_from_trailing (scanFlowSequenceEnd_accepts s hc hl).1 (ht hnil)
    · have hpos : 0 < s.flowLevel := by simp_all
      have hnew := L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos s hpos
      have hne : (scanFlowSequenceEnd s).flowLevel ≠ 0 := by omega
      simp [validateFlowClose,hne,pure,Except.pure]
  | closeMap hl ht =>
    apply close_map hc hl hs hf
    have hlev := agreesSize hs hf
    by_cases h1 : s.flowLevel = 1
    · have hnil : b = [] := by
        have := agreesSize hs hf
        cases b <;> simp_all
      exact validateFlowClose_from_trailing (scanFlowMappingEnd_accepts s hc hl).1 (ht hnil)
    · have hpos : 0 < s.flowLevel := by simp_all
      have hnew := L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos s hpos
      have hne : (scanFlowMappingEnd s).flowLevel ≠ 0 := by omega
      simp [validateFlowClose,hne,pure,Except.pure]
  | comma hl hpos hn =>
    have hflow : s.inFlow = true := (flow_agrees hs hf).trans hpos
    have hrole : nativeRole s = u := by
      rcases hr with h | h
      · simp [h] at hpos
      · exact h
    exact comma hc hl hs hflow (hrole.symm ▸ hn)


end L4YAML.Tests.Guards.GrammarRoleFlowSeek
