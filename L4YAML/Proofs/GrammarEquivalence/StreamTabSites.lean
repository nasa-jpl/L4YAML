module
public import L4YAML.Proofs.GrammarEquivalence.ScalarTabContent
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryTab
public import L4YAML.Proofs.GrammarEquivalence.GrammarIndicatorTab
public import L4YAML.Proofs.GrammarEquivalence.StreamHistory

@[expose] public section

open L4YAML L4YAML.Scanner L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.StreamGuardSource L4YAML.Tests.Guards.StreamSites
open L4YAML.Tests.Guards.GrammarStreamClosure
namespace L4YAML.Tests.Guards.StreamTabSites

def NoTab : ScanError → Prop
  | .tabInIndentation .. => False
  | _ => True

/-- The two points where the scanner can still reject an original member for a tab. -/
def TabHistory : Prop :=
  ∀ i s, Member i → ScanPrefix i s →
    Covers NoTab (scanNextToken_preprocess s) ∧
    ∀ p c, StreamGuardWalk.Reach s p c →
      Covers NoTab (scanNextToken_dispatchBlockIndicators (adOf p) c)

set_option maxHeartbeats 1200000

local instance scanYamlDirective_safe : ∀ s p pos, Covers NoTab (scanYamlDirective s p pos) := by
  intros; unfold scanYamlDirective; guardWalk
local instance scanTagDirective_safe : ∀ s p pos, Covers NoTab (scanTagDirective s p pos) := by
  intros; unfold scanTagDirective; guardWalk
local instance scanDirective_safe : ∀ s, Covers NoTab (scanDirective s) := by
  intros; unfold scanDirective; guardWalk
local instance scanDocumentEnd_safe : ∀ s, Covers NoTab (scanDocumentEnd s) := by
  intros; unfold scanDocumentEnd; guardWalk
local instance scanNextToken_dispatchStructural_safe : ∀ s c, Covers NoTab (scanNextToken_dispatchStructural s c) := by
  intros; unfold scanNextToken_dispatchStructural; guardWalk
local instance scanNextToken_checkDanglingNode_safe : ∀ s p, Covers NoTab (scanNextToken_checkDanglingNode s p) := by
  intros; unfold scanNextToken_checkDanglingNode; guardWalk
local instance scanNextToken_checkFlowValueIndent_safe : ∀ s p, Covers NoTab (scanNextToken_checkFlowValueIndent s p) := by
  intros; unfold scanNextToken_checkFlowValueIndent; guardWalk
local instance scanNextToken_checkNoPendingDirectives_safe : ∀ s, Covers NoTab (scanNextToken_checkNoPendingDirectives s) := by
  intros; unfold scanNextToken_checkNoPendingDirectives; guardWalk
local instance scanNextToken_checkBareDocument_safe : ∀ s, Covers NoTab (scanNextToken_checkBareDocument s) := by
  intros; unfold scanNextToken_checkBareDocument; guardWalk
local instance scanNextToken_checkFlowAdjacency_safe : ∀ s c, Covers NoTab (scanNextToken_checkFlowAdjacency s c) := by
  intros; unfold scanNextToken_checkFlowAdjacency; guardWalk
local instance validateFlowClose_safe : ∀ s, Covers NoTab (validateFlowClose s) := by
  intros; unfold validateFlowClose; guardWalk
local instance scanFlowEntry_safe : ∀ s, Covers NoTab (scanFlowEntry s) := by
  intros; unfold scanFlowEntry; guardWalk
local instance scanNextToken_dispatchFlowIndicators_safe : ∀ s c, Covers NoTab (scanNextToken_dispatchFlowIndicators s c) := by
  intros; unfold scanNextToken_dispatchFlowIndicators; guardWalk
  all_goals trivial
local instance scanNextToken_checkAdjacentValue_safe : ∀ s c, Covers NoTab (scanNextToken_checkAdjacentValue s c) := by
  intros; unfold scanNextToken_checkAdjacentValue; guardWalk

lemma step_free {i : String} {s : ScannerState} (hm : Member i) (path : ScanPrefix i s)
    (ht : TabHistory) : Covers NoTab (scanNextToken s) := by
  obtain ⟨hpre,hblock⟩ := ht i s hm path
  unfold scanNextToken
  refine cover_bind_eq hpre fun r hr => ?_
  cases r with
  | none => guardWalk
  | some x =>
    obtain ⟨p,c⟩ := x
    refine cover_bind_eq inferInstance fun u hd => ?_
    cases u
    refine cover_bind_eq inferInstance fun u hv => ?_
    cases u
    refine cover_bind_eq inferInstance fun a hs => ?_
    cases a with
    | some => guardWalk
    | none =>
      refine cover_bind_eq inferInstance fun u hn => ?_
      cases u
      refine cover_bind_eq inferInstance fun u hb => ?_
      cases u
      refine cover_bind_eq inferInstance fun b hf => ?_
      cases b with
      | some => guardWalk
      | none =>
        have h := hblock p c ⟨hr,hd,hv,hs,hn,hb,hf⟩
        unfold adOf at h
        refine cover_bind_eq h fun z hz => ?_
        cases z with
        | some => guardWalk
        | none =>
          have hc := ScalarTabContent.content_ok (tc:=false) hm path hr hz
          have hsafe : Covers NoTab (scanNextToken_dispatchContent (adOf p) c) := by
            constructor
            intro e he
            have hh := hc.ok e he
            cases e <;> first | exact True.intro | exact hh
          unfold adOf at hsafe
          guardWalk

lemma exact_tab : ScansAt 0 ↔ TabHistory := by
  constructor
  · intro h i s hm path
    have cut (e : ScanError) (he : scanNextToken s=.error e) : NoTab e := by
      have nh := h i e (site_implies_refusal ⟨s,path,.inl he⟩)
      cases e <;> first | exact True.intro | exact (nh rfl hm).elim
    constructor
    · constructor
      intro e he
      apply cut
      simp only [scanNextToken,he,bind,Except.bind]
    · intro p c hr
      constructor
      intro e he
      exact cut e (indicator_step ⟨p,c,hr,he⟩)
  · intro ht i e he hk hm
    obtain ⟨s,path,hx⟩ := refusal_local he
    rcases hx with hx|⟨hn,hx⟩
    · have h := (step_free hm path ht).ok e hx
      cases e <;> first | exact h.elim | cases hk
    · have := end_support hm path (stream_eof hm path hn) hn hx
      omega



/-- The independent source-provenance branch has now discharged the
indicator half of TabHistory. Only preprocessing remains. -/
def PrepTab : Prop :=
  ∀ i s, Member i → ScanPrefix i s → Covers NoTab (scanNextToken_preprocess s)

lemma exact_tab_preprocess : ScansAt 0 ↔ PrepTab := by
  rw [exact_tab]
  constructor
  · intro h i s hm path
    exact (h i s hm path).1
  · intro h i s hm path
    refine ⟨h i s hm path,?_⟩
    intro p c hr
    obtain ⟨hp,_,_,hs,_,_,_⟩ := hr
    have hc := L4YAML.Tests.Guards.GrammarIndicatorTab.member_indicator_tab (tc:=false) hm path hp hs
    constructor
    intro e he
    have hsafe := hc.ok e he
    cases e <;> first | exact True.intro | exact hsafe


end L4YAML.Tests.Guards.StreamTabSites
