module
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepAssembly
public import L4YAML.Proofs.GrammarEquivalence.OwedHere

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.LineBoundClosure

lemma step_line_le {i : String} {s t : ScannerState} (path : ScanPrefix i s)
    (h : scanNextToken s = .ok (some t)) : s.line ≤ t.line := by
  have path' : ScanPrefix i t := .step path h
  obtain ⟨a,ha⟩ := corr_of_prefix path
  obtain ⟨b,hb⟩ := corr_of_prefix path'
  obtain ⟨pre,hs,hoff⟩ := ha.input_prefix
  obtain ⟨pre',ht,hoff'⟩ := hb.input_prefix
  have hin := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  have hin' := L4YAML.Tests.Guards.OwedHere.input_of_prefix path'
  have hs' : i.toList = pre ++ a.chars := by rwa [←hin]
  have ht' : i.toList = pre' ++ b.chars := by rwa [←hin']
  have hpre : pre <+: i.toList := ⟨_,hs'.symm⟩
  have hpre' : pre' <+: i.toList := ⟨_,ht'.symm⟩
  have hlt := L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress s t h
  rcases List.prefix_or_prefix_of_prefix hpre hpre' with ⟨mid,hm⟩ | ⟨mid,hm⟩
  · rw [(ha.line_col pre hs).2.2.2.1, (hb.line_col pre' ht).2.2.2.1,←hm]
    exact lineBreaks_le_append pre mid
  · exfalso
    rw [←hoff,←hoff',←hm,listByteSize_append] at hlt
    omega

def LineBound (s : ScannerState) : Prop :=
  ∀ j, j < s.tokens.size → ∀ l, lineAt s.tokens j = some l → l ≤ s.line

lemma lineAt_pos (ts : Array PT) (j : Nat) : lineAt ts j = (posAt ts j).map YamlPos.line := by
  unfold lineAt posAt
  rw [Option.map_map]
  rfl

lemma lineBound_step {i : String} {s t : ScannerState} (path : ScanPrefix i s)
    (h : scanNextToken s = .ok (some t)) (hs : LineBound s) : LineBound t := by
  obtain ⟨hk,hslot,_,_,_,_,_,hemit,_⟩ := PositionalStepProofs.stepFacts i s t path h
  intro j hj l hl
  by_cases hOld : j < s.tokens.size
  · have hpos : posAt t.tokens j = posAt s.tokens j := by
      rcases hk.2 j hOld with hph | ⟨_,heq,_⟩
      · exact (hslot j hOld hph).2
      · exact heq
    have hline : lineAt t.tokens j = lineAt s.tokens j := by rw [lineAt_pos,lineAt_pos,hpos]
    rw [hline] at hl
    exact Nat.le_trans (hs j hOld l hl) (step_line_le path h)
  · obtain ⟨l',hl',_,hlt⟩ := hemit j hj (by omega)
    rw [hl] at hl'
    cases hl'
    exact hlt

lemma lineBound_seed (i : String) : LineBound (scanSeed i) := by
  unfold scanSeed
  split
  · simp only [ScannerState.consumeBOM,ScannerState.advance]
    repeat' split
    all_goals
      unfold LineBound
      intro j hj l hl
      have hj0 : j = 0 := by change j < 1 at hj; omega
      subst j
      change some 0 = some l at hl
      cases hl
      omega
  · unfold LineBound
    intro j hj l hl
    have hj0 : j = 0 := by change j < 1 at hj; omega
    subst j
    change some 0 = some l at hl
    cases hl
    omega

lemma lineBound_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) : LineBound s := by
  induction path with
  | seed => exact lineBound_seed _
  | step path h ih => exact lineBound_step path h ih
end L4YAML.Tests.Guards.LineBoundClosure
