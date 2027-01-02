module
public import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock
public import L4YAML.Proofs.Serialization.TraceOf.Document
public import L4YAML.Proofs.GrammarEquivalence.FlowEofLeaf
public import L4YAML.Proofs.Production.Acceptance.FlowIndicators

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScannerFlowCollection
open L4YAML.Proofs.FlowSync

namespace L4YAML.Tests.Guards.GrammarBracketReplay

/-- A structural receipt is labelled by its precise dispatch character. -/
inductive Bracket : Char → SurfPos → SurfPos → List Bool → List Bool → Prop where
  | openSeq {s m stack} : GLit '[' s m → Bracket '[' s m stack (true :: stack)
  | closeSeq {s m stack} : GLit ']' s m → Bracket ']' s m (true :: stack) stack
  | openMap {s m stack} : GLit '{' s m → Bracket '{' s m stack (false :: stack)
  | closeMap {s m stack} : GLit '}' s m → Bracket '}' s m (false :: stack) stack

def agrees (s : ScannerState) (stack : List Bool) : Prop :=
  s.flowStack.toList.reverse = stack

lemma agreesSize {s : ScannerState} {stack : List Bool} (hs : agrees s stack) (hf : FlowSync s) :
    s.flowLevel = stack.length := by
  rw [hf.1, ← hs]
  simp

lemma agrees_top {s : ScannerState} {k : Bool} {stack : List Bool} (hs : agrees s (k :: stack)) :
    s.flowStack.back? = some k := by
  have hh := congrArg List.reverse hs
  simp [agrees] at hh
  rw [← Array.getLast?_toList, hh]
  simp

lemma agrees_pop {s : ScannerState} {k : Bool} {stack : List Bool} (hs : agrees s (k :: stack)) :
    s.flowStack.pop.toList.reverse = stack := by
  have hh := congrArg List.reverse hs
  simp [agrees] at hh
  rw [Array.toList_pop, hh]
  simp



open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf






end L4YAML.Tests.Guards.GrammarBracketReplay
