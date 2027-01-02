module
public import L4YAML.Proofs.GrammarEquivalence.RootDepthBasis

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.RootBoundaryGuards
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ValueProducerOrigin
namespace L4YAML.Tests.Guards.RootBlockExit

/-- If preprocessing has closed the last block frame, the next successful
dispatcher can append only the actual document marker. No new node or
collection can be inserted after the root-closing blockEnd. -/
lemma root_unwind_marker_append {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hs : 1 < s.indents.size) (hp : p.indents.size ≤ 1) :
    ∃ t : Positioned YamlToken, q.tokens = p.tokens.push t ∧
      (t.val = .documentStart ∨ t.val = .documentEnd) := by
  have hu : unwindIndents p (-1) = p := unwindIndents_of_size_le_one hp
  rcases root_unwind_dispatch path hpre hstep hs hp with ⟨_,rfl⟩ | ⟨_,he⟩
  · refine ⟨⟨p.currentPos,.documentStart,p.currentPos⟩,?_,.inl rfl⟩
    simp [scanDocumentStart,hu,advanceN_preserves_tokens,ScannerState.emit,ScannerState.currentPos]
  · refine ⟨⟨p.currentPos,.documentEnd,p.currentPos⟩,?_,.inr rfl⟩
    rw [scanDocumentEnd_tokens_eq p q he,hu]
    rfl

/-- Retroactive key insertion may open a block but never closes one.
Consequently a zero-depth final cut was already zero at each earlier
scanner state containing that cut. -/
lemma prefix_block_depth_monotone {a b : Array (Positioned YamlToken)}
    (hs : SlotTransport a b) (n : Nat) (hn : n ≤ a.size) :
    df a 0 n ≤ df b 0 n := by
  induction n with
  | zero => simp
  | succ i ih =>
    have hia : i < a.size := by omega
    obtain ⟨hsize,hkeep⟩ := hs
    have hib : i < b.size := by omega
    have h1 := ih (by omega)
    have hwa : L4YAML.Proofs.StreamShape.wt (tok a i) ≤ L4YAML.Proofs.StreamShape.wt (tok b i) := by
      unfold tok
      rw [Array.getElem?_eq_getElem hia,Array.getElem?_eq_getElem hib]
      simp only [Option.map_some]
      rcases hkeep i hia with he | ⟨hph,hkey | hmap⟩
      · rw [he]; omega
      · rw [hph,hkey]; decide
      · rw [hph,hmap]; decide
    rw [df_add a (Nat.zero_le i) (Nat.le_succ i),df_one,
      df_add b (Nat.zero_le i) (Nat.le_succ i),df_one]
    omega

lemma balance_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    BalInv s := by
  induction path with
  | seed =>
    unfold scanSeed
    split
    · have h := BalInv_init input
      exact BalInv.ofFields _ _ (consumeBOM_preserves_tokens _) (consumeBOM_indents _)
        (Or.inl (by simp [ScannerState.consumeBOM,advance_preserves_directivesPresent]))
        (Or.inl (consumeBOM_preserves_simpleKey _)) (consumeBOM_preserves_simpleKeyStack _) h
    · exact BalInv_init input
  | step hpath hstep ih =>
    obtain ⟨hA,hD⟩ := dirInv_of_prefix hpath
    exact BalInv_scanNextToken _ _ hA hD (repInv_of_prefix hpath).2 ih hstep

lemma actual_cut_depth {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    df s.tokens 0 s.tokens.size = (s.indents.size : Int)-1 := by
  have h := df_eq_dep s.tokens 0 s.tokens.size
  simp only [Nat.zero_add,List.take_zero,L4YAML.Proofs.BlockBalance.dep,List.map_nil,List.sum_nil,Int.sub_zero] at h
  rw [h]
  have hh := (balance_of_prefix path).dep
  unfold vals at hh
  rw [List.take_of_length_le (by simp [toks])]
  exact hh

end L4YAML.Tests.Guards.RootBlockExit
