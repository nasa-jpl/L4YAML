module
public import L4YAML.Proofs.GrammarEquivalence.TopBlockClosure
public import L4YAML.Proofs.GrammarEquivalence.DocumentProgress
public import L4YAML.Proofs.GrammarEquivalence.InitialExpect

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.DocumentProgress
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.TopBlockPayer

/-- No block mapping is opened in a flow collection in any successful scan.
The saved key can be suspended by nested flow and restored; its original
depth-zero slot is kept through non-bracket rewrites and finally filtering. -/
lemma blockOpenAtTop (input : String) (ts : TrailingFrontier.Toks)
    (hs : scanFiltered input = .ok ts) : BlockOpenAtTop ts := by
  intro p ht hpk
  have he := pos_lt_of_peek hpk
  have h := top_filtered hs p.pos (by rw [←ht]; exact he)
  have ht' : tok ts p.pos = some .blockMappingStart := by rwa [peek_eq_tok,ht] at hpk
  unfold tok at ht'
  rw [Array.getElem?_eq_getElem (by rw [←ht]; exact he)] at ht'
  exact h (Option.some.inj ht')

lemma paired_shape_remaining
    (hkeys : ∀ input ts, scanFiltered input = .ok ts → KeyValueSites ts)
    (hboundary : ∀ input ts, scanFiltered input = .ok ts → AfterDocumentBoundary ts) :
    ShapeAt 30 ∧ ShapeAt 36 :=
  paired_shape_from_boundary hkeys blockOpenAtTop hboundary

end L4YAML.Tests.Guards.TopBlockPayer
