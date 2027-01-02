module
public import L4YAML.Proofs.GrammarEquivalence.ExplicitLineClosure
public import L4YAML.Proofs.GrammarEquivalence.TopBlockPayer

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.EntrySiteClosure
open L4YAML.Tests.Guards.DocumentProgress
open L4YAML.Tests.Guards.TopBlockPayer
open L4YAML.Tests.Guards.ExplicitLineClosure
namespace L4YAML.Tests.Guards.NarrowFrontier

/-- The remaining mapping-entry obligation is only the property head.
The block-head part is derived unconditionally from successful scanning. -/
def PropertySites (ts : TrailingFrontier.Toks) : Prop :=
  ∀ (p : ParseState) (fuel : Nat) (key : YamlValue) (q : ParseState),
    p.tokens = ts → p.peek? = some .key → flowNesting ts p.pos = 0 →
    (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q) →
    q.peek? = some .value →
    PropHeadOK q.advance (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col

lemma key_sites_iff_property {input : String} {ts : TrailingFrontier.Toks}
    (hs : scanFiltered input = .ok ts) : KeyValueSites ts ↔ PropertySites ts := by
  constructor
  · intro h p fuel key q ht hp hz hk hv
    exact (h p fuel key q ht hp hz hk hv).1
  · intro h p fuel key q ht hp hz hk hv
    exact ⟨h p fuel key q ht hp hz hk hv,
      block_head_universal hs p q fuel key ht hp hz hk hv⟩

lemma paired_shape_from_property_boundary
    (hprop : ∀ input ts, scanFiltered input = .ok ts → PropertySites ts)
    (hboundary : ∀ input ts, scanFiltered input = .ok ts → AfterDocumentBoundary ts) :
    ShapeAt 30 ∧ ShapeAt 36 :=
  paired_shape_remaining (fun i t h => (key_sites_iff_property h).mpr (hprop i t h)) hboundary

end L4YAML.Tests.Guards.NarrowFrontier
