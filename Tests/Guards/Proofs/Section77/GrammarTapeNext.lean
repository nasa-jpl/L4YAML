import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock
import L4YAML.Proofs.Serialization.TraceOf.Document
import Tests.Guards.Proofs.Section77.GrammarBracketReplay
import Tests.Guards.Proofs.Section77.RefusalEndReceipt
import Tests.Guards.Proofs.OwedHereFlow
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge

open L4YAML.Tests.Guards.GrammarBracketReplay


open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeNext

lemma content_starts {c : YamlContext} {s : SurfPos} (h : ContentHead c s) :
    skipSep s = s ∧ s.chars ≠ [] := by
  refine ⟨skipSep_stop (contentHead_sepStop h),?_⟩
  obtain ⟨ch,r,k,rfl,_⟩ := contentHead_facts h
  simp






open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)








end L4YAML.Tests.Guards.GrammarTapeNext
