module
public import L4YAML.Proofs.GrammarEquivalence.OwedSeedClosure
public import L4YAML.Proofs.GrammarEquivalence.OwedStepSplit
public import L4YAML.Parser.Composition
public import L4YAML.Proofs.Serialization.TraceOf.UniqueFlow

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.RefusalFlowEnd

def Exhausted (q : SurfPos) : Prop := (skipSep q).chars = []




end L4YAML.Tests.Guards.RefusalFlowEnd
