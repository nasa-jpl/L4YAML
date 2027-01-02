module
public meta import L4YAML.CapstoneAttr
public import L4YAML.Proofs.GrammarEquivalence.GrammarDanglingClosure
public import L4YAML.Proofs.GrammarEquivalence.IffGapCensus

@[expose] public section

open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse

namespace L4YAML.Tests.Guards.Section77

lemma scans : ∀ k, k < errorCtors → ScansAt k
  | 0, _ => L4YAML.Tests.Guards.GrammarFullPreprocessTab.scan0
  | 1, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt1
  | 2, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt2
  | 3, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt3
  | 4, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt4
  | 5, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt5
  | 6, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt6
  | 7, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt7
  | 8, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_8
  | 9, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_9
  | 10, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_10
  | 11, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_11
  | 12, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt12
  | 13, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_13
  | 14, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt14
  | 15, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_15
  | 16, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt16
  | 17, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt17
  | 18, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt18
  | 19, _ => L4YAML.Tests.Guards.NodePropertyAtStep.leaf19_universal
  | 20, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt20
  | 21, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt21
  | 22, _ => L4YAML.Tests.Guards.StreamLanding.scansAt22
  | 23, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt23
  | 24, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt24
  | 25, _ => L4YAML.Tests.Guards.GrammarHistorySelection.scan25
  | 26, _ => L4YAML.Tests.Guards.GrammarHistorySelection.scan26
  | 27, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_27
  | 28, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_28
  | 29, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_29
  | 30, _ => L4YAML.Tests.Guards.GrammarTrailingClosure.leaf30_universal
  | 31, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_31
  | 32, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt32
  | 33, _ => L4YAML.Tests.Guards.GrammarStreamClosure.scansAt33
  | 34, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt34
  | 35, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt35
  | 36, _ => L4YAML.Tests.Guards.GrammarDanglingClosure.leaf36_universal
  | 37, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_37
  | 38, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt38
  | 39, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_39
  | 40, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt40
  | 41, _ => L4YAML.Tests.Guards.UndefinedAliasAtStep.leaf41_universal
  | 42, _ => L4YAML.Tests.Guards.StreamLast.scansAt42
  | 43, _ => L4YAML.Tests.Guards.IffGapCensus.scansAt_43
  | 44, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt44
  | 45, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt45
  | 46, _ => L4YAML.Tests.Guards.StreamGuardSource.scansAt46
  | n + 47, h => by unfold errorCtors at h; omega

lemma shape : ∀ k, k < errorCtors → ShapeAt k
  | 0, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_0
  | 1, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_1
  | 2, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_2
  | 3, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_3
  | 4, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_4
  | 5, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_5
  | 6, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_6
  | 7, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_7
  | 8, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_8
  | 9, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_9
  | 10, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_10
  | 11, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_11
  | 12, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_12
  | 13, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_13
  | 14, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_14
  | 15, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_15
  | 16, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_16
  | 17, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_17
  | 18, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_18
  | 19, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_19
  | 20, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_20
  | 21, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_21
  | 22, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_22
  | 23, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_23
  | 24, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_24
  | 25, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_25
  | 26, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_26
  | 27, _ => L4YAML.Tests.Guards.UniversalShape27.shape27
  | 28, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_28
  | 29, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_29
  | 30, _ => L4YAML.Tests.Guards.ActualTripleSeparation.actual_last_two.1
  | 31, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_31
  | 32, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_32
  | 33, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_33
  | 34, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_34
  | 35, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_35
  | 36, _ => L4YAML.Tests.Guards.ActualTripleSeparation.actual_last_two.2
  | 37, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_37
  | 38, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_38
  | 39, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_39
  | 40, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_40
  | 41, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_41
  | 42, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_42
  | 43, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_43
  | 44, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_44
  | 45, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_45
  | 46, _ => L4YAML.Tests.Guards.IffGapCensus.shapeAt_46
  | n + 47, h => by unfold errorCtors at h; omega

end L4YAML.Tests.Guards.Section77

namespace L4YAML.Proofs.GrammarEquivalence
open L4YAML.Tests.Guards.Section77

/-- Group 7.7: `parseYaml` accepts exactly the inputs the grammar reads with well-formed traces.
It does not say which documents are returned. -/
@[capstone]
theorem parse_iff_grammar (input : String) :
    (∃ docs, parseYaml input = .ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input :=
  parse_iff_grammar_of_gap input
    (iffGap_of_leaves scans shapeProps shapeBlocks shape
      L4YAML.Tests.Guards.KeyContentComplete.traceAll_universal input)

end L4YAML.Proofs.GrammarEquivalence
