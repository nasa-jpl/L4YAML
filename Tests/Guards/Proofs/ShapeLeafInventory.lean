module

public import L4YAML.Proofs.Scanner.FlowReplay
public import L4YAML.Proofs.Scanner.IndentReplay
public import L4YAML.Proofs.Scanner.AnchorReplay
public import L4YAML.Proofs.Scanner.AliasTrailingContent
public import L4YAML.Proofs.Parser.StreamCompleteness
public import L4YAML.Proofs.Parser.StreamShapeScan
public import L4YAML.Proofs.Parser.ParserWellBehaved

/-!
# What the five open `shape` leaves can stand on (item 1037): an inventory, compiled

No statement, no proof.  Each `example` names a declaration item 1037's pricing cites, so that the build fails when
one of them goes; the item's entry in `DOCS.md` says what each is for.  The pricing also cites declarations of
guard files that are not `module` files, which this file cannot import: `IffGapCensus.shapeAt_of_bare`,
`shapeAt_of_refusal`, `shapeAt_of_unraised` and `refused_not_tokenGrammar`; `ParseRaised.raised`; `NodeWalk.all_ok`;
`DuplicateTagDirectiveRefused.refused`; `UndeclaredTagHandleRefusedNode.node_refused_check`;
`UndeclaredTagHandleRefused.refused`; `PositionalStepProofs.stepFacts`, `docStartFact` and `propLineFact`
(`PositionalStepAssembly.lean`).  Those were read once, by `#check` in a scratch file, and are not compiled here.  Capstone: `parse_iff_grammar`, leaves
`shape.27`, `shape.28`, `shape.30`, `shape.36`, `shape.41` of `IffGapCensus`.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.ShapeLeafInventory
open L4YAML.Proofs

/-! The replays of the scanner state, each along every scan prefix (items 877, 878, 892). -/
example := @FlowReplay.flowReplay_of_prefix
example := @FlowReplay.flowInv_of_prefix
example := @FlowReplay.FlowInv_scanNextToken
example := @IndentReplay.indentReplay_of_prefix
example := @IndentReplay.pendingKeys_size_of_prefix
example := @AnchorReplay.anchorReplay_of_prefix
example := @AnchorReplay.alias_guard_iff_trace
example := @AnchorReplay.anchorReplay_eq_eventAnchors

/-! The scanner's own refusal of an alias directly behind a property (item 854). -/
example := @L4YAML.Scanner.validateAliasClose_block

/-! Facts of a finished scan's filtered array. -/
example := @StreamShape.scanFiltered_PropsShaped
example := @StreamShape.scanFiltered_BlocksClosed
example := @StreamShape.scanFiltered_StreamEndLast
example := @Serialization.ScannerShape.scanFiltered_DirectivesClosed
example := @Serialization.ScannerShape.scanFiltered_TagUsesShaped

/-! The token grammar: its checker is sound, an accepted scan has it, and with the state check it is accepted. -/
example := @TokenGrammar.checkTokenGrammar_sound
example := @StreamShape.tokenGrammar_of_scan_accepted
example := @StreamShape.tokenGrammar_of_parseStream
example := @TokenGrammar.parseStream_accepts

/-! A parse state never moves back (28's bound sits on it). -/
example := @ParserWellBehaved.parseNode_pos_mono_all

end L4YAML.Tests.Guards.ShapeLeafInventory
