module

public import L4YAML.Proofs.Scanner.DirectiveReplay

@[expose] public section Blanket

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The three directive flags along a scan: consumer and axiom census (DOCS item 891)

Capstone 7.7 `parse_iff_grammar`, legs `scans` and `shape`.  `directive_flags_of_prefix` is the tree's
consumer of `L4YAML/Proofs/Scanner/DirectiveReplay.lean`: at every state of a scan the three flags the
leaves `duplicateYamlDirective`, `directiveAfterContent` and `directiveWithoutDocument` are raised on
are the replays of the token array.  Standard axioms only, no `native_decide`. -/

namespace Tests.Guards.DirectiveReplayAxioms

open L4YAML L4YAML.Scanner L4YAML.Proofs.DirectiveReplay
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)

lemma directive_flags_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    SeenReplay s ∧ AllowReplay s ∧ DpReplay s :=
  ⟨seenReplay_of_prefix path, allowReplay_of_prefix path, dpReplay_of_prefix path⟩

/-- info: 'Tests.Guards.DirectiveReplayAxioms.directive_flags_of_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms directive_flags_of_prefix

/-- info: 'L4YAML.Proofs.DirectiveReplay.inv_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inv_of_prefix

end Tests.Guards.DirectiveReplayAxioms

end Blanket
