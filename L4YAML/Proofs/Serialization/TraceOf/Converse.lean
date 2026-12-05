/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Parser.Composition
public import L4YAML.Proofs.Parser.StreamCompleteness
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-!
# The converse of 7.7, as a skeleton (item 563)

`parseYaml_of_gap`: an input whose every trace is a well-formed serialization is accepted, GIVEN
`ConverseGap input` — the legs of the converse not yet proved, one field each.  The build checks
that the legs compose; paying the converse is emptying the gap.
-/

@[expose] public section

namespace L4YAML.Proofs.Serialization.TraceOf.Converse

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- Placeholders carry no event and are neither a directive nor a `---`. -/
lemma goOut_filter_placeholder (ts : List (Positioned YamlToken)) (pending : List String) :
    goOut (ts.filter fun t => t.val != .placeholder) pending = goOut ts pending := by
  induction ts generalizing pending with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨p, v, q⟩ := t
    cases v <;> simp [List.filter_cons, goOut, tokenEvent, ih]

/-- The scan-trace leg speaks of `scan`'s tokens; the parser reads them without placeholders. -/
lemma tokenEvents_filter_placeholder (tokens : Array (Positioned YamlToken)) :
    tokenEvents (tokens.filter fun t => t.val != .placeholder) = tokenEvents tokens := by
  rw [tokenEvents_eq_goOut, tokenEvents_eq_goOut, Array.toList_filter,
    goOut_filter_placeholder]

/-- What the converse of 7.7 still owes at `input`, one field per leg. -/
structure ConverseGap (input : String) : Prop where
  /-- The scanner accepts (owed from membership in the exact surface language). -/
  scans : ∃ tokens, scan input = .ok tokens
  /-- The scan's token events are a trace of the input (`ScanTraceGap`, item 548). -/
  trace : ∃ B BF, ScanTraceGap B BF input
  /-- The scanner's tokens have the parser's shape. -/
  shape : ∀ tokens, scanFiltered input = .ok tokens → TokenGrammar tokens

/-- **The converse of 7.7, conditionally.** -/
lemma parseYaml_of_gap (input : String) (g : ConverseGap input) (h_wf : TraceWellFormed input) :
    ∃ docs, parseYaml input = .ok docs := by
  obtain ⟨tokens, h_scan⟩ := g.scans
  obtain ⟨B, BF, gt⟩ := g.trace
  have h_filt : scanFiltered input = .ok (tokens.filter fun t => t.val != .placeholder) := by
    simp [scanFiltered, h_scan]
  have h_state : TokenStateOk (tokens.filter fun t => t.val != .placeholder) := by
    unfold TokenStateOk
    rw [tokenEvents_filter_placeholder]
    exact h_wf _ (scan_trace_of_gap input tokens gt h_scan)
  obtain ⟨docs, h_docs⟩ := parseStream_accepts _ (g.shape _ h_filt) h_state
  exact ⟨docs.map YamlDocument.compose, by simp [parseYaml, parseYamlRaw, h_filt, h_docs]⟩

end L4YAML.Proofs.Serialization.TraceOf.Converse
