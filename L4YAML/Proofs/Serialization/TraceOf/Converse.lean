/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Parser.Composition
public import L4YAML.Proofs.Parser.StreamCompleteness
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import L4YAML.Proofs.Serialization.ScannerShape
public import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc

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
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.ScannerShape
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


/-- **The exact surface language** (7.7, step 5a(ii)): the inputs the annotated grammar derives.
`TLYamlStream` is the surface grammar without `scannerDrop`, so, unlike `InYamlLanguage`, this
excludes inputs.  Narrowing the grammar (`[211]` explicit-only, `[206]` on `[207]`) narrows it. -/
def ExactSurfaceLanguage (input : String) : Prop := ∃ ev, TraceOf input ev

/-- **The verdict of an accepted input, from its scan's trace** (item 813): an input has one
trace (`traceOf_det`), so where the scanner's events are a trace every trace is the scanner's. -/
lemma verdict_of_trace {input : String} {tokens : Array (Positioned YamlToken)}
    (h_tr : TraceOf input (tokenEvents tokens))
    (hw : SerializationWellFormed (tokenEvents tokens)) : TraceWellFormed input :=
  fun _ h_ev => traceOf_det h_ev h_tr ▸ hw

/-- What the biconditional of 7.7 still owes at `input`, one field per leg: three for the
converse, `trace` for both directions.  The forward direction's verdict is no leg since item
813: `verdict_of_trace` gives it from `trace`. -/
structure IffGap (input : String) : Prop where
  /-- A member whose traces are well formed is accepted by the scanner. -/
  scans : ExactSurfaceLanguage input → TraceWellFormed input → ∃ tokens, scan input = .ok tokens
  /-- Ask for the scan's trace only under the premise of the direction being proved.
  A successful scan alone need not have a trace (`P270.AnchorAlias.no_gap`). -/
  trace : ∀ tokens, scan input = .ok tokens →
    ((∃ docs, parseYaml input = .ok docs) ∨ (ExactSurfaceLanguage input ∧ TraceWellFormed input)) →
    ∃ B BF, ScanTraceGap B BF input
  /-- On such a member the scanner's tokens have the parser's shape. -/
  shape : ExactSurfaceLanguage input → TraceWellFormed input →
    ∀ tokens, scanFiltered input = .ok tokens → TokenGrammar tokens

/-- The converse's gap, from the biconditional's, at a member with well-formed traces. -/
lemma IffGap.converse {input : String} (g : IffGap input) (h_lang : ExactSurfaceLanguage input)
    (h_wf : TraceWellFormed input) : ConverseGap input := by
  obtain ⟨tokens, h_scan⟩ := g.scans h_lang h_wf
  exact ⟨⟨tokens, h_scan⟩, g.trace tokens h_scan (.inr ⟨h_lang, h_wf⟩), g.shape h_lang h_wf⟩

/-- **7.7 `parse_iff_grammar`, conditionally**: the biconditional, given `IffGap input`. -/
lemma parse_iff_grammar_of_gap (input : String) (g : IffGap input) :
    (∃ docs, parseYaml input = .ok docs) ↔ ExactSurfaceLanguage input ∧ TraceWellFormed input := by
  constructor
  · rintro ⟨docs, h⟩
    cases h_scan : scan input with
    | error e => simp [parseYaml, parseYamlRaw, scanFiltered, h_scan] at h
    | ok tokens =>
      have h_filt : scanFiltered input = .ok (tokens.filter fun t => t.val != .placeholder) := by
        simp [scanFiltered, h_scan]
      cases h_ps : parseStream (tokens.filter fun t => t.val != .placeholder) with
      | error e => simp [parseYaml, parseYamlRaw, h_filt, h_ps] at h
      | ok raw =>
        obtain ⟨B, BF, gt⟩ := g.trace tokens h_scan (.inl ⟨docs, h⟩)
        have h_tr := scan_trace_of_gap input tokens gt h_scan
        have h_state : SerializationWellFormed (tokenEvents tokens) := by
          rw [← tokenEvents_filter_placeholder, serializationWellFormed_iff_check]
          exact scanFiltered_parseStream_ok_checkFrom_full input _ raw h_filt h_ps
        exact ⟨⟨_, h_tr⟩, verdict_of_trace h_tr h_state⟩
  · rintro ⟨h_lang, h_wf⟩
    exact parseYaml_of_gap input (g.converse h_lang h_wf) h_wf

end L4YAML.Proofs.Serialization.TraceOf.Converse
