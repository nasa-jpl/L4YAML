import Tests.Guards.Proofs.OwedAliasStep
import Tests.Guards.Proofs.BlockBareWalk

/-!
# Item 958 — the alias step's three scanner facts over the leading character: the instances

`content_added`, `content_no_directive` and `content_allowed` are stated once over the character the step's
preprocessing stops at; since item 964 they live in `OwedAliasStep.lean`, where the alias step calls them, and the
copies at `*` and `"` are gone.  This file keeps their instances at `*` and the quotes, and where `CP` fails.
-/

namespace L4YAML.Tests.Guards.OwedStepFacts
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs StepFacts
open L4YAML.Proofs.DirectiveRuns (vals toks)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedHere (CP PlainP)

/-! ## The statements at `*`, `"`, `'`, and where a hypothesis fails

At `*` each gives the former alias statement back.  At a quote the hypotheses are
`QuoteReadingAt.landing`, `BlockBareWalk.q_cp` and the scalar's token.  At `-` `.` `%` `?` `:` `&` `!` `CP` fails, and
`content_no_directive`'s `c ≠ '%'` fails at `%`: the rows (`LeadingCharRows.lean`) show the conclusions failing there. -/

example {s p s' : ScannerState} (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') : ∃ (N : List PT) (v : PT),
    s'.tokens.toList = s.tokens.toList ++ N ++ [v] ∧ (∃ n, v.val = .alias n) ∧ s.offset ≤ v.pos.offset ∧
      ∀ t ∈ N, (t.val = .blockEnd ∨ t.val = .placeholder) ∧ s.offset ≤ t.pos.offset := by
  obtain ⟨n, hn⟩ := alias_token hc
  obtain ⟨N, v, h1, h2, h3⟩ := content_added hpre hn
  exact ⟨N, v, h1, ⟨n, h2⟩, h3⟩

example {s p s' : ScannerState} (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') : p.directivesPresent = false := by
  obtain ⟨n, hn⟩ := alias_token hc
  refine content_no_directive h hpre (by decide) fun t ht => ?_
  obtain rfl : YamlToken.alias n = t := by simpa [vals, toks, hn] using ht
  exact ⟨nofun, nofun⟩

example {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '*'))) (hdp : p.directivesPresent = false) :
    p.simpleKeyAllowed = true := by
  exact content_allowed path hf hp hC hpre hdp (surf_preprocess path hpre) fun r => by
    simp [PlainP, FlowP, PropP, isNsChar] <;> decide

/-- at either quote: the landing and `CP` are proved, for any state -/
example {c : Char} {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hdp : p.directivesPresent = false) (hc : c = '"' ∨ c = '\'') {q : SurfPos} (hq : ScannerSurfCorr p q) :
    p.simpleKeyAllowed = true := by
  obtain ⟨h1, -⟩ := L4YAML.Tests.Guards.QuoteReadingAt.landing path hpre hq hc
  refine content_allowed path hf hp hC hpre hdp ?_ fun r => (L4YAML.Tests.Guards.QuoteReadingAt.q_cp hc).plain
  rw [h1]
  exact L4YAML.Tests.Guards.OwedHere.surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans
    (L4YAML.Tests.Guards.OwedHere.input_of_prefix path)) hq

example (r : List Char) : ∀ c ∈ ['-', '.', '%', '?', ':', '&', '!'], ¬ CP c r := by
  simp [CP, PropP]

/-- at `&` and `!`, where `CP` fails: `content_allowed_ns`'s premises on the character hold -/
example {c : Char} (hc : c = '&' ∨ c = '!') : (isNsChar c ∧ c ≠ '#') ∧ c ≠ ':' := by
  rcases hc with rfl | rfl <;> simp [isNsChar] <;> decide

end L4YAML.Tests.Guards.OwedStepFacts
