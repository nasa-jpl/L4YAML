/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedAliasStep

/-!
# What `Leaf .here .alias` needs beyond `cursor_alias_block_of_prefix` (item 930, PRICED)

`leaf_here_alias_of` derives the leaf from six OPEN statements, each a `def … : Prop`, none proved here:

* inside flow: `AliasFlowStep` (the scanner's facts of the step), `AliasFlowRead` (the cursor across the step, behind
  an opener, a `,` or a `:`), `AliasFlowExplicit` (the leaf's own text behind a flow `?`);
* with a property in front: `AliasPropAllowed` (a simple key is allowed at the preprocessed state), `AliasPropFront`
  (the column and the levels of a state behind a property), `AliasPropRead` (the cursor across the step).

The other facts of the property case are proved by lemmas that take no property premise (`prop_facts`).
Every index is the input, a scanner state (in front, preprocessed, behind), a projection of its tokens
(`lastIs`), a surface position, or a column `w`; none ranges over the scan's history.
`Tests/AdversarialInstantiation/AliasRest.lean` (`P930`) tests each statement by its text.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedAliasRest
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Proofs.StepFacts (cutLevels)

/-- The step of a scan that reads an alias. -/
def AliasStep (i : String) (s p s' : ScannerState) : Prop :=
  ScanPrefix i s ∧ scanNextToken s = .ok (some s') ∧ scanNextToken_preprocess s = .ok (some (p, '*')) ∧
    scanNextToken_dispatchContent (adOf p) '*' = .ok s'

/-- The last real token satisfies `f`. -/
def lastIs (s : ScannerState) (f : YamlToken → Bool) : Bool := (realToks s).head?.any (f ·.val)

def entryOpen : YamlToken → Bool
  | .flowSequenceStart | .flowMappingStart | .flowEntry => true
  | _ => false

def isAlias : YamlToken → Bool
  | .alias _ => true
  | _ => false

/-! ## Inside flow -/

/-- The scanner's facts of an alias step inside flow: no property in front; behind, the same flow stack, levels,
outermost opener and `?` states, an alias as last real token, the alias's span, and a key saved on the line behind
an opener or a `,`. -/
def FlowFacts (i : String) (s s' : ScannerState) : Prop :=
  lastIs s (·.isNodeProperty) = false ∧ s'.flowLevel ≠ 0 ∧ s'.flowStack = s.flowStack ∧ levelsOf s' = levelsOf s ∧
    flowStart s' = flowStart s ∧ lastIs s' isAlias = true ∧ flowExplicitOpen i s' = flowExplicitOpen i s ∧
    (∀ w, explicitOpen i s' w = explicitOpen i s w) ∧ SCNsAliasNode (skipSep (surf i s)) (surf i s') ∧
    (lastIs s entryOpen = true → keyOk s' = true)

/-- OPEN.  The facts hold at every alias step inside flow. -/
def AliasFlowStep : Prop := ∀ i s p s', AliasStep i s p s' → s.flowLevel ≠ 0 → FlowFacts i s s'

/-- OPEN.  Inside flow, not behind a `?`, the alias step keeps the cursor. -/
def AliasFlowRead : Prop := ∀ i s s', ScanPrefix i s → scanNextToken s = .ok (some s') → s.flowLevel ≠ 0 →
  Cursor i s → (skipSep (surf i s)).chars.head? = some '*' → FlowFacts i s s' → lastIs s (· == .key) = false →
  Cursor i s'

/-- OPEN.  Behind a flow `?` the leaf's own text: the membership premise stays. -/
def AliasFlowExplicit : Prop := ∀ i s p s', (∃ ev, TraceOf i ev) → AliasStep i s p s' → Owed i s → s.flowLevel ≠ 0 →
  lastIs s (· == .key) = true → Cursor i s'

/-! ## Outside flow with a property in front -/

/-- The facts of an alias step outside flow that `cursor_alias` reads behind the step, the key saved at each. -/
def PropFacts (i : String) (s s' : ScannerState) : Prop :=
  s'.flowLevel = 0 ∧ (propsOf s').isEmpty = true ∧ parkOf s' = .finished ∧
    SCNsAliasNode (skipSep (surf i s)) (surf i s') ∧ (∀ w, explicitOpen i s' w = explicitOpen i s w) ∧
    levelsOf s' = cutLevels (skipSep (surf i s)).col (levelsOf s) ∧
    keyOk s' = true ∧ s'.simpleKey.pos.col = (skipSep (surf i s)).col

/-- Behind a property the cursor is right of the top level, and no level is open at the stream's start or a `---`. -/
def PropFront (i : String) (s : ScannerState) : Prop :=
  topWidth s < (surf i s).col ∧ (parkOf s = .streamStart ∨ parkOf s = .documentStart → levelsOf s = [])

/-- OPEN.  At an alias step outside flow behind a property a simple key is allowed at the preprocessed state. -/
def AliasPropAllowed : Prop := ∀ i s p s', AliasStep i s p s' → s.flowLevel = 0 → (propsOf s).isEmpty = false →
  p.simpleKeyAllowed = true

/-- OPEN.  `PropFront` at every state of a scan outside flow with a property in front. -/
def AliasPropFront : Prop := ∀ i s, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = false → PropFront i s

/-- OPEN.  Outside flow behind a property the alias step keeps the cursor. -/
def AliasPropRead : Prop := ∀ i s s', ScanPrefix i s → scanNextToken s = .ok (some s') → s.flowLevel = 0 →
  (propsOf s).isEmpty = false → Cursor i s → (skipSep (surf i s)).chars.head? = some '*' → PropFront i s →
  PropFacts i s s' → Cursor i s'

/-! ## The derivation -/

/-- The separations in front of an alias step end at its `*`. -/
lemma star_at {i : String} {s p : ScannerState} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '*'))) : (skipSep (surf i s)).chars.head? = some '*' := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨-, -, sp_prep, -, -, -, hcp, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p '*' hcorr hpre
  obtain ⟨r, hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars p sp_prep _ hcp
    (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre)
  rw [← surf_preprocess path hpre, L4YAML.Tests.Guards.OwedHere.surf_of_corr
    ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (L4YAML.Tests.Guards.OwedHere.input_of_prefix path))
    hcp, hr]; rfl

/-- `PropFacts` off the lemmas of the block case, none of which takes a property premise, and a key allowed. -/
lemma prop_facts {i : String} {s p s' : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') (hk : p.simpleKeyAllowed = true) :
    PropFacts i s s' := by
  obtain ⟨hf', hp', hpk', ha, hE⟩ := alias_step path hf h hpre hc
  have hpc : (skipSep (surf i s)).col = p.col := by rw [← surf_preprocess path hpre]; rfl
  have hpf : p.flowLevel = 0 := by rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre, hf]
  obtain ⟨hok, hcol⟩ := alias_key_saved hpre hpf hk hc
  exact ⟨hf', hp', hpk', ha, hE, by rw [hpc]; exact alias_levels path hf hpre hc, hok, by rw [hpc]; exact hcol⟩

/-- **`Leaf .here .alias` from the six open statements** and `cursor_alias_block_of_prefix`. -/
lemma leaf_here_alias_of (hFS : AliasFlowStep) (hFR : AliasFlowRead) (hFX : AliasFlowExplicit)
    (hPA : AliasPropAllowed) (hPF : AliasPropFront) (hPR : AliasPropRead) : Leaf .here .alias := by
  rintro i s s' p c m path hO h hpre ⟨rfl, hc⟩
  by_cases hf : s.flowLevel = 0
  · by_cases hp : (propsOf s).isEmpty = true
    · exact cursor_alias_block_of_prefix path hf hp hO.here h hpre hc
    · have hp : (propsOf s).isEmpty = false := by simpa using hp
      exact hPR i s s' path h hf hp hO.here (star_at path hpre) (hPF i s path hf hp)
        (prop_facts path hf h hpre hc (hPA i s p s' ⟨path, h, hpre, hc⟩ hf hp))
  · by_cases hk : lastIs s (· == .key) = true
    · exact hFX i s p s' m ⟨path, h, hpre, hc⟩ hO hf hk
    · exact hFR i s s' path h hf hO.here (star_at path hpre) (hFS i s p s' ⟨path, h, hpre, hc⟩ hf) (by simpa using hk)

end L4YAML.Tests.Guards.OwedAliasRest
