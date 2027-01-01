module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyFollower
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyHistory
public import L4YAML.Proofs.GrammarEquivalence.FlowPropertyTransport

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.GrammarPropertyHistory
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.PositionalStepFacts
namespace L4YAML.Tests.Guards.GrammarPropertyRunReceipt

lemma last_value_position (ts : Array PT) :
    lastRealTokenVal? ts=(lastRealToken? ts).map (·.val) := by
  unfold lastRealTokenVal? lastRealToken?
  split
  · dsimp only []
    split
    · split <;> simp_all
    · simp
  · rfl

lemma penult_value_position (ts : Array PT) :
    penultRealTokenVal? ts=(penultRealToken? ts).map (·.val) := by
  unfold penultRealTokenVal? penultRealToken?
  split <;> simp [last_value_position]

/-- Actual scanner's last-real read has an exact token index and is
not a placeholder. The preceding index used by the cardinality gate
is independently retained instead of assuming a bounded lookback. -/
def LastReceipt (s : ScannerState) (t : PT) : Prop :=
  lastRealToken? s.tokens=some t ∧ t.val≠.placeholder

lemma LastReceipt.index {s : ScannerState} {t : PT} (h : LastReceipt s t) :
    ∃ j, s.tokens[j]?=some t ∧ prevRealIdx? s.tokens s.tokens.size=some j := by
  obtain ⟨j,hj,hgap⟩ := last_real_slot_with_gap h.1
  have hjlt : j<s.tokens.size := (Array.getElem?_eq_some_iff.mp hj).1
  have hval : s.tokens[j]! = t := by rw [getElem!_pos s.tokens j hjlt]; exact (Array.getElem?_eq_some_iff.mp hj).2
  exact ⟨j,hj,prev_of_gap ⟨hjlt,hgap⟩ (by rw [hval]; exact h.2)⟩

/-- A non-property barrier, or a different physical line outside flow,
eliminates all four actual backwards-looking property guards. -/
lemma no_active_property {s : ScannerState} {t : PT} (h : LastReceipt s t)
    (hn : t.val.isNodeProperty=false ∨ (s.inFlow=false ∧ t.pos.line≠s.line)) :
    propertyRunHasAnchor s=false ∧ propertyRunHasTag s=false ∧
    propertyRunFull s=false ∧ lastTokenIsNodeProperty s=false := by
  obtain ⟨j,hj,hprev⟩ := h.index
  have hjlt : j<s.tokens.size := (Array.getElem?_eq_some_iff.mp hj).1
  have hval : s.tokens[j]! = t := by rw [getElem!_pos s.tokens j hjlt]; exact (Array.getElem?_eq_some_iff.mp hj).2
  have hlast := last_value_position s.tokens
  rw [h.1] at hlast
  rcases hn with hnp|⟨hf,hl⟩
  · simp [propertyRunHasAnchor,propertyRunHasTag,propertyRunFull,lastTokenIsNodeProperty,
      trailingPropertyRun,trailingPropertyRunOnLine,lastTokenIsNodePropertyOnLine,hlast,h.1,hprev,hval,hnp]
  · have hnline : (t.pos.line==s.line)=false := beq_eq_false_iff_ne.mpr hl
    simp [propertyRunHasAnchor,propertyRunHasTag,propertyRunFull,lastTokenIsNodeProperty,
      trailingPropertyRunOnLine,lastTokenIsNodePropertyOnLine,h.1,hprev,hval,hf,hnline]
    cases t.val.isNodeProperty <;> cases prevRealIdx? s.tokens j <;> simp [hf,hnline]

/-- The exact second-real token is an older-line property or a genuine
non-property barrier. A source node may therefore contain one further
property of the other kind, without reaching the cardinality guard. -/
def PenultimateClear (s : ScannerState) (j : Nat) : Prop :=
  prevRealIdx? s.tokens j=none ∨
  ∃ k u, prevRealIdx? s.tokens j=some k ∧ s.tokens[k]?=some u ∧
    (u.val.isNodeProperty=false ∨ (s.inFlow=false ∧ u.pos.line≠s.line))

lemma full_guard_clear {s : ScannerState} {t : PT} {j : Nat}
    (h : s.tokens[j]?=some t) (hprev : prevRealIdx? s.tokens s.tokens.size=some j)
    (hp : PenultimateClear s j) : propertyRunFull s=false := by
  have hjlt : j<s.tokens.size := (Array.getElem?_eq_some_iff.mp h).1
  have hval : s.tokens[j]! = t := by rw [getElem!_pos s.tokens j hjlt]; exact (Array.getElem?_eq_some_iff.mp h).2
  unfold propertyRunFull
  simp only [hprev]
  rw [hval]
  rcases hp with hn|⟨k,u,hk,hu,hclear⟩
  · simp [hn]
  · have hklt : k<s.tokens.size := (Array.getElem?_eq_some_iff.mp hu).1
    have hval2 : s.tokens[k]! = u := by rw [getElem!_pos s.tokens k hklt]; exact (Array.getElem?_eq_some_iff.mp hu).2
    rcases hclear with hnp|⟨hf,hl⟩
    · simp [hk,hval2,hnp]
    · by_cases ht : t.pos.line=s.line
      · have he : (u.pos.line==t.pos.line)=false := by rw [ht]; exact beq_eq_false_iff_ne.mpr hl
        simp [hk,hval2,hf,he]
      · have he : (t.pos.line==s.line)=false := beq_eq_false_iff_ne.mpr ht
        simp [hk,hval2,hf,he]

end L4YAML.Tests.Guards.GrammarPropertyRunReceipt
