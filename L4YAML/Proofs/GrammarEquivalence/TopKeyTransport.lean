module
public import L4YAML.Proofs.GrammarEquivalence.TopDepthBasis
public import L4YAML.Proofs.Scanner.FlowSync

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.TopDepthBasis
namespace L4YAML.Tests.Guards.TopKeyTransport

/-- Only depth zero is needed for block births. Keep the key at this depth
whether active or suspended under a flow collection. -/
def KeyAtZero (ts : Array (Positioned YamlToken)) (k : SimpleKeyState) : Prop :=
  k.possible = true → k.tokenIndex ≤ ts.size ∧ flowNesting ts k.tokenIndex = 0

structure TopKeys (s : ScannerState) : Prop where
  active : s.flowLevel = 0 → KeyAtZero s.tokens s.simpleKey
  parked : 0 < s.simpleKeyStack.size → KeyAtZero s.tokens s.simpleKeyStack[0]!

lemma KeyAtZero.keep {a b : Array (Positioned YamlToken)} {k : SimpleKeyState} (h : KeyAtZero a k)
    (he : DepthKept a b) : KeyAtZero b k := by
  intro hp
  have hz := h hp
  have hsz : a.size ≤ b.size := by obtain ⟨h,_⟩ := he; exact h
  exact ⟨by omega, (depth_kept he _ hz.1).trans hz.2⟩

lemma KeyAtZero.trans {a b : Array (Positioned YamlToken)} {k l : SimpleKeyState} (h : KeyAtZero a k)
    (he : DepthKept a b) (hk : l.possible = true → k.possible = true ∧ l.tokenIndex = k.tokenIndex) :
    KeyAtZero b l := by
  intro hp
  obtain ⟨hp',hi⟩ := hk hp
  have hz := h.keep he hp'
  rwa [hi]

/-- The three possible stack movements, separated from prefix edits. -/
def KeyMove (p q : ScannerState) : Prop :=
  (q.simpleKeyStack = p.simpleKeyStack ∧ KeyTrans p q) ∨
  (q.simpleKeyStack = p.simpleKeyStack.push p.simpleKey ∧ q.simpleKey.possible = false) ∨
  (q.simpleKeyStack = p.simpleKeyStack.pop ∧ q.simpleKey = p.simpleKeyStack.back?.getD {})

lemma stack_size_eq_level {s : ScannerState} (h : FlowSync s) :
    s.simpleKeyStack.size = s.flowLevel := h.2.trans h.1.symm

lemma keys_transfer {p q : ScannerState} (hp : TopKeys p) (hd : DepthKept p.tokens q.tokens)
    (hs : FlowSync p) (hq : FlowSync q) (hm : KeyMove p q) : TopKeys q := by
  have hsp := stack_size_eq_level hs
  have hsq := stack_size_eq_level hq
  rcases hm with ⟨hst,hk⟩ | ⟨hst,hk⟩ | ⟨hst,hk⟩
  · have hl : q.flowLevel = p.flowLevel := by rw [←hsq, ←hsp, hst]
    refine ⟨fun hz => ?_,fun hz => ?_⟩
    · exact (hp.active (hl ▸ hz)).trans hd hk
    · rw [hst] at hz ⊢
      exact (hp.parked hz).keep hd
  · refine ⟨?_, fun hz => ?_⟩
    · intro _ h; rw [hk] at h; cases h
    · by_cases he : 0 < p.simpleKeyStack.size
      · have hh : q.simpleKeyStack[0]! = p.simpleKeyStack[0]! := by
          rw [hst]
          rw [getElem!_pos (p.simpleKeyStack.push p.simpleKey) 0 (by simp), getElem!_pos p.simpleKeyStack 0 he]
          simp [Array.getElem_push,he]
        rw [hh]
        exact (hp.parked he).keep hd
      · have hp0 : p.flowLevel = 0 := by omega
        have hh : q.simpleKeyStack[0]! = p.simpleKey := by
          rw [hst]
          rw [getElem!_pos (p.simpleKeyStack.push p.simpleKey) 0 (by simp)]
          simp [Array.getElem_push, he]
        rw [hh]
        exact (hp.active hp0).keep hd
  · refine ⟨fun hz => ?_, fun hz => ?_⟩
    · rw [hk]
      by_cases he : 0 < p.simpleKeyStack.size
      · have hsize : p.simpleKeyStack.size = 1 := by
          rw [hst, Array.size_pop, hz] at hsq
          omega
        have hh : p.simpleKeyStack.back?.getD {} = p.simpleKeyStack[0]! := by
          unfold Array.back?
          rw [hsize]
          simp
          rw [getElem!_pos p.simpleKeyStack 0 he]
          simp [Array.getElem?_eq_getElem he]
        rw [hh]
        exact (hp.parked he).keep hd
      · have h0 : p.simpleKeyStack.size = 0 := by omega
        have hempty := Array.eq_empty_of_size_eq_zero h0
        simp [hempty, KeyAtZero]
    · have he : 0 < p.simpleKeyStack.size := by rw [hst, Array.size_pop] at hz; omega
      have hh : q.simpleKeyStack[0]! = p.simpleKeyStack[0]! := by
        rw [getElem!_pos q.simpleKeyStack 0 hz, getElem!_pos p.simpleKeyStack 0 he]
        simp [hst]
      rw [hh]
      exact (hp.parked he).keep hd

end L4YAML.Tests.Guards.TopKeyTransport
