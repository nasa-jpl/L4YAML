module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFrameRetention

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.IndentStackMono
open L4YAML.Tests.Guards.TrailingAtStep
namespace L4YAML.Tests.Guards.GrammarMapFrameGuard
variable {tc : Bool}

/-- A map may start strictly to the right of the top, or resume its own
existing mapping frame. The kind matters when the width coincides. -/
def MapLanding (s : ScannerState) (col : Int) : Prop :=
  s.currentIndent<col ∨ ∃ e∈s.indents, e.column=col ∧ e.isSequence=false

lemma MonoArr.lt_at {a : Array IndentEntry} (h : MonoArr a) {j : Nat} (hj : j<a.size)
    {i : Nat} (hi : i<a.size) (hij : i<j) : a[i].column<a[j].column := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  exact Int.lt_of_le_of_lt (h.le_last k (by omega) i hi (by omega)) (h k hj)

lemma same_width_same_kind {s : ScannerState} (hm : Mono s) {e f : IndentEntry}
    (he : e∈s.indents) (hf : f∈s.indents) (hc : e.column=f.column) : e=f := by
  rw [Array.mem_iff_getElem] at he hf
  obtain ⟨i,hi,rfl⟩ := he
  obtain ⟨j,hj,rfl⟩ := hf
  rcases Nat.lt_trichotomy i j with h|rfl|h
  · have := MonoArr.lt_at hm hj hi h; omega
  · rfl
  · have := MonoArr.lt_at hm hi hj h; omega

lemma top_is_map_at {s : ScannerState} {col : Int} {top : IndentEntry}
    (hm : Mono s) (h : MapLanding s col) (ht : s.indents.back?=some top)
    (hc : top.column=col) : top.isSequence=false := by
  have htop : top∈s.indents := by
    rw [Array.back?_eq_getElem?] at ht
    exact Array.mem_iff_getElem.mpr ⟨_,(Array.getElem?_eq_some_iff.mp ht).1,(Array.getElem?_eq_some_iff.mp ht).2⟩
  have hci : s.currentIndent=top.column := by simp [ScannerState.currentIndent,ht]
  rcases h with hlt|⟨e,he,hcol,hkind⟩
  · omega
  · have heq := same_width_same_kind hm he htop (hcol.trans hc.symm)
    exact heq ▸ hkind

lemma at_sequence_indent_false {s : ScannerState} (hm : Mono s) (h : MapLanding s (s.col:Int)) :
    atSequenceIndent s=false := by
  unfold atSequenceIndent
  split
  · rename_i top ht
    by_cases he : (s.col:Int)=top.column
    · simp [he,top_is_map_at hm h ht he.symm]
    · simp [he]
  · rfl

lemma saved_seq_clear {s : ScannerState} (hm : Mono s) (h : MapLanding s (s.simpleKey.pos.col:Int)) :
    ∀ top, s.indents.back?=some top →
      (top.isSequence && (s.simpleKey.pos.col:Int)==top.column)=false := by
  intro top ht
  by_cases he : (s.simpleKey.pos.col:Int)=top.column
  · simp [he,top_is_map_at hm h ht he.symm]
  · simp [he]

lemma key_validate_safe {s : ScannerState} (h : atSequenceIndent s=false) :
    Ok tc (scanKeyValidate s) := by
  unfold scanKeyValidate
  simp [h]
  repeat' first | split | exact ok_ok _ | apply ok_err; exact True.intro

lemma value_validate_safe {s : ScannerState}
    (h : s.inFlow=false → s.simpleKey.possible=true →
      ∀ top, s.indents.back?=some top → (top.isSequence && (s.simpleKey.pos.col:Int)==top.column)=false)
    (h' : s.inFlow=false → atSequenceIndent s=false) : Ok tc (scanValueValidate s) := by
  unfold scanValueValidate
  trokw
  · exfalso
    have hcond : (!s.simpleKey.possible && !s.inFlow)=true := by assumption
    have hflow : s.inFlow=false := by simp at hcond; exact hcond.2
    have hh := h' hflow
    have he : atSequenceIndent s=true := by assumption
    rw [hh] at he
    contradiction
  · exfalso
    have hcond : (s.simpleKey.possible && !s.inFlow)=true := by assumption
    simp at hcond
    rename_i top htop hseq
    have hh := h hcond.2 hcond.1 top htop
    rw [hh] at hseq
    contradiction

lemma key_scan_safe {s : ScannerState}
    (h : s.inFlow=false → atSequenceIndent s=false) : Ok tc (scanKey s) := by
  unfold scanKey
  trokw
  all_goals apply key_validate_safe
  all_goals apply h
  all_goals simp_all

lemma value_scan_safe {s : ScannerState}
    (h : s.inFlow=false → s.simpleKey.possible=true →
      ∀ top, s.indents.back?=some top → (top.isSequence && (s.simpleKey.pos.col:Int)==top.column)=false)
    (h' : s.inFlow=false → atSequenceIndent s=false) : Ok tc (scanValue s) := by
  unfold scanValue
  trokw
  apply value_validate_safe
  · unfold scanValueClearKey
    split <;> try exact h
    split <;> try (intro _ hposs; cases hposs)
    split <;> try (intro _ hposs; cases hposs)
    exact h
  · unfold scanValueClearKey
    split <;> try exact h'
    split <;> try exact h'
    split <;> exact h'

lemma block_dispatch_safe {s : ScannerState} {c : Char}
    (h : c='?' ∨ c=':' → s.inFlow=false → atSequenceIndent s=false)
    (hkey : c=':' → s.inFlow=false → s.simpleKey.possible=true →
      ∀ top, s.indents.back?=some top → (top.isSequence && (s.simpleKey.pos.col:Int)==top.column)=false) :
    Ok tc (scanNextToken_dispatchBlockIndicators s c) := by
  unfold scanNextToken_dispatchBlockIndicators
  trokw
  · apply key_scan_safe
    intro hf
    have hsel : (c == '?' && isKeyCandidate s && flowKeyPredecessorOk s && flowKeyFollowerOk s)=true := by assumption
    simp at hsel
    exact h (.inl hsel.1.1.1) hf
  · apply value_scan_safe
    · intro hf hposs top ht
      have hsel : (c == ':' && isValueCandidate s)=true := by assumption
      simp at hsel
      exact hkey hsel.1 hf hposs top ht
    · intro hf
      have hsel : (c == ':' && isValueCandidate s)=true := by assumption
      simp at hsel
      exact h (.inr hsel.1) hf

/-- The mapping opener's successful native dispatch establishes a real
mapping frame at the selected source column. -/
lemma scanKey_opens_map {s t : ScannerState} (hf : s.inFlow=false)
    (hd : scanKey s=.ok t) (hm : Mono s) (hl : MapLanding s (s.col:Int)) :
    {column := (s.col:Int), isSequence := false} ∈ t.indents := by
  rw [L4YAML.Proofs.PreprocessIndentStable.scanKey_indents hf hd]
  rcases hl with hgt | ⟨e,he,hcol,hkind⟩
  · unfold pushMappingIndent
    rw [if_pos hgt]
    exact Array.mem_push.mpr (.inr rfl)
  · have h : e = {column := (s.col:Int), isSequence := false} := by
      cases e; simp_all
    rw [←h]
    exact GrammarFrameRetention.mapping_push_keeps he


end L4YAML.Tests.Guards.GrammarMapFrameGuard
