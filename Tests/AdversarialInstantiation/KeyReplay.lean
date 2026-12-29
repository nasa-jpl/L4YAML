module

public import Tests.AdversarialInstantiation.KeyReplayRows
public import Tests.AdversarialInstantiation.StepsPrefix

/-! Item 1026: the candidate, stated and NOT proved, and what follows from it.  `Along` and `AtLanding` are `Prop`s
this file takes as hypotheses; no lemma here concludes either. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1026
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open Tests.AdversarialInstantiation.P1026R (keyOf KeyReplay)

/-- **Candidate, first of the pair**: at every state of a scan the saved key is the fold of the tokens. -/
def Along : Prop := ∀ (input : String) (s : ScannerState), ScanPrefix input s → KeyReplay s

/-- **Candidate, second of the pair**: so it is at the preprocessed state behind one, where the dispatchers read it. -/
def AtLanding : Prop := ∀ (input : String) (s p : ScannerState) (c : Char), ScanPrefix input s →
  scanNextToken_preprocess s = .ok (some (p, c)) → KeyReplay p

/-- The candidate as a function of the tokens with positions: two states of two scans with the same tokens have
the same `possible` and the same `pos`. -/
lemma same_of_tokens (h : Along) {i j : String} {s t : ScannerState} (hs : ScanPrefix i s) (ht : ScanPrefix j t)
    (e : s.tokens = t.tokens) : s.simpleKey.possible = t.simpleKey.possible ∧ s.simpleKey.pos = t.simpleKey.pos := by
  obtain ⟨a, b⟩ := h i s hs
  obtain ⟨c, d⟩ := h j t ht
  exact ⟨by rw [a, c, e], by rw [b, d, e]⟩

/-- The candidate on the sweeps' states, through item 1020's tie. -/
lemma along_steps (h : Along) (i : String) :
    (∀ p ∈ (P930.steps i).1, KeyReplay p.1) ∧ KeyReplay (P930.steps i).2 :=
  ⟨fun p hp => h i p.1 ((P1020.steps_prefix i).1 p hp).1, h i _ (P1020.steps_prefix i).2⟩

/-- What a save leaves, off the candidate's conclusion and ONE more fact of the tokens: the fold is the cursor. -/
lemma saved_of_replay {p : ScannerState} (h : KeyReplay p) (ht : keyOf p.tokens = some p.currentPos) :
    p.simpleKey.possible = true ∧ p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.col = p.col ∧
      p.simpleKey.pos.offset = p.offset := by
  obtain ⟨a, b⟩ := h
  rw [ht] at a b
  exact ⟨a, by rw [b]; rfl, by rw [b]; rfl, by rw [b]; rfl⟩

/-- (c), the skeleton's `example` and what item 1017's piece 4 reads of the key (`preprocess_saved_key_post`,
`preprocess_saved_key_offset_post`): from the candidate, a scan in front of `s`, and the fact of the tokens. -/
lemma saved_of_candidate (h : AtLanding) {input : String} {s p : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ht : keyOf p.tokens = some p.currentPos) :
    p.simpleKey.possible = true ∧ p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.col = p.col ∧
      p.simpleKey.pos.offset = p.offset :=
  saved_of_replay (h input s p c path hpre) ht

/-- (c), `KeySavedE`'s scanner half, `keyOk s' = true ∧ s'.simpleKey.pos.col = col`: the candidate rewrites it to the
tokens and the cursor's line, and decides neither conjunct. -/
lemma keySaved_iff {s : ScannerState} (h : KeyReplay s) (col : Nat) :
    ((s.simpleKey.possible && s.simpleKey.pos.line == s.line) = true ∧ s.simpleKey.pos.col = col) ↔
      (((keyOf s.tokens).isSome && ((keyOf s.tokens).getD default).line == s.line) = true ∧
        ((keyOf s.tokens).getD default).col = col) := by
  rw [h.1, h.2]

end Tests.AdversarialInstantiation.P1026
