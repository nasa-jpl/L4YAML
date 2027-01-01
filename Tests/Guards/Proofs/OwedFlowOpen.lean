/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.OwedStepSplit

/-!
# `flowExplicitOpen` across a step (item 895)

The projection `FlowEntry` reads at a `:` depends on the tokens only, and a step moves it by its arm:
kept, false, opened by a `?` at the entry's start, or read off the collection a bracket closes.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedHere
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf)
open L4YAML.Proofs.DirectiveRuns (vals toks)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Tests.Guards.PositionalStepProofs (unwind_toks pushSeq_toks scanDirective_toks)

/-- `flowExplicitOpen` of an entry's tokens, last first. -/
def openIn (i : String) (e : List PT) : Bool :=
  (e.getLast?.map fun k => k.val == .key && charAt i k.pos.offset == some '?').getD false && !e.any (·.val == .value)

/-- What each arm makes of `flowExplicitOpen`. -/
def openAfter (i : String) (s : ScannerState) : Arm → Bool
  | .seqStart | .mapStart | .flowEntry | .value => false
  | .seqEnd | .mapEnd => openIn i (entryToks (realToks s) 1)
  | .key => (entryToks (realToks s) 0).isEmpty || flowExplicitOpen i s
  | _ => flowExplicitOpen i s

/-- A token that is no bracket, no `,`, no key and no `:`. -/
def plainTok (t : PT) : Bool := match t.val with
  | .flowSequenceStart | .flowMappingStart | .flowSequenceEnd | .flowMappingEnd | .flowEntry | .key | .value => false
  | _ => true

lemma openIn_cons {i : String} {t : PT} {e : List PT} (ht : plainTok t = true) : openIn i (t :: e) = openIn i e := by
  have h1 : (t.val == .key) = false := by cases h : t.val <;> simp [plainTok, h] at ht ⊢ <;> rfl
  have h2 : (t.val == .value) = false := by cases h : t.val <;> simp [plainTok, h] at ht ⊢ <;> rfl
  cases e with
  | nil => simp [openIn, h1]
  | cons a e => simp [openIn, h2]

/-- Plain tokens on top of the real tokens keep the projection. -/
lemma open_plain {i : String} {r : List PT} : ∀ {l : List PT}, (∀ t ∈ l, plainTok t = true) →
    openIn i (entryToks (l ++ r) 0) = openIn i (entryToks r 0)
  | [], _ => rfl
  | t :: l, h => by
    have ht := h t (by simp)
    have : entryToks (t :: (l ++ r)) 0 = t :: entryToks (l ++ r) 0 := by
      cases hv : t.val <;> simp [plainTok, hv] at ht <;> simp [entryToks, hv]
    rw [List.cons_append, this, openIn_cons ht]; exact open_plain fun u hu => h u (by simp [hu])

lemma realToks_append {s s' : ScannerState} {l : List PT} (h : s'.tokens.toList = s.tokens.toList ++ l) :
    realToks s' = l.reverse.filter isReal ++ realToks s := by simp [realToks, h]

/-- An arm that appends plain tokens keeps `flowExplicitOpen`. -/
lemma open_append {i : String} {s s' : ScannerState} {l : List PT} (h : s'.tokens.toList = s.tokens.toList ++ l)
    (hl : ∀ t ∈ l, plainTok t = true) : flowExplicitOpen i s' = flowExplicitOpen i s := by
  show openIn i (entryToks (realToks s') 0) = openIn i (entryToks (realToks s) 0)
  rw [realToks_append h]
  exact open_plain fun t ht => hl t (by simpa using (List.mem_filter.1 ht).1)

/-- Preprocessing appends block ends and placeholders only. -/
lemma realToks_preprocess {s p : ScannerState} {c : Char} (h : scanNextToken_preprocess s = .ok (some (p, c))) :
    realToks p = realToks s := by
  obtain ⟨u, k, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have ht := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s k hsk
  have h1 : realToks u = realToks s := by
    rcases hu with rfl | rfl
    · simp [realToks, ht]
    · obtain ⟨E, h1, h2⟩ := unwind_toks k k.col
      rw [realToks_append (s := s) (l := E) (by rw [← ht]; exact h1), List.filter_eq_nil_iff.2, List.nil_append]
      intro t hm; rw [isReal, (h2 t (by simpa using hm)).1]; decide
  rw [← h1]
  rcases L4YAML.Proofs.StreamAccum.saveSimpleKey_cases u with ⟨e, -⟩ | ⟨e, -⟩ <;>
    simp [realToks, e, isReal]

lemma open_of_last {i : String} {s : ScannerState} {l : List YamlToken} {v : YamlToken} (h : vals s = l ++ [v])
    (hv : v = .flowSequenceStart ∨ v = .flowMappingStart ∨ v = .flowEntry ∨ v = .value) :
    flowExplicitOpen i s = false := by
  obtain ⟨l', r, ht, -, hr⟩ := List.map_eq_append_iff.1 h
  obtain ⟨t, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hr
  have hreal : isReal t = true := by rcases hv with h | h | h | h <;> rw [isReal, h] <;> decide
  have h : realToks s = t :: l'.reverse.filter isReal := by simp [realToks, ht, hreal]
  show openIn i (entryToks (realToks s) 0) = false
  rcases hv with hv | hv | hv | hv <;> simp [h, entryToks, hv, openIn]

lemma toks_ad (p : ScannerState) : (adOf p).tokens = p.tokens ∧ (adOf p).inFlow = p.inFlow ∧
    (adOf p).currentPos = p.currentPos := by unfold adOf; split <;> exact ⟨rfl, rfl, rfl⟩

/-- **A step moves `flowExplicitOpen` by its arm.**  A `?` outside flow is left out: `FlowEntry` is
read in flow only. -/
lemma flowExplicitOpen_step {i : String} {s p s' : ScannerState} {c : Char} {a : Arm} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') (hk : a = .key → p.inFlow = true) :
    flowExplicitOpen i s' = openAfter i s a := by
  have hr := realToks_preprocess hpre
  have hp : flowExplicitOpen i p = flowExplicitOpen i s := by simp only [flowExplicitOpen, hr]
  obtain ⟨had, haf, hac⟩ := toks_ad p
  have ends : ∀ t : PT, ∀ E : List PT, (∀ t ∈ E, t.val = .blockEnd ∧ t.pos.line = p.line) → plainTok t = true →
      ∀ u ∈ E ++ [t], plainTok u = true := by
    intro t E hE ht u hu
    rcases List.mem_append.1 hu with hu | hu
    · rw [plainTok, (hE u hu).1]
    · obtain rfl : u = t := by simpa using hu
      exact ht
  have content : ∀ {c}, scanNextToken_dispatchContent (adOf p) c = .ok s' → flowExplicitOpen i s' = flowExplicitOpen i s := by
    intro c h
    obtain ⟨t, ht, h⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node h
    rw [← hp]
    refine open_append (l := [⟨(adOf p).currentPos, t, (adOf p).currentPos⟩]) (by rw [h, had]; simp) ?_
    intro u hu; obtain rfl := List.mem_singleton.1 hu
    cases t <;> simp [YamlToken.isNodeBody, YamlToken.isNodeProperty] at ht <;> rfl
  have closer : ∀ v : YamlToken, (v = .flowSequenceEnd ∨ v = .flowMappingEnd) → ∀ x y,
      s'.tokens = p.tokens.push ⟨x, v, y⟩ → flowExplicitOpen i s' = openIn i (entryToks (realToks s) 1) := by
    intro v hv x y h
    show openIn i (entryToks (realToks s') 0) = _
    rw [realToks_append (s := p) (l := [⟨x, v, y⟩]) (by rw [h]; simp), hr]
    rcases hv with rfl | rfl <;> rfl
  cases a with
  | docStart =>
    obtain ⟨E, hE, hEl⟩ := unwind_toks p (-1)
    rw [ha.2.2]; refine (open_append (l := E ++ [⟨(unwindIndents p (-1)).currentPos, .documentStart, (unwindIndents p (-1)).currentPos⟩]) ?_ (ends _ E hEl rfl)).trans hp
    simp [scanDocumentStart, L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_tokens, ScannerState.emit, hE]; rfl
  | docEnd =>
    obtain ⟨E, hE, hEl⟩ := unwind_toks p (-1)
    exact (open_append (l := E ++ [_]) (by rw [L4YAML.Proofs.IndentReplay.scanDocumentEnd_tokens p s' ha, hE, List.append_assoc])
      (ends _ E hEl rfl)).trans hp
  | directive =>
    rcases scanDirective_toks ha with h | ⟨t, h, -, -⟩
    · exact (open_append (l := []) (by simp [h]) (by simp)).trans hp
    · refine (open_append (l := [t]) (by simp [h]) ?_).trans hp
      intro u hu; obtain rfl := List.mem_singleton.1 hu
      rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' ha).1 with hv | ⟨d, hv, hd⟩
      · have := congrArg List.length hv; simp [vals, toks, h] at this
      · have : u.val = d := by simpa [vals, toks, h] using hv
        rw [plainTok, this]; cases d <;> simp [L4YAML.Proofs.DirectiveRuns.isDirTok] at hd <;> rfl
  | seqStart => obtain ⟨l, h⟩ := arm_last ha rfl; exact open_of_last h (by simp)
  | mapStart => obtain ⟨l, h⟩ := arm_last ha rfl; exact open_of_last h (by simp)
  | flowEntry => obtain ⟨l, h⟩ := arm_last ha rfl; exact open_of_last h (by simp)
  | value => obtain ⟨l, h⟩ := arm_last ha rfl; exact open_of_last h (by simp)
  | seqEnd =>
    refine closer .flowSequenceEnd (.inl rfl) (adOf p).currentPos (adOf p).currentPos ?_
    rw [show s' = _ from ha, ← had]; simp [scanFlowSequenceEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit]
  | mapEnd =>
    refine closer .flowMappingEnd (.inr rfl) (adOf p).currentPos (adOf p).currentPos ?_
    rw [show s' = _ from ha, ← had]; simp [scanFlowMappingEnd, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit]
  | blockEntry =>
    have ht := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ ha.2
    have key : ∃ l : List PT, s'.tokens.toList = p.tokens.toList ++ l ∧ ∀ t ∈ l, plainTok t = true := by
      cases hnf : (adOf p).inFlow with
      | true => exact ⟨[⟨p.currentPos, .blockEntry, p.currentPos⟩], by simp [ht, hnf, ScannerState.emit, had, hac], by simp [plainTok]⟩
      | false =>
        obtain ⟨-, h | h⟩ := pushSeq_toks (adOf p) (adOf p).col
        · exact ⟨[⟨_, .blockEntry, _⟩], by rw [ht]; simp only [hnf, Bool.not_false, ↓reduceIte, ScannerState.emit, h, had]; simp; exact ⟨rfl, rfl⟩, by simp [plainTok]⟩
        · exact ⟨[⟨_, .blockSequenceStart, _⟩, ⟨_, .blockEntry, _⟩], by rw [ht]; simp only [hnf, Bool.not_false, ↓reduceIte, ScannerState.emit, h, had]; simp; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩, by simp [plainTok]⟩
    obtain ⟨l, h, hl⟩ := key
    exact (open_append h hl).trans hp
  | key =>
    have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ ha.2
    have hc : charAt i p.offset = some '?' := by
      obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
      obtain ⟨sq, hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
      have h1 := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hpre
      have h2 := surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)) hcq
      have h3 : charAt i p.offset = sq.chars.head? := by rw [← h2]; rfl
      rw [h3, ← L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcq, h1, ha.1]
    have ht' : s'.tokens.toList = p.tokens.toList ++ [⟨p.currentPos, .key, p.currentPos⟩] := by
      rw [ht]; simp [haf, hk rfl, ScannerState.emit, had, hac]
    show openIn i (entryToks (realToks s') 0) = _
    rw [realToks_append ht', hr]
    have e : entryToks (⟨p.currentPos, .key, p.currentPos⟩ :: realToks s) 0 =
      ⟨p.currentPos, .key, p.currentPos⟩ :: entryToks (realToks s) 0 := by simp [entryToks]
    simp only [List.reverse_singleton, List.filter_cons, isReal, List.filter_nil]
    simp only [show ((YamlToken.key != .placeholder && YamlToken.key != .blockEnd) = true) from by decide, ↓reduceIte,
      List.singleton_append, e, openAfter]
    show _ = (_ || openIn i (entryToks (realToks s) 0))
    cases entryToks (realToks s) 0 with
    | nil =>
      have : charAt i p.currentPos.offset = some '?' := hc
      simp [openIn, this]
    | cons x l => simp [openIn, show (YamlToken.key == .value) = false from rfl]
  | anchor => exact content ha.2
  | alias => exact content ha.2
  | tag => exact content ha.2
  | blockScalar => exact content ha.2
  | doubleQuoted => exact content ha.2
  | singleQuoted => exact content ha.2
  | plain => exact content ha.2.2

end L4YAML.Tests.Guards.OwedHere
