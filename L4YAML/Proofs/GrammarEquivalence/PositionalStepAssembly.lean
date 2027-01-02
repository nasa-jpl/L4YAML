/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepWalk

/-!
# The positional step facts at every dispatcher, assembled (item 860)

`Disp` for the directive, the two document markers, the block indicators and the content dispatch; the saved
keys' slots (`KeysOK`) along a scan prefix; `stepFacts`, which is `PositionalStepFacts.StepFacts`.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.PositionalStepProofs

open L4YAML L4YAML.Scanner L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Surface
open L4YAML.Proofs.PropsRunLineCoupling (lastRealToken_push)
open L4YAML.Proofs.CouplingBridge (ScannerSurfCorr)

/-! ## §1 The directive and the two markers -/

/-- The dispatch contract does not read the two fields the directive gate lowers. -/
lemma disp_ad {p s' : ScannerState} (h : Disp (adOf p) s') : Disp p s' := by
  unfold adOf at h
  split at h
  · exact ⟨h.size, h.old, h.new, h.keys, h.kind⟩
  · exact h

/-- A directive appends nothing or one token at the cursor, no marker and no block start. -/
lemma scanDirective_toks {s s' : ScannerState} (h : scanDirective s = .ok s') :
    s'.tokens = s.tokens ∨ ∃ t : PT, s'.tokens = s.tokens.push t ∧ t.pos = s.currentPos ∧
      t.val ≠ .documentStart ∧ t.val ≠ .blockSequenceStart ∧ t.val ≠ .blockMappingStart := by
  unfold scanDirective at h
  split at h
  · contradiction
  · simp only [] at h
    split at h
    · split at h
      · rename_i s_inner h_inner
        have h_eq := Except.ok.inj h; subst h_eq
        simp only [skipToEndOfLine_preserves_tokens]
        unfold scanYamlDirective at h_inner
        simp only [bind, Except.bind] at h_inner
        split at h_inner <;> try contradiction
        repeat (any_goals (split at h_inner))
        all_goals (try contradiction)
        all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
        all_goals
          right
          simp only [ScannerState.emitAt, skipWhitespace_preserves_tokens,
            collectVersionMinorLoop_preserves_tokens, collectVersionMajorLoop_preserves_tokens,
            collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens]
          exact ⟨_, rfl, rfl, by simp⟩
      · contradiction
    · split at h
      · split at h
        · rename_i s_inner h_inner
          have h_eq := Except.ok.inj h; subst h_eq
          simp only [skipToEndOfLine_preserves_tokens]
          unfold scanTagDirective at h_inner
          dsimp only [] at h_inner
          simp only [bind, Except.bind] at h_inner
          split at h_inner
          · contradiction
          split at h_inner
          · contradiction
          split at h_inner <;> try (split at h_inner <;> try contradiction)
          all_goals (try contradiction)
          all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
          all_goals
            right
            simp only [ScannerState.emitAt, collectTagPrefixLoop_preserves_tokens,
              skipWhitespace_preserves_tokens, collectTagHandleDirectiveLoop_preserves_tokens,
              collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens]
            exact ⟨_, rfl, rfl, by simp⟩
        · contradiction
      · simp only [Except.ok.injEq] at h; subst h
        left
        simp [skipToEndOfLine_preserves_tokens, skipWhitespace_preserves_tokens,
          collectDirectiveNameLoop_preserves_tokens, advance_preserves_tokens]

/-- The dispatch contract at a directive. -/
lemma disp_directive {p s' : ScannerState} (h : scanDirective p = .ok s') : Disp p s' := by
  have hkeys : KeySub p s' := keySub_of (scanDirective_preserves_simpleKeyStack p s' h)
    (fun hp => by rw [scanDirective_preserves_simpleKey p s' h] at hp ⊢; exact ⟨hp, rfl, rfl⟩)
  have hdsl := scanDirective_preserves_docStartLine p s' h
  rcases scanDirective_toks h with ht | ⟨t, ht, hpos, hv⟩
  · exact disp_append (N := []) (by simp [ht]) (by simp) hkeys hdsl
  · exact disp_push ht (by rw [hpos]; rfl) hv hkeys hdsl

/-- The dispatch contract at a `...`. -/
lemma disp_docEnd {p s' : ScannerState} (h : scanDocumentEnd p = .ok s') : Disp p s' := by
  have hkeys : KeySub p s' := keySub_of (scanDocumentEnd_preserves_simpleKeyStack p s' h)
    (fun hp => by rw [L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKey_false h] at hp; cases hp)
  obtain ⟨E, hE, hEl⟩ := unwind_toks p (-1)
  have ht := L4YAML.Proofs.ScannerPlainScalarValid.scanDocumentEnd_tokens_eq p s' h
  refine disp_append (N := E ++ [⟨(unwindIndents p (-1)).currentPos, .documentEnd,
    (unwindIndents p (-1)).currentPos⟩]) ?_ ?_ hkeys (scanDocumentEnd_preserves_docStartLine p s' h)
  · rw [ht]; simp [ScannerState.emit, hE]; rfl
  · intro t ht'
    rcases List.mem_append.1 ht' with ht' | ht'
    · exact ⟨(hEl t ht').2, by simp [(hEl t ht').1]⟩
    · obtain rfl : t = _ := by simpa using ht'
      exact ⟨unwindIndents_preserves_line p (-1), by simp⟩

/-- The dispatch contract at a `---` that stays on its line, outside flow. -/
lemma disp_docStart {p : ScannerState} (hline : (scanDocumentStart p).line = p.line)
    (hst : p.simpleKeyStack = #[]) : Disp p (scanDocumentStart p) := by
  obtain ⟨E, hE, hEl⟩ := unwind_toks p (-1)
  have ht : (scanDocumentStart p).tokens.toList = p.tokens.toList ++ (E ++ [⟨(unwindIndents p (-1)).currentPos,
      .documentStart, (unwindIndents p (-1)).currentPos⟩]) := by
    unfold scanDocumentStart
    simp [advanceN_preserves_tokens, ScannerState.emit, hE]; rfl
  have hold : ∀ j, j < p.tokens.size → (scanDocumentStart p).tokens[j]? = p.tokens[j]? := by
    intro j hj
    rw [get_of_toList ht, List.getElem?_append_left (by simpa using hj), Array.getElem?_toList]
  have hsz : (scanDocumentStart p).tokens.size = p.tokens.size + E.length + 1 := by
    have := congrArg List.length ht; simpa [Nat.add_assoc] using this
  have hf := L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p
  have hlive : liveKeys (scanDocumentStart p) = [] := by
    simp [liveKeys, hf.2.2.2.1, hf.2.2.2.2, hst]
  have hnew : ∀ j, p.tokens.size ≤ j → (scanDocumentStart p).tokens[j]? =
      (E ++ [(⟨(unwindIndents p (-1)).currentPos, .documentStart,
        (unwindIndents p (-1)).currentPos⟩ : PT)])[j - p.tokens.size]? := by
    intro j hj
    rw [get_of_toList ht, List.getElem?_append_right (by simpa using hj)]; simp
  refine ⟨by omega, fun j hj => .inl (hold j hj), ?_, ?_, .inl ⟨hold, p.tokens.size + E.length, hsz, by omega, ?_, ?_, ?_, hlive⟩⟩
  · intro j t hj h
    rw [hnew j hj] at h
    rcases List.mem_append.1 (List.mem_of_getElem? h) with h | h
    · exact (hEl t h).2
    · obtain rfl : t = _ := by simpa using h
      exact unwindIndents_preserves_line p (-1)
  · intro k hk; rw [hlive] at hk; cases hk
  · simp only [valAt]
    rw [hnew _ (by omega), List.getElem?_append_right (by omega)]; simp
  · intro j h1 h2
    simp only [valAt]
    rw [hnew j h1, List.getElem?_append_left (by omega)]
    obtain ⟨t, ht'⟩ : ∃ t, E[j - p.tokens.size]? = some t := ⟨E[j - p.tokens.size]'(by omega), by simp⟩
    rw [ht']; simp [(hEl t (List.mem_of_getElem? ht')).1]
  · rw [L4YAML.Proofs.StreamAccum.scanDocumentStart_docStartLine, hline]

/-- A `---` leaves the scanner on its line. -/
lemma docStart_line {p : ScannerState} {sp : SurfPos} (hcorr : ScannerSurfCorr p sp)
    (hat : atDocumentStart p = true) (hnic : p.needIndentCheck = false) :
    (scanDocumentStart p).line = p.line := by
  obtain ⟨rest, hchars, hcol⟩ := L4YAML.Proofs.CouplingBridge.atDocumentStart_chars p sp hcorr hat
  obtain ⟨-, -, t, ht, -, hl⟩ :=
    L4YAML.Proofs.StreamAccum.scanDocumentStart_park_facts p sp hcorr rest hchars hcol hnic
  have he : (scanDocumentStart p).tokens = (unwindIndents p (-1)).tokens.push
      ⟨(unwindIndents p (-1)).currentPos, .documentStart, (unwindIndents p (-1)).currentPos⟩ := by
    unfold scanDocumentStart
    simp [advanceN_preserves_tokens, ScannerState.emit]; rfl
  rw [he, lastRealToken_push (by simp)] at ht
  obtain rfl := Option.some.inj ht
  rw [← hl]; exact unwindIndents_preserves_line p (-1)

/-! ## §2 The block indicators -/

/-- The dispatch contract when at most one block start and then one other token are appended, all at the
cursor's line: the block start is the first appended and stands under `Bms`. -/
lemma disp_block {p s' : ScannerState} {B : List PT} {t : PT}
    (ht : s'.tokens.toList = p.tokens.toList ++ (B ++ [t]))
    (hB : B = [] ∨ ∃ b, B = [b] ∧ b.pos.line = p.line ∧ b.val ≠ .documentStart ∧ Bms p s' ∧
      (lastTokenIsNodePropertyOnLine p.tokens p.line = false ∨ p.simpleKey.possible = false))
    (hl : t.pos.line = p.line)
    (hv : t.val ≠ .documentStart ∧ t.val ≠ .blockSequenceStart ∧ t.val ≠ .blockMappingStart)
    (hkeys : KeySub p s') (hdsl : s'.docStartLine = p.docStartLine) : Disp p s' := by
  rcases hB with rfl | ⟨b, rfl, hbl, hbv, hbms, hprop⟩
  · exact disp_append (N := [t]) (by simpa using ht) (by simpa using ⟨hl, hv⟩) hkeys hdsl
  have hold : ∀ j, j < p.tokens.size → s'.tokens[j]? = p.tokens[j]? := by
    intro j hj
    rw [get_of_toList ht, List.getElem?_append_left (by simpa using hj), Array.getElem?_toList]
  have hnew : ∀ j, p.tokens.size ≤ j → s'.tokens[j]? = [b, t][j - p.tokens.size]? := by
    intro j hj
    rw [get_of_toList ht, List.getElem?_append_right (by simpa using hj)]; simp
  have hcase : ∀ j u, p.tokens.size ≤ j → s'.tokens[j]? = some u →
      (j = p.tokens.size ∧ u = b) ∨ u = t := by
    intro j u hj h
    rw [hnew j hj] at h
    rcases Nat.lt_or_ge (j - p.tokens.size) 1 with h1 | h1
    · left; have : j - p.tokens.size = 0 := by omega
      rw [this] at h; simp at h; exact ⟨by omega, h.symm⟩
    · right
      obtain ⟨k, hk⟩ : ∃ k, j - p.tokens.size = k + 1 := ⟨j - p.tokens.size - 1, by omega⟩
      rw [hk] at h
      cases k with
      | zero => simpa using h.symm
      | succ k => simp at h
  refine ⟨?_, fun j hj => .inl (hold j hj), ?_, hkeys, .inr ⟨hdsl, ?_, ?_⟩⟩
  · have := congrArg List.length ht; simp at this; omega
  · intro j u hj h
    rcases hcase j u hj h with ⟨-, rfl⟩ | rfl
    · exact hbl
    · exact hl
  · intro j hj h
    simp only [valAt, Option.map_eq_some_iff] at h
    obtain ⟨u, h1, h2⟩ := h
    rcases hcase j u hj h1 with ⟨-, rfl⟩ | rfl
    · exact hbv h2
    · exact hv.1 h2
  · intro j hj h
    have : j = p.tokens.size := by
      rcases h with h | h <;> simp only [valAt, Option.map_eq_some_iff] at h <;>
        obtain ⟨u, h1, h2⟩ := h <;> rcases hcase j u hj h1 with ⟨e, -⟩ | rfl
      · exact e
      · exact absurd h2 hv.2.1
      · exact e
      · exact absurd h2 hv.2.2
    exact ⟨this, hbms, hold, hprop⟩

/-- What a block push appends: nothing, or one block start at the cursor. -/
lemma pushSeq_toks (s : ScannerState) (col : Int) :
    (pushSequenceIndent s col).currentPos = s.currentPos ∧
    ((pushSequenceIndent s col).tokens = s.tokens ∨
      (pushSequenceIndent s col).tokens = s.tokens.push ⟨s.currentPos, .blockSequenceStart, s.currentPos⟩) := by
  unfold pushSequenceIndent
  split
  · exact ⟨rfl, .inr rfl⟩
  · exact ⟨rfl, .inl rfl⟩

lemma pushMap_toks (s : ScannerState) (col : Int) :
    (pushMappingIndent s col).currentPos = s.currentPos ∧
    ((pushMappingIndent s col).tokens = s.tokens ∨
      (pushMappingIndent s col).tokens = s.tokens.push ⟨s.currentPos, .blockMappingStart, s.currentPos⟩) := by
  unfold pushMappingIndent
  split
  · exact ⟨rfl, .inr rfl⟩
  · exact ⟨rfl, .inl rfl⟩

/-- A `-` outside flow stands behind no property of its line and off the marker's line. -/
lemma scanBlockEntry_guard {s s' : ScannerState} (h : scanBlockEntry s = .ok s') (hnf : s.inFlow = false) :
    lastTokenIsNodePropertyOnLine s.tokens s.line = false ∧ s.markerOnLine = false := by
  unfold scanBlockEntry at h
  simp only [bind, Except.bind, hnf] at h
  repeat' split at h
  all_goals first
    | contradiction
    | simp_all

/-- A `?` outside flow stands behind no property of its line and off the marker's line. -/
lemma scanKey_guard {s s' : ScannerState} (h : scanKey s = .ok s') (hnf : s.inFlow = false) :
    lastTokenIsNodePropertyOnLine s.tokens s.line = false ∧ s.markerOnLine = false := by
  have hv : ∀ u, scanKeyValidate s = .ok u →
      lastTokenIsNodePropertyOnLine s.tokens s.line = false ∧ s.markerOnLine = false := by
    intro u hu
    unfold scanKeyValidate at hu
    simp only [bind, Except.bind, pure, Except.pure] at hu
    repeat' split at hu
    all_goals first
      | contradiction
      | simp_all
  unfold scanKey at h
  simp only [bind, Except.bind, hnf] at h
  cases hu : scanKeyValidate s with
  | error e => simp [hu] at h
  | ok u => exact hv u hu

/-- The dispatch contract at a `-`. -/
lemma disp_blockEntry {p s' : ScannerState} (hpk : p.peek? = some '-') (h : scanBlockEntry p = .ok s') :
    Disp p s' := by
  have hkeys : KeySub p s' := keySub_of (scanBlockEntry_preserves_simpleKeyStack p s' h)
    (fun hp => by rw [scanBlockEntry_preserves_simpleKey p s' h] at hp ⊢; exact ⟨hp, rfl, rfl⟩)
  have hdsl := scanBlockEntry_preserves_docStartLine p s' h
  have ht := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens p s' h
  cases hnf : p.inFlow with
  | true =>
    simp only [hnf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht
    exact disp_push ht rfl (by simp) hkeys hdsl
  | false =>
    simp only [hnf, Bool.not_false, ↓reduceIte] at ht
    obtain ⟨hc, hp⟩ := pushSeq_toks p p.col
    obtain ⟨hg1, hg2⟩ := scanBlockEntry_guard h hnf
    have hline := (L4YAML.Proofs.StaleCursorFloor.scanBlockEntry_line_col hnf hpk h).1
    rcases hp with hp | hp
    · exact disp_push (t := ⟨p.currentPos, .blockEntry, p.currentPos⟩)
        (by rw [ht]; simp only [ScannerState.emit, hc, hp]) rfl (by simp) hkeys hdsl
    · exact disp_block (t := ⟨p.currentPos, .blockEntry, p.currentPos⟩)
        (B := [⟨p.currentPos, .blockSequenceStart, p.currentPos⟩])
        (by rw [ht]; simp only [ScannerState.emit, hc, hp]; simp)
        (.inr ⟨_, rfl, rfl, by simp, ⟨hnf, hg2, hline, hdsl⟩, .inl hg1⟩) rfl (by simp) hkeys hdsl

/-- The dispatch contract at a `?`. -/
lemma disp_key {p s' : ScannerState} (hpk : p.peek? = some '?') (h : scanKey p = .ok s') :
    Disp p s' := by
  have hkeys : KeySub p s' := keySub_of (scanKey_preserves_simpleKeyStack p s' h)
    (fun hp => by rw [scanKey_clears_simpleKey p s' h] at hp; cases hp)
  have hdsl := scanKey_preserves_docStartLine p s' h
  have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens p s' h
  cases hnf : p.inFlow with
  | true =>
    simp only [hnf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht
    exact disp_push ht rfl (by simp) hkeys hdsl
  | false =>
    simp only [hnf, Bool.not_false, ↓reduceIte] at ht
    obtain ⟨hc, hp⟩ := pushMap_toks p p.col
    obtain ⟨hg1, hg2⟩ := scanKey_guard h hnf
    have hline := L4YAML.Proofs.ColFloor.scanKey_line hpk h
    rcases hp with hp | hp
    · exact disp_push (t := ⟨p.currentPos, .key, p.currentPos⟩)
        (by rw [ht]; simp only [ScannerState.emit, hc, hp]) rfl (by simp) hkeys hdsl
    · exact disp_block (t := ⟨p.currentPos, .key, p.currentPos⟩)
        (B := [⟨p.currentPos, .blockMappingStart, p.currentPos⟩])
        (by rw [ht]; simp only [ScannerState.emit, hc, hp]; simp)
        (.inr ⟨_, rfl, rfl, by simp, ⟨hnf, hg2, hline, hdsl⟩, .inl hg1⟩) rfl (by simp) hkeys hdsl

/-- The dispatch contract when saved-key slots are rewritten and one token is appended. -/
lemma disp_slots {p s' : ScannerState} {A : Array PT} {v : PT} (ht : s'.tokens = A.push v)
    (hA : A.size = p.tokens.size)
    (hold : ∀ j, j < p.tokens.size → A[j]? = p.tokens[j]? ∨
      (p.simpleKey.possible = true ∧ ∃ w, A[j]? = some ⟨p.simpleKey.pos, w, p.simpleKey.pos⟩ ∧
        ((w = .key ∧ j = p.simpleKey.tokenIndex + 1) ∨
         (w = .blockMappingStart ∧ j = p.simpleKey.tokenIndex ∧ p.simpleKey.pos.line = p.line ∧ Bms p s'))))
    (hl : v.pos.line = p.line)
    (hv : v.val ≠ .documentStart ∧ v.val ≠ .blockSequenceStart ∧ v.val ≠ .blockMappingStart)
    (hkeys : KeySub p s') (hdsl : s'.docStartLine = p.docStartLine) : Disp p s' := by
  have hlow : ∀ j, j < p.tokens.size → s'.tokens[j]? = A[j]? := by
    intro j hj; rw [ht, Array.getElem?_push]; simp [hA]; omega
  have hnew : ∀ j t, p.tokens.size ≤ j → s'.tokens[j]? = some t → t = v := by
    intro j t hj h
    rw [ht, Array.getElem?_push] at h
    split at h
    · exact (Option.some.inj h).symm
    · have : j < A.size := by
        rcases Nat.lt_or_ge j A.size with h' | h'
        · exact h'
        · rw [Array.getElem?_eq_none h'] at h; cases h
      omega
  refine ⟨by rw [ht]; simp [hA], fun j hj => by rw [hlow j hj]; exact hold j hj,
    fun j t hj h => by rw [hnew j t hj h]; exact hl, hkeys, .inr ⟨hdsl, ?_, ?_⟩⟩
  · intro j hj h
    simp only [valAt, Option.map_eq_some_iff] at h
    obtain ⟨t, h1, h2⟩ := h
    rw [hnew j t hj h1] at h2; exact hv.1 h2
  · intro j hj h
    exfalso
    rcases h with h | h <;> simp only [valAt, Option.map_eq_some_iff] at h <;> obtain ⟨t, h1, h2⟩ := h <;>
      rw [hnew j t hj h1] at h2
    · exact hv.2.1 h2
    · exact hv.2.2 h2

/-- What `scanValuePrepare` does to the tokens, by its four arms. -/
lemma prepare_toks (k : ScannerState) :
    (k.simpleKey.possible = true ∧ k.inFlow = false ∧ (scanValuePrepare k).tokens =
      (k.tokens.setIfInBounds k.simpleKey.tokenIndex ⟨k.simpleKey.pos, .blockMappingStart, k.simpleKey.pos⟩).setIfInBounds
        (k.simpleKey.tokenIndex + 1) ⟨k.simpleKey.pos, .key, k.simpleKey.pos⟩) ∨
    (k.simpleKey.possible = true ∧ (scanValuePrepare k).tokens =
      k.tokens.setIfInBounds (k.simpleKey.tokenIndex + 1) ⟨k.simpleKey.pos, .key, k.simpleKey.pos⟩) ∨
    (scanValuePrepare k).tokens = k.tokens ∨
    (k.simpleKey.possible = false ∧ k.explicitKeyLine = none ∧ k.inFlow = false ∧
      (scanValuePrepare k).tokens = (pushMappingIndent k k.col).tokens) := by
  unfold scanValuePrepare
  split
  · rename_i hp
    split
    · rename_i hf
      split
      · exact .inl ⟨hp, by simpa using hf, rfl⟩
      · exact .inr (.inl ⟨hp, rfl⟩)
    · exact .inr (.inl ⟨hp, rfl⟩)
  · rename_i hp
    split
    · exact .inr (.inr (.inl rfl))
    · rename_i he
      split
      · rename_i hf
        exact .inr (.inr (.inr ⟨by simpa using hp, by simpa using he, by simpa using hf, rfl⟩))
      · exact .inr (.inr (.inl rfl))

/-- A `:` outside flow is off the marker's line. -/
lemma scanValueValidate_marker {s : ScannerState} {u : Unit} (h : scanValueValidate s = .ok u)
    (hnf : s.inFlow = false) : s.markerOnLine = false := by
  cases hm : s.markerOnLine with
  | false => rfl
  | true =>
    exfalso
    revert h
    unfold scanValueValidate
    cases hp : s.simpleKey.possible <;>
      simp only [hnf, hm, Bool.not_false, Bool.not_true, Bool.and_true, Bool.true_and, Bool.false_and,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] <;>
      repeat' split
    all_goals (intro h; cases h)

/-- The dispatch contract at a `:`. -/
lemma disp_value {p s' : ScannerState} (hpk : p.peek? = some ':') (h : scanValue p = .ok s') :
    Disp p s' := by
  have hkeys : KeySub p s' := keySub_of (scanValue_preserves_simpleKeyStack p s' h)
    (fun hp => by rw [scanValue_clears_simpleKey p s' h] at hp; cases hp)
  have hdsl := scanValue_preserves_docStartLine p s' h
  have ht := L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens p s' h
  have hval := L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok h
  have hline := L4YAML.Proofs.ColFloor.scanValue_line hpk h
  obtain ⟨kl, -, -, -, kfl, -⟩ := L4YAML.Proofs.ColFloor.scanValueClearKey_fields p
  have pl := (L4YAML.Proofs.ColFloor.scanValuePrepare_fields (scanValueClearKey p)).1
  have hvl : (scanValuePrepare (scanValueClearKey p)).currentPos.line = p.line := by
    show (scanValuePrepare (scanValueClearKey p)).line = p.line
    rw [pl, kl]
  have hid : (scanValueClearKey p).simpleKey.possible = true → scanValueClearKey p = p := by
    intro hp
    rcases scanValueClearKey_identity_or_clear p with e | ⟨e, -⟩
    · exact e
    · rw [e] at hp; cases hp
  simp only [ScannerState.emit] at ht
  rcases prepare_toks (scanValueClearKey p) with ⟨hp, hnf, e⟩ | ⟨hp, e⟩ | e | ⟨hp, hek, hnf, e⟩
  · have hk := hid hp
    rw [hk] at hp hnf e hval ht hvl
    have hkl := L4YAML.Proofs.ColFloor.scanValueValidate_key_line hval hnf hp
    have hm := scanValueValidate_marker hval hnf
    refine disp_slots (v := ⟨(scanValuePrepare p).currentPos, .value, (scanValuePrepare p).currentPos⟩)
      (by rw [ht, e]) (by simp) ?_ hvl (by simp) hkeys hdsl
    intro j hj
    by_cases h1 : j = p.simpleKey.tokenIndex + 1
    · exact .inr ⟨hp, .key, by
        rw [h1, Array.getElem?_setIfInBounds_self_of_lt (by simp; omega)], .inl ⟨rfl, h1⟩⟩
    by_cases h2 : j = p.simpleKey.tokenIndex
    · exact .inr ⟨hp, .blockMappingStart, by
        rw [Array.getElem?_setIfInBounds_ne (by omega), h2, Array.getElem?_setIfInBounds_self_of_lt (by omega)],
        .inr ⟨rfl, h2, hkl, hnf, hm, hline, hdsl⟩⟩
    · exact .inl (by
        rw [Array.getElem?_setIfInBounds_ne (by omega), Array.getElem?_setIfInBounds_ne (by omega)])
  · have hk := hid hp
    rw [hk] at hp e ht hvl
    refine disp_slots (v := ⟨(scanValuePrepare p).currentPos, .value, (scanValuePrepare p).currentPos⟩)
      (by rw [ht, e]) (by simp) ?_ hvl (by simp) hkeys hdsl
    intro j hj
    by_cases h1 : j = p.simpleKey.tokenIndex + 1
    · exact .inr ⟨hp, .key, by
        rw [h1, Array.getElem?_setIfInBounds_self_of_lt (by omega)], .inl ⟨rfl, h1⟩⟩
    · exact .inl (by rw [Array.getElem?_setIfInBounds_ne (by omega)])
  · rw [e, scanValueClearKey_preserves_tokens] at ht
    exact disp_push ht hvl (by simp) hkeys hdsl
  · rw [L4YAML.Proofs.ExplicitKeyCoupling.scanValueClearKey_preserves_explicitKeyLine] at hek
    have hk := L4YAML.Proofs.EntryBoundaryLayout.scanValueClearKey_id_of_ekLine_none hek
    rw [hk] at hp hnf e hval hvl ht
    have hm := scanValueValidate_marker hval hnf
    obtain ⟨hc, hpush⟩ := pushMap_toks p p.col
    rw [e] at ht
    rcases hpush with hpush | hpush
    · rw [hpush] at ht
      exact disp_push ht hvl (by simp) hkeys hdsl
    · exact disp_block (B := [⟨p.currentPos, .blockMappingStart, p.currentPos⟩])
        (t := ⟨(scanValuePrepare p).currentPos, .value, (scanValuePrepare p).currentPos⟩)
        (by rw [ht, hpush]; simp)
        (.inr ⟨_, rfl, rfl, by simp, ⟨hnf, hm, hline, hdsl⟩, .inr hp⟩) hvl (by simp) hkeys hdsl

/-! ## §3 Content -/

/-- The dispatch contract at a node's body or property. -/
lemma disp_content {p s' : ScannerState} {c : Char} (h : scanNextToken_dispatchContent p c = .ok s') :
    Disp p s' := by
  have hkeys : KeySub p s' := keySub_of (dispatchContent_preserves_simpleKeyStack p c s' h) (fun hp => by
    by_cases ha : c = '&'
    · subst ha
      rw [(L4YAML.Proofs.StreamAccum.dispatchContent_anchor_simpleKey h).1] at hp ⊢; exact ⟨hp, rfl, rfl⟩
    by_cases hb : c = '!'
    · subst hb
      rw [(L4YAML.Proofs.StreamAccum.dispatchContent_tag_simpleKey h).1] at hp ⊢; exact ⟨hp, rfl, rfl⟩
    by_cases hbs : c = '|' ∨ c = '>'
    · rw [L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_simpleKey_false hbs h] at hp; cases hp
    · obtain ⟨⟨e1, e2, e3⟩, -⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_value_key_facts h ha hb
        (fun e => hbs (.inl e)) (fun e => hbs (.inr e))
      exact ⟨e1 ▸ hp, e2.symm, e3.symm⟩)
  obtain ⟨t, hk, ht⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node h
  refine disp_push ht rfl ?_ hkeys (dispatchContent_preserves_docStartLine p c s' h)
  rcases hk with hk | hk <;> refine ⟨?_, ?_, ?_⟩ <;> intro e <;>
    simp only at e <;> subst e <;> simp [YamlToken.isNodeBody, YamlToken.isNodeProperty] at hk

/-! ## §4 The saved keys' slots, the side hypotheses, and the step -/

/-- **The saved keys' slots along a scan prefix**: two placeholders at the key's position. -/
lemma keysOK_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) : KeysOK s := by
  obtain ⟨⟨hk, hst⟩, -⟩ := dirInv_of_prefix path
  obtain ⟨hk', hst', -, -⟩ := (bundle_of_prefix path).akpi
  intro k hk0
  simp only [liveKeys, List.mem_filter, List.mem_cons] at hk0
  obtain ⟨h | h, hp⟩ := hk0
  · subst h
    obtain ⟨a, b, c, d⟩ := hk hp
    obtain ⟨-, -, c', d'⟩ := hk' hp
    refine ⟨b, ?_⟩
    rintro j (rfl | rfl)
    · exact ⟨_, Array.getElem?_eq_getElem a, c' a, c a⟩
    · exact ⟨_, Array.getElem?_eq_getElem b, d' b, d b⟩
  · obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp h)
    obtain ⟨a, b, c, d⟩ := hst i hi hp
    obtain ⟨-, -, c', d'⟩ := hst' i hi hp
    refine ⟨b, ?_⟩
    rintro j (rfl | rfl)
    · exact ⟨_, Array.getElem?_eq_getElem a, c' a, c a⟩
    · exact ⟨_, Array.getElem?_eq_getElem b, d' b, d b⟩

open L4YAML.Proofs.PropsAdjacent L4YAML.Proofs.DirectiveRuns in
/-- The scanner's two-slot lookback reads the last real token of a preprocessed array. -/
lemma front_of {input : String} {s p : ScannerState} {n : Nat} (path : ScanPrefix input s) (hP : Pre s p n)
    (h : lastTokenIsNodePropertyOnLine p.tokens p.line = false) :
    propOnLine (lastReal p.tokens p.tokens.size) p.line = false := by
  rcases hP.key with ⟨hsz, -⟩ | hf
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · have he : p.tokens = s.tokens := Array.ext_getElem? (fun j => by
        rcases Nat.lt_or_ge j s.tokens.size with hj | hj
        · exact hP.old j hj
        · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none hj])
      rw [he] at h ⊢
      cases ho : lastReal s.tokens s.tokens.size with
      | none => rfl
      | some t =>
        by_cases hp : t.val.isNodeProperty = true
        · have hk : kind t.val ≠ 0 := by cases hv : t.val <;> simp_all [kind, YamlToken.isNodeProperty]
          have hne : lk 0 (vals s) ≠ 0 := by rw [lk_lastReal, ho]; exact hk
          obtain ⟨-, -, t', hb, hk', -⟩ := lastProp_of_prefix path hne
          have hr : real t' = true := by
            rw [← hk'] at hne
            cases hv : t'.val <;> simp_all [real, kind]
          have e : t = t' := Option.some.inj (ho.symm.trans (lastReal_back hb hr))
          subst e
          have hsz0 : 0 < s.tokens.size := by
            rcases Nat.eq_zero_or_pos s.tokens.size with h0 | h0
            · rw [Array.back?, Array.getElem?_eq_none (by omega)] at hb; cases hb
            · exact h0
          have hlast : s.tokens[s.tokens.size - 1]! = t := by
            rw [Array.back?, Array.getElem?_eq_getElem (by omega)] at hb
            rw [getElem!_pos _ _ (by omega)]; exact Option.some.inj hb
          unfold lastTokenIsNodePropertyOnLine at h
          rw [L4YAML.Proofs.PropsRunLineCoupling.lastRealToken_of_real
            ⟨hsz0, by rw [hlast]; simpa [real] using hr⟩, hlast] at h
          simpa [propOnLine] using h
        · simp [propOnLine, hp]
    · obtain ⟨t, ht, hv, -⟩ := hP.ends (p.tokens.size - 1) (by omega) (by omega)
      have h1 := lastReal_succ ht
      rw [show p.tokens.size - 1 + 1 = p.tokens.size by omega] at h1
      rw [h1]; simp [real, hv, propOnLine, YamlToken.isNodeProperty]
  · have h1 := lastReal_succ (hf.slots (s.tokens.size + n) (.inl rfl))
    have h2 := lastReal_succ (hf.slots (s.tokens.size + n + 1) (.inr rfl))
    rw [hf.size, h2, h1]; simpa [real] using hf.prop

/-- One step by its dispatcher. -/
lemma step_arms {s s' : ScannerState} (h : scanNextToken s = .ok (some s')) :
    ∃ p c, scanNextToken_preprocess s = .ok (some (p, c)) ∧
      (scanNextToken_dispatchStructural p c = .ok (some s') ∨
       scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some s') ∨
       scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some s') ∨
       (scanNextToken_dispatchStructural p c = .ok none ∧
        scanNextToken_dispatchContent (adOf p) c = .ok s')) := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  split at h
  · simp at h
  rename_i p c hpre
  refine ⟨p, c, hpre, ?_⟩
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i r hs
  cases r with
  | some r => simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; exact .inl hs
  | none =>
    simp only at h
    split at h
    · cases h
    split at h
    · cases h
    split at h
    · cases h
    rename_i r hf
    cases r with
    | some r => simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; exact .inr (.inl hf)
    | none =>
      simp only at h
      split at h
      · cases h
      rename_i r hb
      cases r with
      | some r => simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; exact .inr (.inr (.inl hb))
      | none =>
        simp only at h
        split at h
        · cases h
        split at h
        · cases h
        rename_i r hc
        simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
        exact .inr (.inr (.inr ⟨hs, hc⟩))

/-- The structural dispatcher by its three arms; a `---` is taken outside flow only. -/
lemma structural_elim {p s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some s')) :
    (p.inFlow = false ∧ atDocumentStart p = true ∧ s' = scanDocumentStart p) ∨
      scanDocumentEnd p = .ok s' ∨ scanDirective p = .ok s' := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  · cases h
  · cases h
  · rename_i h2 h3
    simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true] at h3
    refine .inl ⟨?_, h3.2, rfl⟩
    cases hf : p.inFlow with
    | false => rfl
    | true => exact absurd (by simp [h3.1, h3.2, hf]) h2
  · cases h
  · rename_i he
    simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; exact .inr (.inl he)
  · cases h
  · rename_i he
    simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; exact .inr (.inr he)
  · cases h

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
/-- **The nine positional facts hold at every step of a scan** (item 855's `StepFacts`). -/
lemma stepFacts : StepFacts := by
  intro input s s' path h
  obtain ⟨p, c, hpre, harm⟩ := step_arms h
  obtain ⟨n, hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  have hk := keysOK_of_prefix path
  have hb := bundle_of_prefix path
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨spp, hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
  obtain ⟨sp', hc'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr s sp hcorr s' h
  have hin : s'.input = p.input := by
    rw [scanNextToken_input hcorr h, L4YAML.Proofs.TabIndentBridge.preprocess_input hpre]
  have hfl := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre
  have hm := preprocess_hasMore s p c hpre
  have hpk := preprocess_peek_eq s p c hpre
  have hfl0 : p.inFlow = false → s.flowLevel = 0 := fun hnf => by
    simpa [ScannerState.inFlow, hfl] using hnf
  have poss : p.inFlow = false → p.simpleKey.possible = true := fun hnf =>
    L4YAML.Proofs.StreamAccum.preprocess_possible_of_live0 ((keyLive_of_prefix path).1 (hfl0 hnf)) hnf hpre
  have fin := fun (hD : Disp p s') (ho : p.offset ≤ s'.offset) =>
    facts_of hP hD hk (line_le_of_corr hcp hc' hin ho) (fun _ => front_of path hP) poss
  have had : (adOf p).offset = p.offset ∧ (adOf p).inputEnd = p.inputEnd ∧ (adOf p).peek? = p.peek? ∧
      (adOf p).col = p.col ∧ atDocumentBoundary (adOf p) = atDocumentBoundary p := by
    unfold adOf; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hm' : (adOf p).offset < (adOf p).inputEnd := by rw [had.1, had.2.1]; exact hm
  have hpk' : (adOf p).peek? = some c := by rw [had.2.2.1]; exact hpk
  rcases harm with hs | hf | hbk | ⟨hs, hc⟩
  · have ho := dispatchStructural_offset_gt p s' c hm hs
    rcases structural_elim hs with ⟨hnf, hat, rfl⟩ | he | hd
    · have hsync := L4YAML.Proofs.FlowSync.FlowSync_preprocess s p c hpre hb.saved.2
      have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [hsync.2, ← hsync.1, hfl, hfl0 hnf]
      have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simp [ScannerState.inFlow, hfl0 hnf]) hpre
      exact fin (disp_docStart (docStart_line hcp hat hnic) hst) (by omega)
    · exact fin (disp_docEnd he) (by omega)
    · exact fin (disp_directive hd) (by omega)
  · have := dispatchFlowIndicators_offset_gt _ _ _ hm' hf
    exact fin (disp_ad (disp_flow hf)) (by omega)
  · have := dispatchBlockIndicators_offset_gt _ _ _ hm' hbk
    refine fin (disp_ad ?_) (by omega)
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hbk with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact disp_blockEntry hpk' e
    · exact disp_key hpk' e
    · exact disp_value hpk' e
  · have := dispatchContent_offset_gt _ _ _ hm' hpk'
      (by rw [had.2.2.2.1, had.2.2.2.2]; exact dispatchStructural_none_noDoc p c hs) hc
    exact fin (disp_ad (disp_content hc)) (by omega)

/-- Every `---` of a scan has its line registered (item 855's `DocStartFact`), unconditionally. -/
lemma docStartFact : DocStartFact := docStartFact_of stepFacts

/-- No block start behind a node property of its line (item 855's `PropLineFact`), unconditionally. -/
lemma propLineFact : PropLineFact := propLineFact_of stepFacts

end L4YAML.Tests.Guards.PositionalStepProofs
