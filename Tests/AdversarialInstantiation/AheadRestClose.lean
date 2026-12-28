module
public import Tests.AdversarialInstantiation.AheadRestPieces
public import L4YAML.Proofs.Serialization.TraceOf.ContentTransports
public import L4YAML.Proofs.Scanner.StepFacts
@[expose] public section
/-!
# Item 1017: pieces 4-6 of `SideAheadRest`, drafted

`sideAheadRest` holds at every input, over the pieces of `AheadRestPieces`.  A draft in the test tree: no field of `TraceSides` is fed.
Its predictions T1-T6 are in `AheadRestPieces`, committed before any build of this file.  Scored: T1, T2, T3, T4 HELD.  T5 REFUTED:
383 lines for 150, `noColon_saved` 126 for 95; the draft ran past its stop.  T6 HELD: the profile is `sideAheadSeq`'s.
-/

namespace Tests.AdversarialInstantiation.P1017
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentTransports (allow_false_of_propLast propPark_of_prefix preprocess_col_ge_of_line_eq)
open Tests.AdversarialInstantiation.P1012S Tests.AdversarialInstantiation.P1012P

/-- White space keeps the line. -/
lemma line_of_whites {s p : ScannerState} {a b : SurfPos} (h₁ : ScannerSurfCorr s a) (h₂ : ScannerSurfCorr p b)
    (h_in : p.input = s.input) (hw : GStar SSWhite a b) : p.line = s.line := by
  obtain ⟨ws, hc, hb, -⟩ := L4YAML.Proofs.TabIndentBridge.gstar_sswhite_run hw
  obtain ⟨pre, hpre, -⟩ := h₁.input_prefix
  rw [(h₁.line_col pre hpre).2.2.2.1, (h₂.line_col (pre ++ ws) (by rw [h_in, hpre, hc, List.append_assoc])).2.2.2.1]
  clear hc hpre h₁ h₂ hw
  induction ws using chars_snoc_induction with
  | h0 => simp
  | hs l x ih =>
    rw [← List.append_assoc, lineBreaks_snoc, ih fun c hc => hb c (by simp [hc])]
    rcases hb x (by simp) with rfl | rfl <;> simp

/-- White space with a tab in it before the landing is the scanner's own finding. -/
lemma tabLoop_of_whites {p : ScannerState} {a b : SurfPos} (h₂ : ScannerSurfCorr p b) (hw : GStar SSWhite a b)
    (hs : a.chars <:+ p.input.toList) (ht : ∀ ws, a.chars = ws ++ b.chars → '\t' ∈ ws) :
    ScannerState.hasTabInPrecedingWhitespaceLoop p.input p.offset p.offset = true := by
  obtain ⟨ws, hc, hb, -⟩ := L4YAML.Proofs.TabIndentBridge.gstar_sswhite_run hw
  obtain ⟨q, hq⟩ := hs
  obtain ⟨pre, hpre, ho⟩ := h₂.input_prefix
  obtain rfl : pre = q ++ ws := List.append_cancel_right (bs := b.chars) (by rw [← hpre, ← hq, hc, List.append_assoc])
  rw [← ho]
  exact L4YAML.Proofs.TabIndentBridge.hasTabLoop_of_run _ _ q ws b.chars hpre hb (ht ws hc) (by
    rw [listByteSize_append]; have := L4YAML.Proofs.TabIndentBridge.listByteSize_length_le ws; omega)

/-- The property `s` stands behind: the step that pushed it. -/
def PropStep (input : String) (r s : ScannerState) : Prop :=
  ScanPrefix input r ∧ scanNextToken r = .ok (some s) ∧ r.flowLevel = 0 ∧
    ∃ p c, scanNextToken_preprocess r = .ok (some (p, c)) ∧ ContentStep p s c ∧ (c = '&' ∨ c = '!')

/-- What stands behind a state of a scan outside flow, no directive pending: a node, a property's step, or, a key allowed, a
block indicator (its value's line stamped, or an entry's), `---` on its line, or a state no content follows on its line. -/
lemma stand {input : String} {s : ScannerState} (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hd : s.directivesPresent = false) :
    (NodeLast s ∧ (s.col = 0 → s.simpleKeyAllowed = true)) ∨ (∃ r, PropStep input r s) ∨ (¬ PropLast s ∧ s.simpleKeyAllowed = true ∧
      ((0 < s.col ∧ s.currentIndent < (s.col : Int) ∧
          (s.implicitValueLine = some s.line ∨ EntryLast s ∧ s.allowDirectives = false)) ∨
        (0 < s.col ∧ s.docStartLine = some s.line) ∨
        (s.allowDirectives = true ∧
          ∀ a, ScannerSurfCorr s a → a.col = 0 ∨ L4YAML.Proofs.LineOpenGuard.LineTailSuffix a.chars))) := by
  have hB := L4YAML.Proofs.StepFacts.behind_of_prefix path
  have hA := L4YAML.Proofs.StepFacts.atIndent_of_prefix path h0
  have hD : s.allowDirectives = true → ¬ PropLast s := fun h hl => by
    rw [allow_false_of_propLast path hl] at h; cases h
  cases path with
  | seed =>
    have h : (StreamBridge.scanSeed input).allowDirectives = true ∧ (StreamBridge.scanSeed input).simpleKeyAllowed = true ∧
        (StreamBridge.scanSeed input).col = 0 := by
      unfold StreamBridge.scanSeed; split
      · simp only [ScannerState.consumeBOM, ScannerState.advance]
        repeat' split
        all_goals simp_all [ScannerState.emit, ScannerState.mk']
      · exact ⟨rfl, rfl, rfl⟩
    exact .inr (.inr ⟨hD h.1, h.2.1, .inr (.inr ⟨h.1, fun a ha => .inl (ha.col_eq.trans h.2.2)⟩)⟩)
  | @step r _ hr h =>
    obtain ⟨p, c, hp, hk⟩ := step_kind h
    have hfl : (adOf p).flowLevel = r.flowLevel :=
      (adOf_flowLevel p).trans (L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp)
    rcases hk with ⟨-, -, -, h'⟩ | (⟨-, rfl⟩ | ⟨-, h'⟩) | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, -, h'⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent h'] at hd; cases hd
    · obtain ⟨ends, ds, ht, -, hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens p
      have := hB.1 ds (by rw [← Array.getLast?_toList, ht]; simp) 3 (by rw [hv]; rfl)
      exact .inr (.inr ⟨not_propLast_docStart p, rfl, .inr (.inl ⟨by omega, L4YAML.Proofs.StreamAccum.scanDocumentStart_docStartLine p⟩)⟩)
    · have h1 := (L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields _ _ h').2.2.1
      exact .inr (.inr ⟨hD h1, L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed h', .inr (.inr ⟨h1, fun a ha =>
        .inr ((L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_restTailSuffix ha.end_eq h').to_surface ha)⟩)⟩)
    · rcases Nat.eq_zero_or_pos r.flowLevel with hz | hz
      · have := flow_dispatch_open h' (hfl.trans hz); omega
      · exact .inl ⟨nodeLast_of_flowClose h' (by rw [hfl]; exact hz) h0, fun hc => by have := close_step_col h hz h0; omega⟩
    · have ho : ∃ v, s.tokens.back? = some v ∧ (v.val = .blockEntry ∨ v.val = .key ∨ v.val = .value) := by
        rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim h'.2 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
        · rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ h]; exact ⟨_, Array.back?_push .., .inl rfl⟩
        · rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ h]; exact ⟨_, Array.back?_push .., .inr (.inl rfl)⟩
        · rw [TPendingNode.scanValue_tokens _ _ h]; exact ⟨_, Array.back?_push .., .inr (.inr rfl)⟩
      obtain ⟨v, hv, hk⟩ := ho
      have hb := hB.1 v hv 1 (by rcases hk with h | h | h <;> rw [h] <;> rfl)
      have ha := hA v hv (by rcases hk with h | h | h <;> rw [h] <;> rfl)
      refine .inr (.inr ⟨TPendingNode.not_propLast_dispatchBlock h'.2, ha.1, .inl ⟨by omega, by omega, ?_⟩⟩)
      by_cases hi : s.implicitValueLine = some s.line
      · exact .inl hi
      · exact .inr ⟨⟨v, hv, hk.imp_right (·.imp_right (⟨·, hi⟩))⟩,
          (L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives h'.2).trans
            (adOf_allowDirectives p)⟩
    · have hr0 : r.flowLevel = 0 := by
        rw [← hfl, ← h0]; exact (L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h'.2.2).symm
      by_cases hc : c = '&' ∨ c = '!'
      · exact .inr (.inl ⟨r, hr, h, hr0, p, c, hp, h', hc⟩)
      · exact .inl ⟨nodeLast_of_content h'.2.2 (fun h => hc (.inl h)) fun h => hc (.inr h), lineStart_of_content hr0 hp h'⟩

/-- A landing behind a property's step that saves no key keeps its line and the tokens. -/
lemma land_of_prop {input : String} {r s p : ScannerState} {c : Char} (hS : PropStep input r s) (h0 : s.flowLevel = 0)
    (hd : s.directivesPresent = false) (hp : scanNextToken_preprocess s = .ok (some (p, c))) (ha : p.simpleKeyAllowed = false) :
    p.line = s.line ∧ p.tokens = s.tokens := by
  obtain ⟨pr, h, hr0, q, d, hq, hc, hdc⟩ := hS
  obtain ⟨-, -, hn, hk⟩ := prop_step hr0 hq hc hdc
  have hz := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hdc
    ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hc.2.2
  obtain ⟨a, hca⟩ := corr_of_prefix (pr.step h)
  obtain ⟨_, _, _, h | ⟨-, h1, -, h2, -⟩, -⟩ := L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s a p c hca hp
  · have := (h.2.2.2 (by rw [hca.col_eq]; omega) (by
      unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl)).2.2.1
    rw [ha] at this; cases this
  · obtain ⟨t, ht, hv⟩ := propLast_of_prop hc.2.2 hdc
    exact ⟨(h1 hn (lastReal_of_step h hd)).1, (h2 hn hk).2.1⟩

/-- Behind a property's step on its line no second one is on `PropRunOwed`: the scanner refused it. -/
lemma not_runOwed {input : String} {r s p t : ScannerState} {c : Char} (hS : PropStep input r s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c)
    (hcc : c = '&' ∨ c = '!') (ha : p.simpleKeyAllowed = false) : ¬ PropRunOwed s p c := by
  have hdp := fun {s p : ScannerState} {c : Char} => L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent s p c
  obtain ⟨hln, htk⟩ := land_of_prop hS h0 ((hdp hp).symm.trans hc.1) hp ha
  obtain ⟨pr, h, hr0, q, d, hq, hs, hdc⟩ := hS
  have path := pr.step h
  have hz := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hdc
    ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hs.2.2
  have hpk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
  have hc2 : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have hatk : (adOf p).tokens = s.tokens := by rw [← htk]; unfold adOf; split <;> rfl
  have hal : (adOf p).line = s.line := by rw [← hln]; unfold adOf; split <;> rfl
  obtain ⟨v, hv, hvp⟩ := propLast_of_prop hs.2.2 hdc
  have hvl := (propPark_of_prefix path h0 hv hvp).1
  have hlr := L4YAML.Proofs.PropsAdjacent.lastReal_of_back hv (L4YAML.Proofs.StreamAccum.not_placeholder_of_isNodeProperty hvp)
  rintro (h | h | h | ⟨ts, t₁, t₂, h, h1, h2⟩ | ⟨rfl, w, hw, hwp⟩ | ⟨rfl, w, hw, hwp⟩)
  · omega
  · omega
  · obtain ⟨a, hca⟩ := corr_of_prefix path
    obtain ⟨b, hcb⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s a hca p c hp
    have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
    have he : s.peek? = p.peek? := by unfold ScannerState.peek?; rw [hca.end_eq, hcb.end_eq, hin, h]
    have hn : L4YAML.Proofs.StreamAccum.NextIsSep s := by
      rcases hdc with rfl | rfl
      · exact L4YAML.Proofs.StreamAccum.dispatchContent_anchor_next hs.2.2
      · exact L4YAML.Proofs.StreamAccum.dispatchContent_tag_next hs.2.2
    unfold L4YAML.Proofs.StreamAccum.NextIsSep at hn
    rw [he, hpk] at hn
    rcases hcc with rfl | rfl <;> revert hn <;> simp <;> decide
  · obtain ⟨t', -, ht'⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hs.2.2 hdc
    have hqt : q.tokens.toList = ts ++ [t₁] := by
      have h4 := congrArg (List.dropLast ∘ Array.toList) ht'
      simp only [Function.comp, h, Array.toList_push, List.dropLast_concat] at h4
      rw [show ts ++ [t₁, t₂] = (ts ++ [t₁]) ++ [t₂] by simp, List.dropLast_concat] at h4
      rw [h4]; split <;> rfl
    obtain ⟨X, ⟨E, hE, hb, hX⟩, ⟨hqX, hqa⟩ | ⟨w, hqX, hw, -⟩⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_tokens hq
    rotate_left
    · have := congrArg List.getLast? (hqX ▸ hqt)
      simp at this; rw [← this, hw] at h1; cases h1
    have hr : r.tokens.back? = some t₁ := by
      rcases List.eq_nil_or_concat E with rfl | ⟨E', e, rfl⟩
      · rw [← hX rfl, ← hqX, ← Array.getLast?_toList, hqt]; simp
      · have h7 := congrArg List.getLast? hE
        rw [← hqX] at h7
        simp [L4YAML.Proofs.DirectiveRuns.toks, hqt] at h7
        rw [h7, hb e (by simp)] at h1; cases h1
    have hqf : q.inFlow = false := by
      unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, hr0]; rfl
    have hrd := (hdp hq).symm.trans hs.1
    rcases stand pr hr0 hrd with ⟨hN, -⟩ | ⟨_, hS'⟩ | ⟨hN, -⟩
    · exact hN.not_propLast ⟨_, hr, h1⟩
    · have hl1 := (propPark_of_prefix pr hr0 hr h1).1
      have hl2 := (land_of_prop hS' hr0 hrd hq (hqa hqf)).1
      have hl3 := (prop_step hr0 hq hs hdc).2.1
      have hf : propertyRunFull (adOf p) = false := by
        rcases hcc with rfl | rfl
        · exact L4YAML.Proofs.StreamAccum.propertyRunFull_false_of_anchor_dispatch hc2
        · exact L4YAML.Proofs.StreamAccum.propertyRunFull_false_of_tag_dispatch hc2
      have hT : s.tokens = (ts ++ [t₁, t₂]).toArray := by rw [← h]
      obtain rfl : v = t₂ := by rw [hT] at hv; simpa using hv.symm
      have n1 := L4YAML.Proofs.StreamAccum.not_placeholder_of_isNodeProperty h1
      have n2 := L4YAML.Proofs.StreamAccum.not_placeholder_of_isNodeProperty h2
      unfold propertyRunFull at hf
      rw [hatk, hal, hT] at hf
      simp [prevRealIdx?, n1, n2, h1, h2, hvl, hl1, ← hl2, hl3] at hf
    · exact hN ⟨_, hr, h1⟩
  · obtain rfl := Option.some.inj (hv.symm.trans hw)
    exact (L4YAML.Proofs.PropsAdjacent.hasAnchor_guard (by rw [hatk]; exact hlr)
      (L4YAML.Proofs.StreamAccum.propertyRunHasAnchor_false_of_dispatch hc2) hwp).2 (by rw [hal]; exact hvl)
  · obtain rfl := Option.some.inj (hv.symm.trans hw)
    exact (L4YAML.Proofs.PropsAdjacent.hasTag_guard (by rw [hatk]; exact hlr)
      (L4YAML.Proofs.StreamAccum.propertyRunHasTag_false_of_dispatch hc2) hwp).2 (by rw [hal]; exact hvl)

/-- A key saved at a property on `KeyOwed`: one of the four facts holds at the landing. -/
lemma noColon_saved {input : String} {sp : SurfPos} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (h0 : s.flowLevel = 0) (h_ok : scanNextToken s = .ok (some t)) (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : ContentStep p t c) (hcc : c = '&' ∨ c = '!') (ha : p.simpleKeyAllowed = true)
    (hbare : scanNextToken_checkBareDocument p = .ok ()) (hK : KeyOwed sp s p t c) :
    NoColon p := by
  have hB := bundle_of_prefix path
  have hf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have hd := (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp hB.base
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp hB.mono
  have hle := (L4YAML.Proofs.ColFloor.preprocess_colfloor hp hB.cf hB.base).floor
    (L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ hp hf)
  have hko := preprocess_saved_key_offset_post ha hf hp
  have hkc := (preprocess_saved_key_post ha hf hp).2.2
  have hst := stand path h0 hd
  have tab : ∀ {a b}, ScannerSurfCorr p b → GStar SSWhite a b → a.chars <:+ p.input.toList →
      (∀ ws, a.chars = ws ++ b.chars → '\t' ∈ ws) → NoColon p := fun h₂ hw hs ht =>
    .inr (.inr (.inr (by rw [hko]; exact tabLoop_of_whites h₂ hw hs ht)))
  -- a landing on the top level's column
  have lev : (p.col : Int) ≤ p.currentIndent →
      NoColon p ∨ (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p := fun hl => by
    have hsz : 1 < p.indents.size := Classical.byContradiction fun h => by
      have := hb.currentIndent_of_size_le_one (by omega); omega
    have hbk : p.indents.back? = some p.indents[p.indents.size - 1] := by
      rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem]
    have he := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last (s := p) (by omega)
    obtain ⟨ks, hk⟩ := levelsOf_top hsz hbk
    generalize p.indents[p.indents.size - 1] = e at hbk he hk
    have hec : e.column = (p.col : Int) := by omega
    cases hq : e.isSequence with
    | true => exact .inl (.inr (.inr (.inl (by unfold StreamAccum.SeqTopKey; rw [hbk]; simp [hq, hec, hkc]))))
    | false =>
      unfold frameOf at hk
      split at hk
      · exact .inr (.inr ⟨ks, by rw [hk]; simp [FrameLevel.ofEntry, hq, hec]⟩)
      · exact .inr (.inl ⟨ks, by rw [hk]; simp [FrameLevel.ofEntry, hq, hec]⟩)
  -- white space from the park
  have run : KeyWhiteRun s p → (CompactGuard s p ∨ (p.col : Int) ≤ p.currentIndent) → NoColon p := by
    rintro ⟨a, b, l, h₁, h₂, hwh, ⟨rfl, hz⟩ | ⟨-, hsf, sa, sb, w1, ht, hh, w2⟩⟩ hg
    rotate_left
    · refine tab h₂ hwh (hsf.trans ?_) fun ws hws => ?_
      · obtain ⟨pre, h, -⟩ := h₁.input_prefix
        exact ⟨pre, by rw [hin, h]⟩
      · obtain ⟨u1, e1, -, -⟩ := whites_bytes w1
        obtain ⟨u2, e2, -, -⟩ := whites_bytes w2
        have e3 : sa.chars = '\t' :: sb.chars := by
          cases ht with
          | space => simp at hh
          | tab => rfl
        obtain rfl : ws = u1 ++ '\t' :: u2 := List.append_cancel_right (bs := b.chars) (by rw [← hws, e1, e3, e2]; simp)
        simp
    have hl := line_of_whites h₁ h₂ hin hwh
    have hpk := StreamAccum.preprocess_some_peek hp
    have hhd := LineOpenGuard.head_of_peek h₂ hpk
    have hcg := ContentTransports.preprocess_col_ge_of_line_eq hp hl
    rcases hst with ⟨hN, -⟩ | ⟨r, pr, -, hr0, q, d, hq, hs, hdc⟩ | ⟨-, -, ⟨h1, h2, h⟩ | ⟨-, h⟩ | ⟨-, h⟩⟩
    · obtain ⟨hw', h'⟩ := LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
      have := h' (((nodeRest_of_prefix path h0 hN h₁).resolve_left hz).across_whites hwh hhd hw')
      subst this; simp at hcc
    · obtain ⟨k1, k2, -, k4⟩ := prop_step hr0 hq hs hdc
      have k5 := (preprocess_of_line_eq hp hl).2 k4
      obtain ⟨m1, m2, m3⟩ := preprocess_saved_key_post ha hf hp
      have k6 := LineOpenGuard.dispatchContent_props_col_lt hdc
        ((adOf_peek q).trans (StreamAccum.preprocess_some_peek hq)) hs.2.2
      have k7 : (adOf q).col = q.col := by unfold adOf; split <;> rfl
      have k8 := (ColFloor.preprocess_colfloor hq (bundle_of_prefix pr).cf (base_of_prefix pr)).key
      rw [← k1, ← k5] at k8
      rcases k8 m1 with h | h <;> omega
    · have hn : ¬ (p.col : Int) ≤ p.currentIndent := fun h => by
        have := PreprocessIndentStable.currentIndent_of_indents_eq ((preprocess_of_line_eq hp hl).1 (by omega)); omega
      rcases h with h | ⟨hE, had⟩
      · exact .inl (by rw [StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp, h, hl])
      · rcases hg.resolve_right hn had hE (fun ⟨_, h⟩ => hn (by have := levelsOf_head_width hb hm h; simp at this; omega)) with h | h
        · omega
        · obtain ⟨pre, ws, rest, hi, hb1, hb2, htb⟩ := h
          obtain ⟨q1, e1, o1⟩ := h₁.input_prefix
          obtain ⟨q2, e2, o2⟩ := h₂.input_prefix
          refine tab h₂ hwh ⟨q1, by rw [hin, e1]⟩ fun v hv => ?_
          obtain rfl := CursorReplay.prefix_unique ((List.append_assoc ..).symm.trans (hi.symm.trans e1)) (hb1.trans o1.symm)
          have e3 := CursorReplay.prefix_unique (hi.symm.trans ((congrArg String.toList hin.symm).trans e2)) (hb2.trans o2.symm)
          obtain rfl : ws = v := List.append_cancel_left (as := pre) (List.append_cancel_right (bs := b.chars) (by
            rw [e3, ← e2, hin, e1, hv, List.append_assoc]))
          exact htb
    · exact .inr (.inl (by rw [StreamAccum.preprocess_preserves_docStartLine _ _ _ hp, h, hl]))
    · exact (((h _ h₁).resolve_left hz).no_content_across_whites hwh hhd (by rcases hcc with rfl | rfl <;> decide)
        (by rcases hcc with rfl | rfl <;> decide) (by rcases hcc with rfl | rfl <;> decide)).elim
  -- behind a node, a level's column
  have node : NodeLast s → (p.col : Int) ≤ p.currentIndent := fun hN => by
    cases hx : p.indents.any fun e => e.column == (p.col : Int) with
    | true =>
      obtain ⟨i, hi, h⟩ := Array.any_eq_true.mp hx
      have := hm.le_currentIndent _ (Array.getElem_mem hi)
      simp at h; omega
    | false => exact (StreamAccum.bareDocument_refutes_landing hbare hp
        (StreamAccum.notBoundary_of_col0 hc.not_boundary) hf ha hB.base hx hN.completedTail.1).elim
  have top : ∀ {l ks}, levelsOf p = l :: ks → l.width = p.col → (p.col : Int) ≤ p.currentIndent := fun h h' => by
    have := levelsOf_head_width hb hm h; omega
  have hln := (prop_step h0 hp hc hcc).2.1
  rcases hK with h | h | ⟨-, h | ⟨-, ⟨⟨_, h⟩, hw⟩ | ⟨hnm, hns, h⟩ | ⟨⟨_, h⟩, hw⟩⟩⟩
  · subst h; simp at hcc
  · subst h; simp at hcc
  · exact absurd hln h
  · exact run hw (.inr (top h rfl))
  · have lev' := fun h => (lev h).resolve_right (fun h => h.elim hnm hns)
    rcases h with (⟨_, _, _, _, _, _, hN | hS⟩ | ⟨a, hca, hz, had⟩ | ⟨hw, hg⟩ | ⟨-, -, h⟩) | h
    · exact lev' (node hN)
    · have := dangling_check_of_step h_ok hp
      unfold scanNextToken_checkDanglingNode at this
      rw [ha] at this
      cases hx : danglingNodePos? s with
      | none => exact absurd hx hS.2.1
      | some _ => rw [hx] at this; cases this
    · rcases hst with ⟨hN, -⟩ | ⟨r, -, -, hr0, q, d, hq, hs, hdc⟩ | ⟨-, -, h | h | h⟩
      · exact lev' (node hN)
      · have := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hdc
          ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hs.2.2
        rw [← hca.col_eq, hz] at this; omega
      · rw [← hca.col_eq] at h; omega
      · rw [← hca.col_eq] at h; omega
      · rw [had] at h; cases h.1
    · exact run hw (.inl hg)
    · exact absurd h hnm
    · exact lev' h
  · exact run hw (.inr (top h rfl))

/-- A property's step passed §9.2's bare-document check. -/
lemma bare_of_prop {input : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (h_ok : scanNextToken s = .ok (some t)) (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : ContentStep p t c) (hcc : c = '&' ∨ c = '!') (ht0 : t.flowLevel = 0) (h0 : s.flowLevel = 0) :
    scanNextToken_checkBareDocument p = .ok () := by
  have hl := propLast_of_prop hc.2.2 hcc
  obtain ⟨p', c', hp', hk⟩ := step_kind h_ok
  obtain ⟨rfl, rfl⟩ : p' = p ∧ c' = c := by simpa using hp'.symm.trans hp
  rcases hk with ⟨h, -⟩ | (⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩ | ⟨-, h⟩ | ⟨hG, hb, -⟩
  · subst h; simp at hcc
  · subst h; exact absurd hl (not_propLast_docStart _)
  · have := allow_false_of_propLast (path.step h_ok) hl
    rw [(DirectiveRuns.scanDocumentEnd_fields _ _ h).2.2.1] at this; cases this
  · have := flow_dispatch_open h ((adOf_flowLevel _).trans ((StreamAccum.preprocess_preserves_flowLevel _ _ _ hp).trans h0))
    omega
  · exact absurd hl (TPendingNode.not_propLast_dispatchBlock h.2)
  · exact (content_step_parts h_ok hp hG hb).1

/-- Every property's step the side asks leaves one of the four facts behind it. -/
lemma noColon_of_owed {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    ∀ {p t : ScannerState} {c : Char}, s.flowLevel = 0 → scanNextToken s = .ok (some t) →
      scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c → (c = '&' ∨ c = '!') →
      KeyOwed ⟨input.toList, 0⟩ s p t c → (PropStepClear input s → PropRunOwed s p c) → NoColon t := by
  have saved : ∀ {s p t : ScannerState} {c : Char}, ScanPrefix input s → s.flowLevel = 0 → scanNextToken s = .ok (some t) →
      scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c → (c = '&' ∨ c = '!') →
      KeyOwed ⟨input.toList, 0⟩ s p t c → p.simpleKeyAllowed = true → NoColon t := by
    intro s p t c path h0 h_ok hp hc hcc hK ha
    obtain ⟨k1, k2, -, -⟩ := prop_step h0 hp hc hcc
    have ht0 : t.flowLevel = 0 := (ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2).trans
      ((adOf_flowLevel p).trans ((StreamAccum.preprocess_preserves_flowLevel _ _ _ hp).trans h0))
    have h := noColon_saved path h0 h_ok hp hc hcc ha (bare_of_prop path h_ok hp hc hcc ht0 h0) hK
    have e1 : t.implicitValueLine = p.implicitValueLine :=
      (ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ hc.2.2).trans (adOf_ivl p)
    have e2 : t.docStartLine = p.docStartLine := by
      rw [ScannerCorrectness.dispatchContent_preserves_docStartLine _ _ _ hc.2.2]; split <;> rfl
    have e3 : t.indents = p.indents := by
      rw [IndentStackBase.dispatchContent_preserves_indents hc.2.2]; split <;> rfl
    obtain ⟨a, hca⟩ := corr_of_prefix path
    unfold NoColon at h ⊢
    rw [e1, e2, k2, scanNextToken_input hca h_ok, k1, ← TabIndentBridge.preprocess_input hp]
    exact h.imp_right (·.imp_right (·.imp_left (·.of_eq e3 (by rw [k1]))))
  induction path with
  | seed =>
    intro p t c h0 h_ok hp hc hcc hK _
    exact saved .seed h0 h_ok hp hc hcc hK (StreamAccum.preprocess_simpleKeyAllowed_mono (by
      unfold StreamBridge.scanSeed; split
      · simp only [ScannerState.consumeBOM, ScannerState.advance]
        repeat' split
        all_goals rfl
      · rfl) hp)
  | @step r s hr h ih =>
    intro p t c h0 h_ok hp hc hcc hK hR
    have path := hr.step h
    by_cases ha : p.simpleKeyAllowed = true
    · exact saved path h0 h_ok hp hc hcc hK ha
    have ha' : p.simpleKeyAllowed = false := by simpa using ha
    have hd := (ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1
    rcases stand path h0 hd with ⟨hN, hz⟩ | ⟨r', hS⟩ | ⟨-, h', -⟩
    · obtain ⟨a, hca⟩ := corr_of_prefix path
      have hnz : a.col ≠ 0 := fun h => ha (StreamAccum.preprocess_simpleKeyAllowed_mono (hz (hca.col_eq.symm.trans h)) hp)
      obtain ⟨_, _, _, h | ⟨rfl, -⟩, hw, -, hcb, he | he, -⟩ :=
        StreamAccum.preprocess_some_ssl_comments_anyCol s a p c hca hp
      · exact absurd (h.2.2.2 hnz (by
          unfold ScannerState.inFlow; rw [StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl)).2.2.1 ha
      · exact absurd (h.2.2.2 hnz (by
          unfold ScannerState.inFlow; rw [StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl)).2.2.1 ha
      · subst he
        obtain ⟨hw', h'⟩ := LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
        have := h' (((nodeRest_of_prefix path h0 hN hca).resolve_left hnz).across_whites hw
          (LineOpenGuard.head_of_peek hcb (StreamAccum.preprocess_some_peek hp)) hw')
        subst this; simp at hcc
      · rw [StreamAccum.preprocess_some_peek hp] at he; cases he
    · have hno := not_runOwed hS h0 hp hc hcc ha'
      have hln := (land_of_prop hS h0 hd hp ha').1
      obtain ⟨pr, h2, hr0, q, d, hq, hs, hdc⟩ := hS
      obtain rfl := hr.pred_unique pr h h2
      obtain ⟨-, -, hn, hk⟩ := prop_step hr0 hq hs hdc
      refine noColon_prop path h0 hn hk hp hc hcc h_ok hln (ih hr0 h hq hs hdc ?_ fun hcl => ?_)
      · exact Classical.byContradiction fun hx => hno (hR (.first hr h hr0 hq hs hdc hx))
      · exact Classical.byContradiction fun hx => hno (hR (.more hcl hr h hr0 hq hs hdc hx))
    · exact absurd (StreamAccum.preprocess_simpleKeyAllowed_mono h' hp) ha

/-- `SideAheadRest`, every input. -/
lemma sideAheadRest (input : String) : SideAheadRest input := by
  intro sc s' B h0 _ _ hK p c t hp hc h_ok ha hl hno
  obtain ⟨r, pr, h, hr0, q, d, hq, hs, hdc⟩ : ∃ r, PropStep input r s' := by
    rcases stand (B.2.2.1.step B.1) h0 ((ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1)
      with ⟨h, -⟩ | h | ⟨h, -⟩
    · exact absurd hl h.not_propLast
    · exact h
    · exact absurd hl h
  obtain rfl := B.2.2.1.pred_unique pr B.1 h
  obtain ⟨-, -, hn, hk⟩ := prop_step hr0 hq hs hdc
  obtain ⟨k1, k2⟩ := hK q d hq hs hdc
  exact aheadFree_of_noColon (pr.step h) h0 hn hk (noColon_of_owed pr hr0 h hq hs hdc k1 k2) p c t hp hc h_ok ha hl hno

end Tests.AdversarialInstantiation.P1017
