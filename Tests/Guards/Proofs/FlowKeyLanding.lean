/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-! The fold restores the saved key and the original levels at the matching close.
Retain the closing literal in the separator case so EOF cannot stand in for a
line break. The final colon either saves a new key or spends the inherited one. -/

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TokenEvents StreamBridge IndentStackCover
open PreprocessIndentStable ScannerCoupling ScannerPlainScalarValid ScannerCorrectness
namespace Tests.Guards.FlowKeyLanding
open CouplingBridge FlowAdjacency SurfaceSpan FlowKeyLift
/-- A failed content lift identifies a multiline scalar or a separator before the
collection's closing delimiter. In the latter case the delimiter rules out EOF. -/
def FlowContentResidue (n : Nat) (c : L4YAML.YamlContext) (s t : SurfPos) : Prop :=
  PlainResidue n c s t ∨ SingleResidue n s t ∨ DoubleResidue n s t ∨
    ∃ u ch, GLit ch u t ∧ SepResidue s u

lemma FlowContentResidue.breakBetween {n : Nat} {c : L4YAML.YamlContext} {s t : SurfPos}
    (h : FlowContentResidue n c s t) : BreakBetween s t := by
  rcases h with h | h | h | ⟨u, ch, close, sep⟩
  · exact plainResidue_break h
  · exact singleResidue_break h
  · exact doubleResidue_break h
  · exact breakBetween_extend_right (glit_suffix close)
      (sep.resolve_right (by cases close; simp [atEnd]))
lemma sequenceLift {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowSequence n c s s' ev) (hp : KeyPair c tc) :
    TFlowSequence 0 tc s s' ev ∨ ∃ u ch, GLit ch u s' ∧ SepResidue s u := by
  match h with
  | .empty _ _ _ _ _ _ hl1 hsep hl2 =>
    have ql1 := glit_suffix hl1
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowSequence.empty 0 tc _ _ _ _ hl1 hsep2 hl2)
    · exact Or.inr ⟨_, _, hl2, sepResidue_widen ql1 (List.suffix_refl _) hres⟩
  | .nonempty _ _ _ _ _ _ _ _ hl1 hsep hent hl2 =>
    have ql1 := glit_suffix hl1
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qent := tFlowSeqEntries_suffix hent
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · rcases tFlowSeqEntries_toKey hent hp.inFlow with hent2 | hres
      · exact Or.inl (TFlowSequence.nonempty 0 tc _ _ _ _ _ _ hl1 hsep2 hent2 hl2)
      · exact Or.inr ⟨_, _, hl2, sepResidue_widen (qsep.trans ql1) (List.suffix_refl _) hres⟩
    · exact Or.inr ⟨_, _, hl2, sepResidue_widen ql1 qent hres⟩
lemma mappingLift {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowMapping n c s s' ev) (hp : KeyPair c tc) :
    TFlowMapping 0 tc s s' ev ∨ ∃ u ch, GLit ch u s' ∧ SepResidue s u := by
  match h with
  | .empty _ _ _ _ _ _ hl1 hsep hl2 =>
    have ql1 := glit_suffix hl1
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · exact Or.inl (TFlowMapping.empty 0 tc _ _ _ _ hl1 hsep2 hl2)
    · exact Or.inr ⟨_, _, hl2, sepResidue_widen ql1 (List.suffix_refl _) hres⟩
  | .nonempty _ _ _ _ _ _ _ _ hl1 hsep hent hl2 =>
    have ql1 := glit_suffix hl1
    have qsep := gopt_suffix (fun _ _ => sSeparate_suffix) hsep
    have qent := tFlowMapEntries_suffix hent
    rcases sepOpt_toKey hp hsep with hsep2 | hres
    · rcases tFlowMapEntries_toKey hent hp.inFlow with hent2 | hres
      · exact Or.inl (TFlowMapping.nonempty 0 tc _ _ _ _ _ _ hl1 hsep2 hent2 hl2)
      · exact Or.inr ⟨_, _, hl2, sepResidue_widen (qsep.trans ql1) (List.suffix_refl _) hres⟩
    · exact Or.inr ⟨_, _, hl2, sepResidue_widen ql1 qent hres⟩
lemma contentLift {ev : List Event} {n : Nat} {c tc : L4YAML.YamlContext} {s s' : SurfPos}
    (h : TFlowContent n c s s' ev) (hp : KeyPair c tc) :
    TFlowContent 0 tc s s' ev ∨ FlowContentResidue n c s s' := by
  match h with
  | .plain _ _ _ _ hpl =>
    rcases plain_toKey hp hpl with hpl2 | hres
    · exact Or.inl (TFlowContent.plain 0 tc _ _ hpl2)
    · exact Or.inr (.inl hres)
  | .flowSeq _ _ _ _ _ hfs =>
    rcases sequenceLift hfs hp with hfs2 | hres
    · exact Or.inl (TFlowContent.flowSeq 0 tc _ _ _ hfs2)
    · exact Or.inr (.inr (.inr (.inr hres)))
  | .flowMap _ _ _ _ _ hfm =>
    rcases mappingLift hfm hp with hfm2 | hres
    · exact Or.inl (TFlowContent.flowMap 0 tc _ _ _ hfm2)
    · exact Or.inr (.inr (.inr (.inr hres)))
  | .singleQ _ _ _ _ hsq =>
    rcases singleQuoted_toKey hp hsq with hsq2 | hres
    · exact Or.inl (TFlowContent.singleQ 0 tc _ _ hsq2)
    · exact Or.inr (.inr (.inl hres))
  | .doubleQ _ _ _ _ hdq =>
    rcases doubleQuoted_toKey hp hdq with hdq2 | hres
    · exact Or.inl (TFlowContent.doubleQ 0 tc _ _ hdq2)
    · exact Or.inr (.inr (.inr (.inl hres)))
lemma blockLift {n : Nat} {s s' : SurfPos} {ev : List Event}
    (h : TFlowContent n .flowOut s s' ev) :
    TFlowContent 0 .blockKey s s' ev ∨ FlowContentResidue n .flowOut s s' :=
  contentLift h (Or.inl ⟨rfl, rfl⟩)

/-- The key can start before the opening bracket when it carries properties.
Keep their events, and use the closing delimiter to discharge the EOF case. -/
lemma sameLine {start : SurfPos} {p sc : ScannerState} {ks : List FrameLevel}
    (closed : FlowClosedR (FlowKeyRoute start p p.col ks) start sc)
    (input : sc.input = p.input) (slot : sc.simpleKey = p.simpleKey) (same : p.line = sc.line) :
    TKeyFramesOn false ks start sc := by
  obtain ⟨sp_base, sp_tok, _, _, _, evs, _, hS, route, cnt, hct, gate, -, nd, -, hb, fb, -⟩ := closed
  obtain ⟨corr, saved, col, -, key, blk, ec, eb, ep, events, stream, head, free, entry⟩ := route
  rcases blockLift cnt with hk | res
  · refine ⟨blk, sp_tok, key, sp_tok, p.col, ec, eb, ep ++ evs,
      ⟨stream, by rw [hS.events, ← List.append_assoc, events]; simp⟩, hct, fun ind hw => ?_, .nil _,
      fun _ => gate, entry, fun e h => free e (fb e h), by rw [slot, saved],
      by rw [slot, col], nd, hb.base, hb.mono, nofun⟩
    rcases head with ⟨rfl, rfl⟩ | ⟨_, hp, sep⟩
    · exact .jsonKey _ _ _ _ (.content _ _ _ _ _ hk)
        (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw)
    · exact .jsonKey _ _ _ _ (.propsContent 0 .blockKey _ _ _ _ _ _ hp sep nofun hk)
        (L4YAML.Proofs.ScalarProduction.gstar_sswhite_to_gopt_sep hw)
  · exact absurd res.breakBetween (not_breakBetween_of_line corr hct input (by omega))

lemma flow_close_col {s t : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some t))
    (peek : s.peek? = some c) (zero : t.flowLevel = 0) : t.col ≠ 0 := by
  have after (tok : YamlToken) (hc : c = ']' ∨ c = '}') : (s.emit tok).advance.col ≠ 0 := by
    unfold ScannerState.peek? at peek
    split at peek
    · rename_i lt
      have he := Option.some.inj peek
      rw [advance_col_non_newline (s.emit tok) (show s.offset < s.inputEnd from lt)
        (by change ¬ (String.Pos.Raw.get s.input ⟨s.offset⟩ == '\n') = true
            rw [he]; rcases hc with rfl | rfl <;> decide)
        (by change ¬ (String.Pos.Raw.get s.input ⟨s.offset⟩ == '\r') = true
            rw [he]; rcases hc with rfl | rfl <;> decide)]
      omega
    · contradiction
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp only [Except.ok.injEq, Option.some.injEq] at h; subst t
    rw [ScannerContracts.scanFlowSequenceStart_flowLevel] at zero
    omega
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [Except.ok.injEq, Option.some.injEq] at h; subst t
            exact after .flowSequenceEnd (.inl (by simp_all))
    · split at h
      · simp only [Except.ok.injEq, Option.some.injEq] at h; subst t
        rw [ScannerContracts.scanFlowMappingStart_flowLevel] at zero
        omega
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · simp only [Except.ok.injEq, Option.some.injEq] at h; subst t
                exact after .flowMappingEnd (.inr (by simp_all))
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i _ _ _ h_entry
                simp only [Except.ok.injEq, Option.some.injEq] at h; subst t
                have hn : s.flowLevel ≠ 0 := by simp_all
                rw [ScannerFlowCollection.scanFlowEntry_preserves_flowLevel s _ h_entry] at zero
                contradiction
          · simp at h

/-- A depth change keeps the prepared indentation stack. -/
lemma flow_boundary {s t : ScannerState} (h : scanNextToken s = .ok (some t))
    (changeLevel : s.flowLevel ≠ t.flowLevel) :
    ∃ p c, scanNextToken_preprocess s = .ok (some (p, c)) ∧
      t.indents = p.indents ∧ (t.flowLevel = 0 → t.col ≠ 0) := by
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  rename_i p c hp
  refine ⟨p, c, hp, ?_⟩
  have level := preprocess_preserves_flowLevel s p c hp
  have keep : t.flowLevel = p.flowLevel →
      t.indents = p.indents ∧ (t.flowLevel = 0 → t.col ≠ 0) := by
    intro hl
    exact absurd (level.symm.trans hl.symm) changeLevel
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h <;> (try (simp at h; done))
  split at h
  · rename_i _ hd
    simp only [Except.ok.injEq, Option.some.injEq] at h
    subst h
    exact keep (dispatchStructural_preserves_flowLevel _ _ _ hd)
  · split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    split at h <;> (try (simp at h; done))
    split at h
    · rename_i _ hd
      simp only [Except.ok.injEq, Option.some.injEq] at h
      subst h
      exact ⟨(FlowIndentStable.dispatchFlowIndicators_preserves_indents hd).trans (by split <;> rfl),
        flow_close_col hd (by have pk := preprocess_some_peek hp; split <;> exact pk)⟩
    · split at h <;> (try (simp at h; done))
      split at h
      · rename_i _ hd
        simp only [Except.ok.injEq, Option.some.injEq] at h
        subst h
        exact keep ((dispatchBlockIndicators_preserves_flowLevel _ _ _ hd).trans (by split <;> rfl))
      · split at h <;> (try (simp at h; done))
        split at h <;> (try (simp at h; done))
        rename_i _ hd
        simp only [Except.ok.injEq, Option.some.injEq] at h
        subst h
        exact keep ((dispatchContent_preserves_flowLevel _ _ _ hd).trans (by split <;> rfl))
/-- A fresh block save records the whole opening position. -/
lemma flowKey_fresh {sc p : ScannerState} {c : Char}
    (pre : scanNextToken_preprocess sc = .ok (some (p, c)))
    (nf : p.inFlow = false) (fresh : p.simpleKeyAllowed = true) :
    p.simpleKey.possible = true ∧ p.simpleKey.pos = p.currentPos := by
  obtain ⟨u, _, _, rfl, _⟩ := EntryBoundaryLayout.preprocess_save_elim pre
  rw [CloseStaleExplicitKey.closeStaleExplicitKey_inFlow, EntryBoundaryLayout.saveSimpleKey_inFlow] at nf
  rw [CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_allowed] at fresh
  rw [CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey, CloseStaleExplicitKey.closeStaleExplicitKey_currentPos]
  unfold saveSimpleKey
  rw [ite_eq_right (by simp [nf]), ite_eq_left fresh]
  exact ⟨rfl, rfl⟩

/-- Without a new save, the key was strictly behind the cursor before the whitespace walk. -/
lemma colon_inherits {sc q : ScannerState}
    (pre : scanNextToken_preprocess sc = .ok (some (q, ':')))
    (reuse : q.simpleKeyAllowed = false) (b : ScanBundle sc) (live : sc.simpleKey.possible = true) :
    q.simpleKey = sc.simpleKey ∧ q.simpleKey.pos.offset < q.offset := by
  have eq : q.simpleKey = sc.simpleKey := by
    obtain ⟨u, w, skip, rfl, cases⟩ := EntryBoundaryLayout.preprocess_save_elim pre
    rw [CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_allowed] at reuse
    rw [CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey, (saveSimpleKey_stale reuse).1]
    have hk := ScannerCorrectness.skipToContent_preserves_simpleKey sc w skip
    rcases cases with rfl | rfl
    · exact hk
    · exact (ScannerCorrectness.unwindIndents_preserves_simpleKey _ _).trans hk
  refine ⟨eq, ?_⟩
  rw [eq]
  exact Nat.lt_of_lt_of_le (b.kbc.1 live) (ScannerCorrectness.preprocess_offset_ge _ _ _ pre)
open L4YAML.Proofs.EntryBoundaryLayout L4YAML.Proofs.CloseStaleExplicitKey in
/-- A block landing that kept the save flag saved its key at the cursor. -/
lemma saved_offset_of_allowed {sc p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hn : p.inFlow = false) (ha : p.simpleKeyAllowed = true) :
    p.simpleKey.pos.offset = p.offset := by
    obtain ⟨s, _, _, hs, _⟩ := preprocess_save_elim hp
    have nf : s.inFlow = false := by
      rw [← saveSimpleKey_inFlow s, ← closeStaleExplicitKey_inFlow, ← hs]
      exact hn
    have a : s.simpleKeyAllowed = true := by
      cases h : s.simpleKeyAllowed with
      | true => rfl
      | false =>
        rw [hs, closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_id_of_not_allowed h, h] at ha
        contradiction
    obtain ⟨-, ho, he⟩ := saveSimpleKey_fresh_block a nf
    rw [hs, closeStaleExplicitKey_simpleKey, closeStaleExplicitKey_offset, ho, he]

/-- A line start at the park is armed. Crossing a break re-arms the save.
Otherwise the landing has the park's positive column in addition to the
white run, so that run cannot reach back to column zero inside the suffix. -/
lemma landing_saved {sc p : ScannerState} {c : Char} (h : LineStartLanding sc p)
    (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hn : p.inFlow = false) (ha : sc.col = 0 → sc.simpleKeyAllowed = true) :
    p.simpleKey.pos.offset = p.offset := by
  obtain ⟨s, t, l, hs, ht, h0, hsub, hw⟩ := h
  by_cases hz : s.col = 0
  · exact (L4YAML.Proofs.EntryBoundaryLayout.preprocess_saved_key_at_cursor
      (ha (hs.col_eq.symm.trans hz)) hn hp).2
  obtain ⟨m, w, u, hd, hr, -, hu, hk, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol sc s p c hs hp
  rcases hd with ⟨-, -, -, hsave⟩ | ⟨rfl, -⟩
  · exact saved_offset_of_allowed hp hn (hsave hz hn).2.2.1
  obtain rfl := ScannerSurfCorr_unique hu ht
  obtain rfl := hk.resolve_right (by rw [L4YAML.Proofs.StreamAccum.preprocess_some_peek hp]; simp)
  obtain ⟨xs, hx, cx⟩ := whites_chars_col hw
  obtain ⟨ys, hy, cy⟩ := whites_chars_col hr
  have hlen := hsub.length_le
  rw [hx, hy, List.length_append, List.length_append] at hlen
  omega

/-- What the close supplies. A live implicit colon proves the line equality
it needs, so the caller does not have to establish it separately. -/
def FlowKeyResult (start : SurfPos) (p sc : ScannerState) (ks : List FrameLevel) : Prop :=
  (p.line = sc.line → TKeyFramesOn false ks start sc) ∧
    ∀ {q next : ScannerState}, scanNextToken_preprocess sc = .ok (some (q, ':')) →
      IndicatorStep q next ':' →
      q.currentIndent < (q.col : Int) → (∀ l, q.explicitKeyLine = some l → l = q.line) →
      ((levelsOf sc = ks ∧ q.currentIndent < (p.col : Int)) ∨
       (levelsOf sc = FrameLevel.map p.col :: ks ∧ (p.col : Int) = q.currentIndent)) →
      -- item 879: the frames stand over the marked levels; the caller rides the pending bits
      Unpend (FrameLevel.map q.simpleKey.pos.col :: ks) (pendLevels next) →
      (q.simpleKeyAllowed = true ∧ q.simpleKey.pos = q.currentPos) ∨
      (TKeyFramesOn false ks start sc ∧ TFrames0At start sc next ∧
       (scanNextToken sc = .ok (some next) → TFrames0 start next) ∧
       p.simpleKey.possible = true ∧ p.simpleKey.pos.col = p.col ∧ p.simpleKey.pos.line = p.line ∧
       q.simpleKey.pos.line = q.line ∧ q.simpleKey.pos.offset < q.offset)

/-- A successful implicit colon confirms the saved key. Both cursor lines and the
strict offset follow from the executed steps, including whitespace before the colon. -/
lemma flowKey_confirmed {start : SurfPos} {p sc q next : ScannerState} {ks : List FrameLevel}
    (closed : FlowClosedR (FlowKeyRoute start p p.col ks) start sc)
    (input : sc.input = p.input) (slot : sc.simpleKey = p.simpleKey) (zero : sc.flowLevel = 0)
    (pre : scanNextToken_preprocess sc = .ok (some (q, ':'))) (hc : IndicatorStep q next ':')
    (reuse : q.simpleKeyAllowed = false) (explicit : ∀ l, q.explicitKeyLine = some l → l = q.line) :
    TKeyFramesOn false ks start sc ∧ p.simpleKey.pos.line = p.line ∧
      q.simpleKey.pos.line = q.line ∧ q.simpleKey.pos.offset < q.offset := by
  obtain ⟨_, _, _, _, _, _, _, -, ⟨-, saved, -, openLine, -⟩, -, -, -, -, -, -, b, -⟩ := id closed
  obtain ⟨inherited, lt⟩ := colon_inherits pre reuse b (by rw [slot, saved])
  have nf : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ pre, zero]
    rfl
  have line := colon_key_line hc nf (by rw [inherited, slot, saved]) (fun l h => .inl (explicit l h))
  have frames := keyFrames_of_flowClosed_colon closed zero input slot pre hc (fun l h => .inl (explicit l h)) (Nat.ne_of_lt lt)
  exact ⟨frames, openLine, line, lt⟩

lemma bundle_inside {start : SurfPos} {p sc : ScannerState} {ks : List FrameLevel}
    (inv : FlowKeyInv start p p.col ks sc) : ScanBundle sc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, b, -⟩ := inv.1
  exact b

/-- Any number of interior steps, with no nesting bound. -/
lemma flowKey_of_steps {ks : List FrameLevel} {start : SurfPos}
    {p : ScannerState} {c : Char} (s : Nat → ScannerState) (n : Nat)
    (steps : ∀ i, i ≤ n + 1 → scanNextToken (s i) = .ok (some (s (i+1))))
    (h0 : (s 0).flowLevel = 0)
    (inside : ∀ i, i ≤ n → 1 ≤ (s (i+1)).flowLevel)
    (close : (s (n+2)).flowLevel = 0)
    (pre : scanNextToken_preprocess (s 0) = .ok (some (p, c)))
    (entry : KeyEntry start (s 0) p ks)
    (sd : SDepth0 start (s 0)) (b : ScanBundle (s 0)) (hd : (s 0).directivesPresent = false) :
    FlowKeyResult start p (s (n+2)) ks ∧
      levelsOf (s (n+2)) = levelsOf p ∧ (s (n+2)).simpleKey = p.simpleKey := by
  obtain ⟨_, _, _, _, stream, -⟩ := id entry

  have walk : ∀ i, i ≤ n → FlowKeyInv start p p.col ks (s (i+1)) ∧ levelsOf (s (i+1)) = levelsOf p := by
    intro i
    induction i with
    | zero =>
      intro hi
      have step := steps 0 (Nat.zero_le _)
      exact ⟨(flowKeyOpen_of_keyEntry stream sd b step h0 (inside 0 hi) pre
        (fun _ => entry)).resolve_right (by simp [hd]), levelsOf_flow_open step h0 (inside 0 hi) pre⟩
    | succ i ih =>
      intro hi
      obtain ⟨inv, levels⟩ := ih (by omega)
      have step := steps (i+1) (by omega)
      have pos := inside i (by omega)
      exact ⟨(flowKey_fold_step step pos inv).1 (inside _ hi),
        (levelsOf_flow_step step pos (walkKept_of_flow_step (bundle_inside inv) step pos)).trans levels⟩
  obtain ⟨inv, levels⟩ := walk n (Nat.le_refl _)
  have last := steps (n+1) (Nat.le_refl _)
  have pos := inside n (Nat.le_refl _)
  have closed := (flow_fold_step start _ _ last pos inv.1).2 close
  obtain ⟨input, slot⟩ := (flowKeyBase_step last pos inv.1 inv.2).2 close
  have eq := (levelsOf_flow_step last pos (walkKept_of_flow_step (bundle_inside inv) last pos)).trans levels
  refine ⟨⟨sameLine closed input slot, ?_⟩, eq, slot⟩
  intro q v hp hc right explicit place ride
  obtain ⟨_, _, -, -, nz⟩ := flow_boundary last (by rw [close]; omega)
  have nf : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, close]
    rfl
  cases reuse : q.simpleKeyAllowed with
  | true => exact .inl ⟨rfl, (flowKey_fresh hp nf reuse).2⟩
  | false =>
    obtain ⟨key, openLine, keyLine, lt⟩ := flowKey_confirmed closed input slot close hp hc reuse explicit
    obtain ⟨_, _, _, _, _, _, _, -, ⟨-, saved, col, -, -⟩, -, corr, -, -, -, -, bundle, -⟩ := closed
    have inherited := (colon_inherits hp reuse bundle (by rw [slot, saved])).1
    have kept : KeyKept q := fun l h => .inl (explicit l h)
    have walkC := colonWalk_of_step bundle close hp hc
    have poss : q.simpleKey.possible = true := by rw [inherited, slot, saved]
    suffices frames : TFrames0At start (s (n+2)) v from
      .inr ⟨key, frames, fun ok => frames.back (docFree_back corr ok hp (hc.not_boundary hp)),
        saved, col, openLine, keyLine, lt⟩
    apply (keyColon_of_keyFramesOn (L := ks) key close bundle.akpi hp hc keyLine (Nat.ne_of_lt lt) ?_ ride bundle.sound).resolve_right
    · exact fun h => (Nat.ne_of_lt lt) (landing_saved h hp nf (fun hz => absurd hz (nz close)))
    rcases place with ⟨push, gt⟩ | ⟨keep, atcol⟩
    · rw [← push]
      exact levelsOf_open_keyColon hp hc nf bundle.base right (by rw [inherited, slot, col]; exact gt) poss kept walkC
    · exact levelsOf_shut_keyColon hp hc nf right poss (by rw [inherited, slot, col]; exact atcol)
        kept bundle.base bundle.mono walkC (Or.inl (by rw [inherited, slot, col]; exact keep))
end Tests.Guards.FlowKeyLanding
