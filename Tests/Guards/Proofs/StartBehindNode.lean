/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.StartRestSplit
public import Tests.Guards.Proofs.OwedAliasStep

/-!
# `StartBehindNode a`, the front of its proof (item 1041)

Item 1040 split `StartRestSplit.StartBehindNode a` into five statements, S0 to S4.  This file proves the parts of S1
and S3 that are computations of `rewind`, and names what they still take as premises.  **`StartBehindNode a` is not
proved and no leaf is paid.**

* `behind_closer` (S1, outside flow): behind `]` or `}` the start is the state in front.  Unlike behind an
  indicator (`OwedStart.head_plain`), the head in front reads the saved key and the state `rewind` builds has
  none, so the key's alternative is refuted (`cursor_keyless`), on the premise `hno` that no `:` of that key is
  read where one is saved on the line (the guard is item 1051's, which proves `hno` for all seven arms).  `no_colon` proves `hno` where the step's character is no blank, no break, no `#` and no `:`, which
  `behind_closer_named` spends for the six arms that name their character.
* `rewind_body` (S3, the computation): behind a scalar or an alias `rewind` answers the tokens in front at the
  start of the pushed token's line, on the line premise as item 1040 restated it.
* `content_pos`: the pushed token stands where preprocessing stopped, so the line premise reads `p.line`.

* `behindCloser_of_prefix`: the cursor is one byte behind a last `]` or `}` at every state of a scan (the
  library's `StepFacts.Behind` has no closers), which discharges `behind_closer`'s `ho`.

**Still premises** (item 1041's log entry prices them): `hno` for a plain scalar, which may start at `:` on a
later line (`a: [b]⏎:c: d` is a member); the line premise itself, a fact of the grammar; S0; a closer inside flow.

**Rule 8.**  `i` is the input; `s`, `s'`, `p` are scanner states and `c` the character `p` stands at; `L₀`, `v`
project `s.tokens`, `N`, `T` the tokens the step adds; `a` names the obligation's arm; `k`, `b`, `e` are the
column, end and events of a grammar reading at the cursor.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.StartBehindNode
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf step_kind)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)
open L4YAML.Tests.Guards.StartRestSplit
open L4YAML.Tests.Guards.CursorReplayAgreement (cursorOf_of_prefix)
open L4YAML.Proofs.DirectiveRuns (vals toks)
open L4YAML.Tests.Guards.PositionalStepProofs (step_arms structural_elim)

/-- Behind a finished node outside flow, a cursor that reads no `:` of the saved key is the cursor of the six fields. -/
lemma cursor_keyless {i : String} {s : ScannerState} {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v])
    (hv : finished v.val = true) (hf : s.flowLevel = 0)
    (hno : ∀ b e, ¬ (keyOk s = true ∧ ColonVal s.simpleKey.pos.col (surf i s) b e)) (hC : Cursor i s) : Cursor i (OwedStart.core s) := by
  obtain ⟨hp, hpk⟩ := L4YAML.Tests.Guards.OwedStepFacts.park_finished hl hv
  have ht : ∀ ls, Tails i (OwedStart.core s) ls = Tails i s ls := OwedHere.tails_congr (fun _ => rfl)
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  refine ⟨fin, ev, ?_, hfin⟩
  rw [show levelsOf (OwedStart.core s) = levelsOf s from rfl, ht, show surf i (OwedStart.core s) = surf i s from rfl]
  cases hC; rename_i m e₁ e₂ hH hT
  refine .mk _ _ _ _ _ ?_ hT
  have e1 : propsOf (OwedStart.core s) = propsOf s := rfl
  have e2 : parkOf (OwedStart.core s) = parkOf s := rfl
  have hfc : (OwedStart.core s).flowLevel = 0 := hf
  simp only [OwedStatement.Head, hf, hfc, ↓reduceIte, BlockHead, e1, e2, hp, hpk] at hH ⊢
  cases hH with
  | left _ _ _ h => exact .left _ _ _ h
  | right _ _ _ h => exact (hno _ _ h).elim

/-- **S1, outside flow**: behind a closed flow collection the start is the state in front, given that the cursor
stands one byte behind the closer and reads no `:` of the saved key. -/
lemma behind_closer {a : Arm} (hm : a ∈ OwedStart.content) {i : String} {s p s' : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hO : Owed i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : a.At p c s') {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v])
    (hv : v.val = .flowSequenceEnd ∨ v.val = .flowMappingEnd) (hf : s.flowLevel = 0)
    (ho : s.offset = v.pos.offset + 1) (hno : ∀ b e, ¬ (keyOk s = true ∧ ColonVal s.simpleKey.pos.col (surf i s) b e)) :
    Field.start.Holds i s' := by
  intro hpend
  obtain ⟨N, T, ht, hr', hT, hfl, hfs⟩ := OwedStart.content_step hm hpre ha
  have hfin : finished v.val = true := by rcases hv with h | h <;> rw [h] <;> rfl
  have hv' : isReal v = true ∧ v.val.isNodeProperty = false := by
    rcases hv with h | h <;> simp [isReal, h, YamlToken.isNodeProperty]
  have hR : realToks s = v :: L₀.reverse.filter isReal := by simp [realToks, hl, hv'.1]
  have hk : target s' = (L₀.filter isReal).length + 1 := by
    rw [OwedStart.target_push hr' hT, hR, List.dropWhile_cons_of_neg (by simp [hv'.2])]; simp
  have hcut : cutAt s'.tokens.toList (target s') = L₀ ++ [v] := by
    rw [ht, hl, hk]; simpa using OwedStart.cutAt_all (N ++ [T]) hv'.1 L₀
  have hoff : OwedStart.startOff s'.tokens.toList (L₀ ++ [v]) v = some s.offset := by
    rcases hv with h | h <;> simp [OwedStart.startOff, h, ho]
  have hrw : rewind i s' = some (OwedStart.startAt i s' (L₀ ++ [v]) s.offset) := by
    have hp' : ¬ target s' = (realToks s').length := hpend
    rw [OwedStart.rewind_eq]; simp [hp', hcut, hoff]
  refine ⟨_, hrw, ?_⟩
  have htok : (L₀ ++ [v]).toArray = s.tokens := by rw [← hl]
  have e : OwedStart.core (OwedStart.startAt i s' (L₀ ++ [v]) s.offset) = OwedStart.core s :=
    OwedStart.core_eq htok rfl (by show (cursorOf i s.offset).2 = s.col; rw [cursorOf_of_prefix path])
      (by unfold OwedStart.startAt; dsimp only; rw [htok]; exact (OwedStart.indents_of_replay hO.indents).symm) hfl hfs
  rw [OwedStart.cursor_of_head (OwedStart.head_core rfl), e]
  exact cursor_keyless hl hfin hf hno hO.here

/-- **S3, the computation**: behind a scalar or an alias, `rewind` answers the tokens in front at the start of the
pushed token's line, when that is a later line than the node's. -/
lemma rewind_body {i : String} {s s' : ScannerState} {L₀ N : List PT} {v T : PT}
    (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val.isNodeBody = true)
    (ht : s'.tokens.toList = s.tokens.toList ++ (N ++ [T])) (hr' : realToks s' = T :: realToks s)
    (hT : T.val.isNodeProperty = true ∨ T.val.isNodeBody = true) (hline : v.pos.line < T.pos.line)
    (hpend : Pending s') :
    rewind i s' = some (OwedStart.startAt i s' (L₀ ++ [v]) (T.pos.offset - T.pos.col)) := by
  have hv' : isReal v = true ∧ v.val.isNodeProperty = false := by
    cases h : v.val <;> simp [h, YamlToken.isNodeBody] at hv <;> simp [isReal, h, YamlToken.isNodeProperty]
  have hTr : isReal T = true := by
    rcases hT with h | h <;> cases hx : T.val <;> simp [hx, YamlToken.isNodeBody, YamlToken.isNodeProperty] at h <;>
      simp [isReal, hx]
  have hR : realToks s = v :: L₀.reverse.filter isReal := by simp [realToks, hl, hv'.1]
  have hN : N.filter isReal = [] := by
    have h := hr'
    rw [OwedHere.realToks_append ht] at h
    simp only [List.reverse_append, List.reverse_singleton, List.filter_cons, hTr, ↓reduceIte, List.cons_append,
      List.cons.injEq, true_and, List.nil_append] at h
    have hlen := congrArg List.length h
    simp only [List.length_append, Nat.add_eq_right, List.length_eq_zero_iff, List.filter_reverse,
      List.reverse_eq_nil_iff] at hlen
    exact hlen
  have hk : target s' = (L₀.filter isReal).length + 1 := by
    rw [OwedStart.target_push hr' hT, hR, List.dropWhile_cons_of_neg (by simp [hv'.2])]; simp
  have hcut : cutAt s'.tokens.toList (target s') = L₀ ++ [v] := by
    rw [ht, hl, hk]; simpa using OwedStart.cutAt_all (N ++ [T]) hv'.1 L₀
  have hfind : ((s'.tokens.toList).drop (L₀ ++ [v]).length).find? isReal = some T := by
    rw [ht, hl, List.drop_left, List.find?_append, List.find?_eq_none.2 (fun t ht => by
      have := List.filter_eq_nil_iff.1 hN t ht; simpa using this)]
    simp [hTr]
  have hoff : OwedStart.startOff s'.tokens.toList (L₀ ++ [v]) v = some (T.pos.offset - T.pos.col) := by
    unfold OwedStart.startOff
    rw [hfind]
    cases h : v.val <;> simp [h, YamlToken.isNodeBody] at hv <;> simp [hline]
  have hp' : ¬ target s' = (realToks s').length := hpend
  rw [OwedStart.rewind_eq]; simp [hp', hcut, hoff]

/-- **R4**: the token a content arm pushes stands where preprocessing stopped. -/
lemma content_pos {a : Arm} (hm : a ∈ OwedStart.content) {s p s' : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') :
    ∃ N T, s'.tokens.toList = s.tokens.toList ++ (N ++ [T]) ∧ realToks s' = T :: realToks s ∧
      (T.val.isNodeProperty = true ∨ T.val.isNodeBody = true) ∧
      T.pos.line = p.line ∧ T.pos.offset = p.offset ∧ T.pos.col = p.col := by
  have hc : scanNextToken_dispatchContent (adOf p) c = .ok s' := by
    cases a <;> first | exact ha.2 | exact ha.2.2 | exact absurd hm (by decide)
  obtain ⟨N, hN, hreal⟩ := OwedStart.toks_preprocess hpre
  obtain ⟨tk, htk, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hc
  have had : (adOf p).tokens = p.tokens ∧ (adOf p).currentPos = p.currentPos := by
    unfold adOf; split <;> exact ⟨rfl, rfl⟩
  have ht : s'.tokens.toList = s.tokens.toList ++ (N ++ [⟨p.currentPos, tk, p.currentPos⟩]) := by
    rw [hpush, had.1, had.2]; simp [hN]
  have hT : isReal (⟨p.currentPos, tk, p.currentPos⟩ : PT) = true := by
    rcases htk with h | h <;> cases tk <;> simp [YamlToken.isNodeBody, YamlToken.isNodeProperty] at h <;> rfl
  refine ⟨N, _, ht, ?_, htk.symm, rfl, rfl, rfl⟩
  have hN0 : N.filter isReal = [] := List.filter_eq_nil_iff.2 fun t hm => by simpa using hreal t hm
  rw [OwedHere.realToks_append ht]; simp [hN0, hT]

/-- **R2, away from `:`**: where preprocessing stops at a character that is no blank, no break, no `#` and no `:`,
the cursor in front reads no `:` of an implicit key. -/
lemma no_colon {i : String} {s p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : ¬(c = ' ' ∨ c = '\t') ∧ ¬(c = '\n' ∨ c = '\r') ∧ c ≠ '#') (hcol : c ≠ ':') (k : Nat) (b : SurfPos)
    (e : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event) : ¬ ColonVal k (surf i s) b e := by
  intro h
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  obtain ⟨u, kk, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s _ _ hpre
  obtain ⟨q, hq, hs⟩ := L4YAML.Tests.Guards.OwedStepFacts.skipToContentLoop_skip s sp _ kk hcorr (Nat.le_refl _) hsk
  have huk : u.peek? = kk.peek? := by
    rcases hu with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ColFloor.unwindIndents_peek _ _
  rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,
    L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek, huk] at hpk
  rcases hs with hs | hn | hh
  · obtain ⟨r, hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars kk q _ hq hpk
    have hstop : skipSep q = q := skipSep_stop (by unfold SepStop; rw [hr]; exact hc)
    obtain ⟨a, ha⟩ : ∃ a, a = surf i s := ⟨_, rfl⟩
    rw [← ha] at h
    cases h; rename_i hl _
    obtain ⟨⟨m, ho, hcv⟩, -⟩ := hl
    cases hcv; rename_i r' col hv
    have h2 : skipSep a = ⟨':' :: r', col⟩ := by
      cases ho with
      | none => exact skipSep_stop (s := ⟨':' :: r', col⟩) (by simp [SepStop])
      | some _ hs' => rw [sepInLine_skip hs']; exact skipSep_stop (s := ⟨':' :: r', col⟩) (by simp [SepStop])
    rw [ha, L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcorr, ← hs, hstop] at h2
    rw [h2] at hr
    exact hcol (List.cons.inj hr).1.symm
  · rw [hn] at hpk; cases hpk
  · rw [hh] at hpk; exact hc.2.2 (by simpa using hpk.symm)

/-- **R1's invariant**: behind a last token `]` or `}` the cursor is one byte behind it. -/
def BehindCloser (s : ScannerState) : Prop := ∀ L v, s.tokens.toList = L ++ [v] →
  (v.val = .flowSequenceEnd ∨ v.val = .flowMappingEnd) → s.offset = v.pos.offset + 1

lemma BehindCloser.of_vals {s : ScannerState} {l : List YamlToken} {t : YamlToken} (h : vals s = l ++ [t])
    (ht : t ≠ .flowSequenceEnd ∧ t ≠ .flowMappingEnd) : BehindCloser s := fun L v hl hv => by
  have h' : vals s = L.map (·.val) ++ [v.val] := by simp [vals, toks, hl]
  have he : v.val = t := by simpa using (List.append_inj' (h'.symm.trans h) rfl).2
  rcases hv with hv | hv
  · exact absurd (he ▸ hv) ht.1
  · exact absurd (he ▸ hv) ht.2

lemma BehindCloser.of_lastPlain {s : ScannerState} (h : LastPlain s) : BehindCloser s := fun L w hl hw => by
  obtain ⟨l, v, m, hv, hm, hr, hf, -⟩ := h
  have hlast : (l ++ v :: m).getLast? = some w.val := by rw [← hv]; simp [vals, toks, hl]
  rcases List.eq_nil_or_concat m with rfl | ⟨m', x, rfl⟩
  · have : v = w.val := by simpa using hlast
    subst this; rcases hw with hw | hw <;> rw [hw] at hf <;> cases hf
  · have : x = w.val := by
      rw [show l ++ v :: m'.concat x = (l ++ v :: m') ++ [x] by simp, List.getLast?_concat] at hlast
      exact Option.some.inj hlast
    have hx := hm x (by simp)
    subst this; rcases hw with hw | hw <;> rw [hw] at hx <;> cases hx

lemma BehindCloser.emit {q s' : ScannerState} {t : YamlToken} {c : Char} (hpk : q.peek? = some c)
    (hc : c.utf8Size = 1) (h1 : c ≠ '\n') (h2 : c ≠ '\r') (ht : s'.tokens = (q.emit t).advance.tokens)
    (ho : s'.offset = (q.emit t).advance.offset) : BehindCloser s' := fun L v hl _ => by
  obtain ⟨ho', -, -, htok⟩ := L4YAML.Proofs.StepFacts.advance_at (s := q.emit t) hpk h1 h2
  rw [ht, htok] at hl
  have hl' : q.tokens.toList ++ [⟨q.currentPos, t, q.currentPos⟩] = L ++ [v] := by
    rw [← hl]; simp [ScannerState.emit]
  have hv : v = ⟨q.currentPos, t, q.currentPos⟩ := by simpa using ((List.append_inj' hl' rfl).2).symm
  rw [ho, ho', hc, hv]; rfl

open L4YAML.Proofs.ScannerAllowDirectives in
/-- **R1**: at every state of a scan. -/
lemma behindCloser_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) : BehindCloser s := by
  induction path with
  | seed =>
    obtain ⟨t, ht, hv, -⟩ := L4YAML.Tests.Guards.PositionalStepProofs.seed_tokens i
    exact .of_vals (l := []) (t := .streamStart) (by simp [vals, toks, ht, hv]) (by decide)
  | @step s t path h _ =>
    obtain ⟨p, c, hpre, harm⟩ := step_arms h
    have hpk : (adOf p).peek? = some c :=
      (L4YAML.Proofs.StepFacts.adOf_fields p).2.1.trans (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hpre)
    rcases harm with hs | hf | hb | ⟨-, hc⟩
    · rcases structural_elim hs with h1 | h1 | h1
      · obtain ⟨l, hl⟩ := arm_last (a := .docStart) (c := c) h1 rfl
        exact .of_vals hl (by decide)
      · obtain ⟨l, hl⟩ := arm_last (a := .docEnd) (c := c) h1 rfl
        exact .of_vals hl (by decide)
      · exact .of_lastPlain (((lastPlain_of_prefix path
          (preprocess_preserves_allowDirectives _ _ _ hpre ▸ scanDirective_allowDirectives h1)).preprocess hpre).directive h1)
    · rcases L4YAML.Proofs.StepFacts.flow_elim hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hx⟩
      · obtain ⟨l, hl⟩ := arm_last (a := .seqStart) (p := p) (c := '[') rfl rfl
        exact .of_vals hl (by decide)
      · exact .emit hpk (by decide) (by decide) (by decide) rfl rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .mapStart) (p := p) (c := '{') rfl rfl
        exact .of_vals hl (by decide)
      · exact .emit hpk (by decide) (by decide) (by decide) rfl rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .flowEntry) (c := ',') hx rfl
        exact .of_vals hl (by decide)
    · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨rfl, hx⟩ | ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · obtain ⟨l, hl⟩ := arm_last (a := .blockEntry) ⟨rfl, hx⟩ rfl
        exact .of_vals hl (by decide)
      · obtain ⟨l, hl⟩ := arm_last (a := .key) ⟨rfl, hx⟩ rfl
        exact .of_vals hl (by decide)
      · obtain ⟨l, hl⟩ := arm_last (a := .value) ⟨rfl, hx⟩ rfl
        exact .of_vals hl (by decide)
    · obtain ⟨tk, htk, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hc
      exact .of_vals (l := vals (adOf p)) (t := tk) (by simp [vals, toks, hpush])
        (by rcases htk with h | h <;> constructor <;> rintro rfl <;> cases h)

/-- **S1 for the six arms that name their character**, outside flow: no premise beyond the leaf's and the split's. -/
lemma behind_closer_named {a : Arm} (hm : a ∈ OwedStart.content) (hp : a ≠ .plain) {i : String}
    {s p s' : ScannerState} {c : Char} (path : ScanPrefix i s) (hO : Owed i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') {L₀ : List PT} {v : PT}
    (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val = .flowSequenceEnd ∨ v.val = .flowMappingEnd)
    (hf : s.flowLevel = 0) : Field.start.Holds i s' := by
  have hc : c = '&' ∨ c = '*' ∨ c = '!' ∨ c = '|' ∨ c = '>' ∨ c = '"' ∨ c = '\'' := by
    cases a <;> first
      | exact absurd rfl hp | exact absurd hm (by decide) | (have h := ha.1; simp only [h, true_or, or_true])
      | (rcases ha.1 with h | h <;> simp only [h, true_or, or_true])
  refine behind_closer hm path hO hpre ha hl hv hf (behindCloser_of_prefix path _ _ hl hv) fun b e h => no_colon path hpre ?_ ?_ _ b e h.2
  · rcases hc with h | h | h | h | h | h | h <;> rw [h] <;> decide
  · rcases hc with h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- info: 'L4YAML.Tests.Guards.StartBehindNode.behind_closer_named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms behind_closer_named

/-- info: 'L4YAML.Tests.Guards.StartBehindNode.behindCloser_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms behindCloser_of_prefix

/-- info: 'L4YAML.Tests.Guards.StartBehindNode.rewind_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rewind_body

/-- info: 'L4YAML.Tests.Guards.StartBehindNode.content_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms content_pos

end L4YAML.Tests.Guards.StartBehindNode
