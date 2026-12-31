/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.HereBlockFold
import Tests.Guards.Proofs.OwedHereFlowFold

/-!
# `here × seqStart` on the fold (experiment, branch `feature/state-as-token-fold`; not closed)

The token side of the leaf: what the step appends, the levels, the open `?` of each level, the flow start.
The grammar side is left as `SeqStartRead`.
-/

namespace L4YAML.Tests.Guards.HereSeqStartFold
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs StepFacts
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.HereBlockPrice L4YAML.Tests.Guards.ContFold

/-- The `?` of every level across a step that adds block ends, placeholders and one token that is no `?` or `:`. -/
lemma explicit_added {i : String} {s s' : ScannerState} {N : List PT} {v : PT} (path : ScanPrefix i s)
    (hl : s'.tokens.toList = s.tokens.toList ++ N ++ [v]) (hk : v.val ≠ .key) (hv : v.val ≠ .value)
    (hvo : s.offset ≤ v.pos.offset)
    (hN : ∀ t ∈ N, (t.val = .blockEnd ∨ t.val = .placeholder) ∧ s.offset ≤ t.pos.offset) (w : Nat) :
    explicitOpen i s' w = explicitOpen i s w := by
  rw [(explicit_eq i s' w).2, (explicit_eq i s w).2, hl, List.append_assoc]
  refine (quiet_run i _ w _ ?_ ?_).2
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases (hN t ht).1 with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · obtain rfl := List.mem_singleton.mp ht; exact ⟨hk, hv⟩
  · intro k hk hkk t ht
    have ho := (offset_behind_indicator path (List.getLast?_eq_some_iff.mp hk).choose_spec (wd := 1) (by rw [hkk]; rfl)).1
    rcases List.mem_append.mp ht with ht | ht
    · have := (hN t ht).2; omega
    · obtain rfl := List.mem_singleton.mp ht; omega

/-- The step's token. -/
lemma seqStart_token {p : ScannerState} : (scanFlowSequenceStart (adOf p)).tokens =
    (adOf p).tokens.push ⟨(adOf p).currentPos, .flowSequenceStart, (adOf p).currentPos⟩ := by
  simp [scanFlowSequenceStart, L4YAML.Proofs.ScannerCorrectness.advance_preserves_tokens, ScannerState.emit]
  rfl

/-- The levels behind a `[`: cut to the opener's column outside flow, kept inside. -/
lemma seqStart_levels {i : String} {s p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) :
    levelsOf (scanFlowSequenceStart (adOf p)) = if s.flowLevel = 0 then cutLevels p.col (levelsOf s) else levelsOf s :=
  ((levelsOf_of_frames (s := adOf p) (by simp [scanFlowSequenceStart, ScannerState.emit, L4YAML.Proofs.EmitterScannability.advance_preserves_indents])
      fun e _ => by rw [seqStart_token]; exact frameOf_push_plain e ⟨nofun, nofun, nofun⟩).trans
    (levelsOf_congr (s := p) (by unfold adOf; split <;> rfl) fun _ => by unfold adOf; split <;> rfl)).trans
      (levelsPre_step (L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path) hpre)

/-- The fold's flow depth is the replayed stack's length. -/
lemma depth_eq (i : String) (l : List PT) :
    (cont i l).flow.1 = (l.foldl (fun st t => L4YAML.Proofs.FlowReplay.flowStep st t.val) []).length := by
  induction l using snoc_ind with
  | nil => rfl
  | snoc l t ih =>
    rw [cont_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases hv : t.val <;> simp [step, fstep, isReal, hv, L4YAML.Proofs.FlowReplay.flowStep, ih]

/-- An opener inside flow keeps the flow start. -/
lemma opener_flowStart (i : String) (k : Cont) (t : PT) (ht : t.val = .flowSequenceStart) (hd : 0 < k.flow.1) :
    (step i k t).flowStart = k.flowStart := by
  simp [Cont.flowStart, step, fstep, isReal, ht, Nat.pos_iff_ne_zero.1 hd]

/-- A block end or a placeholder keeps the fold's flow component. -/
lemma unreal_flow (i : String) (l : List PT) : ∀ m : List PT, (∀ t ∈ m, t.val = .blockEnd ∨ t.val = .placeholder) →
    (cont i (l ++ m)).flow = (cont i l).flow := by
  intro m; induction m using snoc_ind with
  | nil => simp
  | snoc m t ih =>
    intro h
    rw [← List.append_assoc, cont_snoc, ← ih fun u hu => h u (by simp [hu])]
    rcases h t (by simp) with e | e <;> simp [step, isReal, e]

/-- The grammar side, open: the cursor in front of a `[`, read behind it.  `n` is the indentation the new level's
entries are read at, `k` the outermost collection's start column. -/
def SeqStartRead : Prop := ∀ (i : String) (s s' p : ScannerState) (c : Char), ScanPrefix i s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) →
  s' = scanFlowSequenceStart (adOf p) →
  let L := if s.flowLevel = 0 then cutLevels p.col (levelsOf s) else levelsOf s
  let n := if L.isEmpty then 0 else ((L.head?.map (·.width)).getD 0) + 1
  let k := if s.flowLevel = 0 then (flowStart s').col else (flowStart s).col
  let inner : YamlContext → TRel := fun x =>
    TSeq (TAlt (TSeq (TSeq (OSep n x) (TFlowSeqEntry n x)) (FlowTail n x true)) (TSeq (OSep n x) (Close true)))
      (FlowOuter n x s.flowStack.toList.reverse)
  ∃ fin ev, TSeq (TAlt (TSeq (inner .flowIn) fun a b e => e = [] ∧ (SSLComments a b ∨ (b = a ∧ (a.chars = [] ∨ a.col = 0))))
      (TSeq (inner .flowKey) (ColonVal k))) (TSeq (Tails i s L) Rest) (surf i s') fin ev ∧ fin.chars = []

/-- **`here × seqStart` on its grammar side**: every state projection behind the `[`, off the fold. -/
lemma leaf_seqStart (R : SeqStartRead) : Leaf .here .seqStart := by
  intro i s s' p c m path hO h hpre ha
  obtain ⟨fin, ev, hr, hx⟩ := R i s s' p c path hO.here h hpre ha
  subst ha
  obtain ⟨N, v, hl, hv, hvo, hN⟩ := content_added hpre seqStart_token
  have hfp : p.flowLevel = s.flowLevel := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre
  have hsp : p.flowStack = s.flowStack := L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hpre
  have hfl : (scanFlowSequenceStart (adOf p)).flowLevel = s.flowLevel + 1 := by
    rw [← hfp]; unfold adOf; split <;> simp [scanFlowSequenceStart, ScannerState.emit, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowLevel]
  have hst : (scanFlowSequenceStart (adOf p)).flowStack.toList.reverse = true :: s.flowStack.toList.reverse := by
    rw [← hsp]; unfold adOf; split <;> simp [scanFlowSequenceStart, ScannerState.emit, L4YAML.Proofs.ScannerCorrectness.advance_preserves_flowStack]
  have hls := seqStart_levels path hpre
  have hhd : ((realToks (scanFlowSequenceStart (adOf p))).head?.map (·.val)) = some .flowSequenceStart := by
    simp [realToks, hl, isReal, hv]
  have hfs : 0 < s.flowLevel → flowStart (scanFlowSequenceStart (adOf p)) = flowStart s := fun hf => by
    have hd : 0 < (cont i (s.tokens.toList ++ N)).flow.1 := by
      have h1 := congrArg List.length hO.flow.1
      rw [L4YAML.Proofs.FlowReplay.flowReplay, ← Array.foldl_toList] at h1
      rw [unreal_flow i _ N fun t ht => (hN t ht).1, depth_eq, ← h1]
      have := hO.flow.2; simp; omega
    rw [flowStart_eq i _ (OwedHereFold.opener_of_flow (L4YAML.Proofs.FlowReplay.flowReplay_of_prefix (.step path h)) (by omega)),
      flowStart_eq i s (OwedHereFold.opener_of_flow hO.flow hf), hl, cont_snoc, opener_flowStart i _ v hv hd, Cont.flowStart,
      unreal_flow i _ N fun t ht => (hN t ht).1]; rfl
  refine ⟨fin, ev, ?_, hx⟩
  rw [tails_congr fun l _ _ => explicit_added path hl (by rw [hv]; nofun) (by rw [hv]; nofun) hvo hN l.width]
  simp only [OwedStatement.Head, FlowHead, hfl, hst, FlowInner, FlowEntry, hhd, topWidth, hls, Nat.succ_ne_zero, ↓reduceIte]
  by_cases hf : s.flowLevel = 0
  · simpa only [hf, ↓reduceIte] using hr
  · simpa only [hf, ↓reduceIte, hfs (by omega)] using hr

end L4YAML.Tests.Guards.HereSeqStartFold
