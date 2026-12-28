/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.IndentBarFalse
import Tests.Guards.Proofs.ContFold

/-!
# `here × blockScalar` on the fold (experiment, branch `feature/state-as-token-fold`)

`finished_block`, `leaf_blockScalar` and `here_blockScalar` again, the same statements, with the open `?` of each
level read off `ContFold.cont` instead of the append lemma `explicitOpen_append`.
-/

namespace L4YAML.Tests.Guards.HereBlockFold
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Tests.Guards.OwedHere (ic IndTail)
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs StepFacts
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.HereBlockPrice L4YAML.Tests.Guards.ScalarReadSkeleton L4YAML.Tests.Guards.ContFold

/-- Behind a finished node's token outside flow the relation is the comments or the saved key's `:`, and the tails. -/
lemma finished_block' {i : String} {s s' p : ScannerState} {c : Char} {tv : YamlToken} {L : List FrameLevel}
    (path : ScanPrefix i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (htok : s'.tokens = (adOf p).tokens.push ⟨(adOf p).currentPos, tv, (adOf p).currentPos⟩) (hfin : finished tv = true)
    (hf' : s'.flowLevel = 0) (hL : levelsOf s' = L) (h : ∃ fin ev, TSeq (TAlt (Done (blank i s'))
      (Guard (keyOk s' = true) (ColonVal s'.simpleKey.pos.col))) (TSeq (Tails i s L) Rest) (surf i s') fin ev ∧
      fin.chars = []) : Cursor i s' := by
  obtain ⟨N, v, hl, hv, hvo, hN⟩ := content_added hpre htok
  obtain ⟨hp', hpk'⟩ := park_finished (L := s.tokens.toList ++ N) hl (by rw [hv]; exact hfin)
  have hE : ∀ w, explicitOpen i s' w = explicitOpen i s w := fun w => by
    rw [(explicit_eq i s' w).2, (explicit_eq i s w).2, hl, List.append_assoc]
    refine (quiet_run i _ w _ ?_ ?_).2
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · rcases (hN t ht).1 with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
      · obtain rfl := List.mem_singleton.mp ht
        rw [hv]; constructor <;> (rintro rfl; cases hfin)
    · intro k hk hkk t ht
      have ho := (offset_behind_indicator path (List.getLast?_eq_some_iff.mp hk).choose_spec (wd := 1) (by rw [hkk]; rfl)).1
      rcases List.mem_append.mp ht with ht | ht
      · have := (hN t ht).2; omega
      · obtain rfl := List.mem_singleton.mp ht; omega
  obtain ⟨fin, ev, hr, hx⟩ := h
  refine ⟨fin, ev, ?_, hx⟩
  have hH : OwedStatement.Head i s' = TAlt (Done (blank i s')) (Guard (keyOk s' = true) (ColonVal s'.simpleKey.pos.col)) := by
    unfold OwedStatement.Head BlockHead; simp only [hf', hp', hpk', ↓reduceIte]; rfl
  rw [hH, hL, tails_congr fun l _ _ => hE l.width]; exact hr

/-- **`here × blockScalar` on its one fact**: a block scalar is not dispatched inside flow. -/
lemma leaf_blockScalar' (R : ScalarRead) : Leaf .here .blockScalar := by
  intro i s s' p c m path hO h hpre ha
  have hfp : p.flowLevel = s.flowLevel := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre
  have hfa : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  have hf : s.flowLevel = 0 := by
    apply Classical.byContradiction; intro hf
    have := L4YAML.Proofs.BlockScalarFlowGuard.dispatchContent_not_blockScalar_of_inFlow
      (by simp [ScannerState.inFlow]; omega) ha.2
    rcases ha.1 with h | h
    · exact this.1 h
    · exact this.2 h
  obtain ⟨t, ht, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push ha.2
    (by rcases ha.1 with rfl | rfl <;> decide) (by rcases ha.1 with rfl | rfl <;> decide)
  obtain ⟨fin, ev, hr, hx⟩ := R i s s' p c m path hf hO.here h hpre ha
  refine finished_block' path hpre hn (by cases t <;> first | rfl | cases ht)
    (by rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ ha.2]; omega)
    (by rw [levels_content_of_prefix path hpre ha.2, ite_eq_left hf]) ⟨fin, ev, ?_, hx⟩
  cases hr; rename_i h1 h2; exact .mk _ _ _ _ _ (.left _ _ _ h1) h2


lemma here_blockScalar' : Leaf .here .blockScalar := leaf_blockScalar' (scalarRead_props propBar propCut indentBar_false)

end L4YAML.Tests.Guards.HereBlockFold
