import Tests.Guards.Proofs.PlainSidesSkeleton
import Tests.Guards.Proofs.SingleQuotedBare
/-! Item 1015: the pieces of item 1009's skeleton shared by its three sides, at a `plain` step outside flow:
`Behind`, `KeysKept`, `LevelsCut`.  Rows: `Tests/AdversarialInstantiation/PlainKeySharedRows.lean`. -/
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix adOf corr_of_prefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedStepFacts L4YAML.Tests.Guards.NodeWalkPrice
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.CouplingBridge
namespace L4YAML.Tests.Guards.PlainKeyShared
open L4YAML.Tests.Guards.PlainSides

/-- A dispatch that reaches the plain scalar stands at a character one may start at. -/
lemma plain_start {s s' : ScannerState} {c : Char}
    (hc : c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'')
    (hok : scanNextToken_dispatchContent s c = .ok s') : canStartPlainScalarBool c (s.peekAt? 1) s.inFlow = true := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hc
  unfold scanNextToken_dispatchContent at hok
  simp only [beq_iff_eq, Bool.or_eq_true, h1, h2, h3, h4, h5, h6, h7, or_self,
    ↓reduceIte] at hok
  split at hok
  · assumption
  · simp at hok

/-- No separation starts at such a character. -/
lemma plain_sepStop {c : Char} {nx : Option Char} {fl : Bool} (h : canStartPlainScalarBool c nx fl = true)
    (r : List Char) (col : Nat) : SepStop ⟨c :: r, col⟩ := by
  have hw := L4YAML.Proofs.ScalarProduction.canStartPlainScalar_not_ws h
  have hb := L4YAML.Proofs.ScalarProduction.canStartPlain_not_linebreak h
  refine ⟨by simpa [isWhiteSpaceBool, isSpaceBool, isTabBool] using hw, by rintro (rfl | rfl) <;> revert hb <;> decide, ?_⟩
  rintro rfl
  unfold canStartPlainScalarBool at h
  rw [ite_eq_right (by decide)] at h
  revert h; decide

/-- **`Behind`, `KeysKept`, `LevelsCut`** at a `plain` step outside flow. -/
lemma plain_shared {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s') :
    Behind s' ∧ KeysKept i s s' ∧ LevelsCut i s s' := by
  obtain ⟨-, hc7, hc⟩ := hat
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨q, hq, hsk⟩ := land_skip hcorr hpre
  obtain ⟨r, rfl⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hq
    (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre)
  have hcol : (skipSep (surf i s)).col = p.col := by
    rw [surf_of_corr (input_of_prefix path) hcorr, hsk, skipSep_stop (plain_sepStop (plain_start hc7 hc) _ _)]
  have hfa : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  have hpf := L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre
  obtain ⟨n, hn⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.dispatchContent_plain_tokens hc
    hc7.1 hc7.2.1 hc7.2.2.1 hc7.2.2.2.1 hc7.2.2.2.2.1 hc7.2.2.2.2.2.1 hc7.2.2.2.2.2.2
  obtain ⟨N, v, hl, hv, hvo, hN⟩ := content_added hpre hn
  obtain ⟨hp', hpk'⟩ := park_finished (L := s.tokens.toList ++ N) hl (by rw [hv]; rfl)
  refine ⟨⟨by rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc, hfa, hpf, hf],
    hp', hpk'⟩, fun l _ => ?_, ?_⟩
  · refine explicitOpen_append i l.width (M := v :: N.reverse) (by simp [hl]) (by simp) ?_ ?_
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [hv]; exact ⟨nofun, nofun⟩
      · rcases (hN t (List.mem_reverse.mp ht)).1 with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · intro k hk hkk t ht
      obtain ⟨L, hL⟩ : ∃ L, s.tokens.toList = L ++ [k] := by
        rw [List.head?_reverse] at hk; exact List.getLast?_eq_some_iff.mp hk
      have ho := (L4YAML.Proofs.StepFacts.offset_behind_indicator path hL (wd := 1) (by rw [hkk]; rfl)).1
      rcases List.mem_cons.mp ht with rfl | ht
      · omega
      · have := (hN t (List.mem_reverse.mp ht)).2; omega
  · unfold LevelsCut
    rw [hcol, L4YAML.Proofs.StepFacts.levels_content_of_prefix path hpre hc, ite_eq_left hf]

#print axioms plain_start
#print axioms plain_sepStop
#print axioms plain_shared
end L4YAML.Tests.Guards.PlainKeyShared
