module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRootFlow

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
namespace L4YAML.Tests.Guards.GrammarFlowGlued

lemma role_json_last {s : ScannerState} (hreal : LastTokenReal s.tokens)
    (hrole : nativeRole s = .json) :
    ∃ tok, s.tokens[s.tokens.size - 1]? = some tok ∧ isJsonNodeToken tok.val = true := by
  have hlt : s.tokens.size - 1 < s.tokens.size := by have := hreal.1; omega
  refine ⟨s.tokens[s.tokens.size - 1]'hlt,Array.getElem?_eq_getElem hlt,?_⟩
  have hr := hreal.lastRealTokenVal
  rw [role_from_last hr] at hrole
  rw [getElem!_pos s.tokens (s.tokens.size - 1) hlt] at hrole
  exact (tokenRole_json _).mp hrole

/-- The exceptional JSON-adjacent colon is no longer a character or token
classification problem. Only the key reservation/explicit entry ownership is
needed. The proof uses the actual prefix's retained-key or new-save split. -/
lemma glued_candidate_prepared {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hreal : LastTokenReal s.tokens) (hrole : nativeRole s = .json)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hkey : p.simpleKey.possible = true ∨ p.explicitKeyLine.isSome = true) :
    isValueCandidate p = true := by
  have hflow : 0 < s.flowLevel := by unfold ScannerState.inFlow at hf; simp at hf; exact hf
  have hpf : p.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
  obtain ⟨tok,htok,hjson⟩ := role_json_last hreal hrole
  obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hflow hp
  have hwt := skipToContent_preserves_tokens s w hw
  have hwk := skipToContent_preserves_simpleKey s w hw
  rcases saveSimpleKey_cases w with ⟨ht,hs⟩ | ⟨ht,hposs,hi,hpos⟩
  · have hpt : p.tokens = s.tokens := by rw [hp',ht,hwt]
    have hps : p.simpleKey = s.simpleKey := by rw [hp',hs,hwk]
    cases hposs : p.simpleKey.possible
    · have hex : p.explicitKeyLine.isSome = true := hkey.resolve_left (by simp [hposs])
      simp [isValueCandidate,hpf,hposs,hex,hpt,htok,hjson]
    · have hsposs : s.simpleKey.possible = true := by rwa [hps] at hposs
      have hbehind := (scanBundle_of_prefix path).kbc.1 hsposs
      have hpo := (preprocess_inFlow_facts hflow hp).2.1
      have hoff : p.simpleKey.pos.offset ≠ p.offset := by rw [hps]; omega
      simp [isValueCandidate,hpf,hposs,hoff,hpt,htok,hjson]
  · have hpp : p.simpleKey.possible = true := by rw [hp',hposs]
    have hpi : p.simpleKey.tokenIndex = s.tokens.size := by rw [hp',hi,hwt]
    have hpoff : p.simpleKey.pos.offset = p.offset := by rw [hp',hpos,saveSimpleKey_offset]; rfl
    have hpt : p.tokens = (s.tokens.push ⟨w.currentPos,.placeholder,w.currentPos⟩).push
        ⟨w.currentPos,.placeholder,w.currentPos⟩ := by rw [hp',ht,hwt]
    have ht' : p.tokens[p.simpleKey.tokenIndex - 1]? = some tok := by
      rw [hpt,hpi]
      have hsz := hreal.1
      rw [Array.getElem?_push,ite_eq_right (by simp only [Array.size_push]; omega),
        Array.getElem?_push,ite_eq_right (by omega)]
      exact htok
    simp [isValueCandidate,hpf,hpp,hpoff,ht',hjson]

lemma glued_candidate_ad {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hr : LastTokenReal s.tokens) (hjson : nativeRole s = .json)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hkey : p.simpleKey.possible = true ∨ p.explicitKeyLine.isSome = true) :
    isValueCandidate (adOf p) = true := by
  have h := glued_candidate_prepared path hf hr hjson hp hkey
  unfold adOf
  split <;> exact h

lemma json_role_of_last {s : ScannerState} {tok : Positioned YamlToken}
    (hr : LastTokenReal s.tokens) (ht : s.tokens[s.tokens.size-1]? = some tok)
    (hj : isJsonNodeToken tok.val = true) : nativeRole s = .json := by
  have hn : tok.val ≠ .placeholder := by intro he; simp [he,isJsonNodeToken] at hj
  have hsz : s.tokens.size = (s.tokens.size - 1) + 1 := by have := hr.1; omega
  have hlast := lastRealTokenVal_of_last_nonph _ _ _ hsz ht hn
  exact (role_from_last hlast).trans ((tokenRole_json _).mpr hj)

/-- Exact exceptional-colon classification: after the real preparation, a
glued colon is selected iff the completed predecessor is JSON-like and the
native scanner carries an implicit or explicit key. No guessed token index. -/
lemma glued_candidate_iff {i : String} {s p : ScannerState} {n : Char}
    (path : ScanPrefix i s) (hf : s.inFlow = true)
    (hr : LastTokenReal s.tokens)
    (hp : scanNextToken_preprocess s = .ok (some (p,':')))
    (hpeek : p.peekAt? 1 = some n)
    (hn : (isBlankBool n || isFlowIndicatorBool n) = false) :
    isValueCandidate p = true ↔ nativeRole s = .json ∧
      (p.simpleKey.possible = true ∨ p.explicitKeyLine.isSome = true) := by
  constructor
  · intro hcand
    have hf' : 0 < s.flowLevel := by unfold ScannerState.inFlow at hf; simp at hf; exact hf
    have hpf : p.inFlow = true := by
      unfold ScannerState.inFlow at *
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]; exact hf
    obtain hJSON := isValueCandidate_glued_jsonKey p n hpf hpeek hn hcand
    obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hf' hp
    have hwt := skipToContent_preserves_tokens s w hw
    have hwk := skipToContent_preserves_simpleKey s w hw
    rcases saveSimpleKey_cases w with ⟨ht,hs⟩ | ⟨ht,hposs,hi,hpos⟩
    · have hpt : p.tokens = s.tokens := by rw [hp',ht,hwt]
      have hps : p.simpleKey = s.simpleKey := by rw [hp',hs,hwk]
      rcases hJSON with ⟨hposs,tok,htok,hjson⟩ | ⟨_,hex,tok,htok,hjson⟩
      · have hsposs : s.simpleKey.possible = true := by rwa [hps] at hposs
        have hbehind := (scanBundle_of_prefix path).kbc.1 hsposs
        have hpo := (preprocess_inFlow_facts hf' hp).2.1
        have hoff : p.simpleKey.pos.offset ≠ p.offset := by rw [hps]; omega
        unfold flowKeyToken at htok
        simp [hoff,hpt] at htok
        exact ⟨json_role_of_last hr htok hjson,Or.inl hposs⟩
      · rw [hpt] at htok
        exact ⟨json_role_of_last hr htok hjson,Or.inr hex⟩
    · have hpp : p.simpleKey.possible = true := by rw [hp',hposs]
      have hpi : p.simpleKey.tokenIndex = s.tokens.size := by rw [hp',hi,hwt]
      have hpoff : p.simpleKey.pos.offset = p.offset := by rw [hp',hpos,saveSimpleKey_offset]; rfl
      have hpt : p.tokens = (s.tokens.push ⟨w.currentPos,.placeholder,w.currentPos⟩).push
          ⟨w.currentPos,.placeholder,w.currentPos⟩ := by rw [hp',ht,hwt]
      rcases hJSON with ⟨_,tok,htok,hjson⟩ | ⟨hfalse,_,_,_,_⟩
      · unfold flowKeyToken at htok
        simp [hpoff,hpi,hpt] at htok
        have hsz := hr.1
        rw [Array.getElem?_push,ite_eq_right (by simp only [Array.size_push]; omega),
          Array.getElem?_push,ite_eq_right (by omega)] at htok
        exact ⟨json_role_of_last hr htok hjson,Or.inl hpp⟩
      · simp [hpp] at hfalse
  · rintro ⟨hj,hkey⟩
    exact glued_candidate_prepared path hf hr hj hp hkey

end L4YAML.Tests.Guards.GrammarFlowGlued
