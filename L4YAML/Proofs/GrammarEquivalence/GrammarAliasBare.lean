module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPropertyHistory
public import L4YAML.Proofs.GrammarEquivalence.GrammarAliasTrailing

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.Acceptance L4YAML.Proofs.ColFloor
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarPropertyHistory L4YAML.Tests.Guards.GrammarBlockPropertyHistory
open L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
open L4YAML.Tests.Guards.GrammarPropertyLexical
open L4YAML.Tests.Guards.GrammarOuterTrailing
namespace L4YAML.Tests.Guards.GrammarAliasBare

lemma armed_no_previous_property {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ha : s.simpleKeyAllowed=true) :
    ∀ v, lastRealToken? p.tokens=some v → v.val.isNodeProperty=false := by
  intro v hv
  by_cases hprop : v.val.isNodeProperty=true
  · obtain ⟨j,hj,hgap⟩ := last_real_slot_with_gap hv
    have he := (prop_last path (prepared_last_property path hp hj hprop hgap) hprop).2
    rw [ha] at he; contradiction
  · cases h : v.val.isNodeProperty <;> simp_all

lemma prev_alias_clear_after_push {p t : ScannerState} {v : PT}
    (ht : t.tokens=p.tokens.push v) (hv : v.val≠.placeholder)
    (h : ∀ u, lastRealToken? p.tokens=some u → u.val.isNodeProperty=false) :
    aliasBehindPropertyPos? t=none := by
  unfold aliasBehindPropertyPos?
  have hi : lastRealTokenIdx? t.tokens=some p.tokens.size := by
    rw [ht]
    unfold lastRealTokenIdx?
    simp [Array.size_push,push_getElem!_top,hv]
  have hbefore : lastRealTokenBefore? t.tokens p.tokens.size=lastRealToken? p.tokens := by
    unfold lastRealTokenBefore? lastRealToken?
    rw [ht]
    by_cases hz : 0<p.tokens.size
    · simp only [hz,↓reduceIte]
      have h1 : (p.tokens.push v)[p.tokens.size-1]! = (p.tokens)[p.tokens.size-1]! := by
        rw [getElem!_pos (p.tokens.push v) _ (by simp;omega),getElem!_pos p.tokens _ (by omega),Array.getElem_push_lt (by omega)]
      have h2 : p.tokens.size-1>0 → (p.tokens.push v)[p.tokens.size-1-1]! = (p.tokens)[p.tokens.size-1-1]! := by
        intro hh
        rw [getElem!_pos (p.tokens.push v) _ (by simp;omega),getElem!_pos p.tokens _ (by omega),Array.getElem_push_lt (by omega)]
      have h3 : p.tokens.size-1>1 → (p.tokens.push v)[p.tokens.size-1-2]! = (p.tokens)[p.tokens.size-1-2]! := by
        intro hh
        rw [getElem!_pos (p.tokens.push v) _ (by simp;omega),getElem!_pos p.tokens _ (by omega),Array.getElem_push_lt (by omega)]
      rw [h1]
      split
      · rename_i hcond
        have hcond' : p.tokens.size-1>0 := by simp only [Bool.and_eq_true,decide_eq_true_eq] at hcond; exact hcond.2
        rw [h2 hcond']
        split
        · rename_i hcond2
          have hh : p.tokens.size-1>1 := by simp only [Bool.and_eq_true,decide_eq_true_eq] at hcond2; exact hcond2.2
          rw [h3 hh]
        · rfl
      · rfl
    · simp [hz]
  rw [hi]
  simp only [Option.bind_some,hbefore]
  cases hh : lastRealToken? p.tokens with
  | none => rfl
  | some u => cases ha : lastRealToken? t.tokens <;> simp [h u hh]

lemma colon_after_key_follow {p : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr p q) (hf : KeyFollow q) :
    (skipTrailingSpaces p (p.inputEnd-p.offset+1)).peek?=some ':' := by
  obtain ⟨r,hs,ha⟩ := hf
  obtain ⟨rest,col,hshape,_⟩ := colonAt_shape ha
  subst r
  have hw : GStar SSWhite q ⟨':'::rest,col⟩ := by
    cases hs with
    | none => exact .nil _
    | some _ hs => exact whites_of_separateInLine hs
  rw [skipTrailingSpaces_eq]
  obtain ⟨hcor,_⟩ := skipWhitespaceLoop_accepts hw p (p.inputEnd-p.offset+1) hc (by simp) (by simp) (by have := fuel_of_corr hc; omega)
  rw [peek_eq_head_of_corr hcor]; rfl

lemma alias_raw_close {p : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr p q) (hg : SCNsAliasNode q r) (ht : TrailingEnd r)
    (ha : (∀ v, lastRealToken? p.tokens=some v → v.val.isNodeProperty=false) ∨ KeyFollow r) :
    ∃ t, scanAnchorOrAlias p false=.ok t ∧ validateAliasClose t=.ok () := by
  obtain ⟨t,hscan,hcorr,htrail,_⟩ := GrammarAliasTrailing.alias_raw_trailing hc hg ht
  have hb : aliasBehindPropertyPos? t=none := by
    rcases ha with ha|ha
    · obtain ⟨name,htoks⟩ := scanAnchorOrAlias_tokens hscan
      exact prev_alias_clear_after_push htoks (by simp) ha
    · have hcolon := colon_after_key_follow hcorr ha
      unfold aliasBehindPropertyPos?
      simp [hcolon]
      split <;> rfl
  refine ⟨t,hscan,?_⟩
  unfold validateAliasClose
  split
  · rfl
  · simp [htrail,hb,bind,Except.bind,pure,Except.pure]

end L4YAML.Tests.Guards.GrammarAliasBare
