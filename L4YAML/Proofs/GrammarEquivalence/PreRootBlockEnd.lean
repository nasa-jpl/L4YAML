module
public import L4YAML.Proofs.GrammarEquivalence.RootBlockExit

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.BlockBalance
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.RootBlockExit
namespace L4YAML.Tests.Guards.PreRootBlockEnd

lemma balanced_prefix_nonneg {s : ScannerState} (h : BalInv s) (i : Nat) :
    0 ≤ df s.tokens 0 i := by
  have he := df_eq_dep s.tokens 0 i
  simp only [Nat.zero_add,List.take_zero,L4YAML.Proofs.BlockBalance.dep,List.map_nil,List.sum_nil,Int.sub_zero] at he
  rw [he]
  exact (h.good i).1

lemma prepared_cut_depth {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c))) :
    df p.tokens 0 p.tokens.size = (p.indents.size : Int)-1 := by
  have h := df_eq_dep p.tokens 0 p.tokens.size
  simp only [Nat.zero_add,List.take_zero,L4YAML.Proofs.BlockBalance.dep,List.map_nil,List.sum_nil,Int.sub_zero] at h
  rw [h,List.take_of_length_le (by simp [toks])]
  exact (BalInv_preprocess s p c hpre (balance_of_prefix path)).dep

lemma df_step_token (a : Array (Positioned YamlToken)) (i : Nat) (hi : i < a.size) :
    df a 0 (i+1) = df a 0 i + L4YAML.Proofs.StreamShape.wt (some a[i].val) := by
  rw [df_add a (Nat.zero_le i) (Nat.le_succ i),df_one]
  unfold tok
  rw [Array.getElem?_eq_getElem hi]
  rfl

lemma pre_prefix_depth_eq {s p : ScannerState} {n : Nat}
    (h : Pre s p n) (i : Nat) (hi : i ≤ s.tokens.size) :
    df p.tokens 0 i = df s.tokens 0 i := by
  induction i with
  | zero => simp
  | succ j ih =>
    have hs : j < s.tokens.size := by omega
    have hp : j < p.tokens.size := by have := h.size_le; omega
    have he := h.old j hs
    rw [Array.getElem?_eq_getElem hs,Array.getElem?_eq_getElem hp] at he
    rw [df_step_token _ _ hp,df_step_token _ _ hs,ih (by omega),Option.some.inj he]

/-- A blockEnd introduced by preprocessing that completes the root
is the final blockEnd in that unwind. Only reservation placeholders
may follow it before the structural marker. -/
lemma pre_root_block_end {input : String} {s p q : ScannerState} {c : Char} {n j : Nat}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hP : Pre s p n)
    (hnew : s.tokens.size ≤ j) (hj : j < p.tokens.size)
    (hval : p.tokens[j].val = .blockEnd) (hzero : df p.tokens 0 (j+1) = 0) :
    ∃ t : Positioned YamlToken, q.tokens = p.tokens.push t ∧
      (t.val = .documentStart ∨ t.val = .documentEnd) ∧
      ∀ k (hk : k < p.tokens.size), j < k → p.tokens[k].val = .placeholder := by
  have hend : j < s.tokens.size+n := by
    by_cases he : j < s.tokens.size+n
    · exact he
    rcases hP.key with ⟨hs,_⟩ | hf
    · omega
    · have hslot := hf.slots j (by have := hf.size; omega)
      rw [Array.getElem?_eq_getElem hj] at hslot
      rw [Option.some.inj hslot] at hval
      cases hval
  have hbal := BalInv_preprocess s p c hpre (balance_of_prefix path)
  have hlast : j+1 = s.tokens.size+n := by
    by_cases hlt : j+1 < s.tokens.size+n
    · have hji : j+1 < p.tokens.size := by
        rcases hP.key with ⟨hs,_⟩ | hf
        · omega
        · have := hf.size; omega
      obtain ⟨t,ht,hv,_⟩ := hP.ends (j+1) (by omega) hlt
      rw [Array.getElem?_eq_getElem hji] at ht
      have hh := balanced_prefix_nonneg hbal (j+2)
      rw [show j+2 = j+1+1 by omega,df_step_token _ _ hji,hzero,Option.some.inj ht,hv] at hh
      simp [L4YAML.Proofs.StreamShape.wt] at hh
    · omega
  have hph : ∀ k (hk : k < p.tokens.size), j < k → p.tokens[k].val = .placeholder := by
    intro k hk hgt
    rcases hP.key with ⟨hs,_⟩ | hf
    · omega
    · have hslot := hf.slots k (by have := hf.size; omega)
      rw [Array.getElem?_eq_getElem hk] at hslot
      rw [Option.some.inj hslot]
  have hpzero : df p.tokens 0 p.tokens.size = 0 := by
    rcases hP.key with ⟨he,_⟩ | hf
    · rwa [he,←hlast]
    · have hs := hf.size
      have h1 : j+1 < p.tokens.size := by omega
      have h2 : j+2 < p.tokens.size := by omega
      have hh1 : df p.tokens 0 (j+2) = 0 := by
        change df p.tokens 0 (j+1+1) = 0
        rw [df_step_token _ _ h1,hzero,hph _ h1 (by omega)]
        rfl
      rw [show p.tokens.size = j+2+1 by omega,df_step_token _ _ h2,hh1,hph _ h2 (by omega)]
      rfl
  have hp : p.indents.size ≤ 1 := by
    have hd := prepared_cut_depth path hpre
    rw [hpzero] at hd
    omega
  have hs : 1 < s.indents.size := by
    have hs1 : s.tokens.size < p.tokens.size := by omega
    obtain ⟨t,ht,hv,_⟩ := hP.ends s.tokens.size (Nat.le_refl _) (by omega)
    rw [Array.getElem?_eq_getElem hs1] at ht
    have hh := balanced_prefix_nonneg hbal (s.tokens.size+1)
    rw [df_step_token _ _ hs1,Option.some.inj ht,hv,pre_prefix_depth_eq hP _ (Nat.le_refl _),
      actual_cut_depth path] at hh
    simp [L4YAML.Proofs.StreamShape.wt] at hh
    omega
  obtain ⟨t,ht,hv⟩ := root_unwind_marker_append path hpre hstep hs hp
  exact ⟨t,ht,hv,hph⟩

end L4YAML.Tests.Guards.PreRootBlockEnd
