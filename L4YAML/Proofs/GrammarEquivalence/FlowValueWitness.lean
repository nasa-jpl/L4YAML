module
public import L4YAML.Proofs.GrammarEquivalence.FlowValueReduction

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopKeyTransport
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowKeyOrigin
open L4YAML.Tests.Guards.FlowKeyPrevious
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowValueReduction
namespace L4YAML.Tests.Guards.FlowValueWitness

/-- At the current scanner cursor, a pending key's frame has not been left;
no separator or value marker has superseded it at that frame. Nested
markers are irrelevant. -/
def Quiet (a : Array PT) (i d : Nat) : Prop :=
  i ≤ a.size ∧ flowNesting a i = d ∧
  (∀ j, i ≤ j → j ≤ a.size → d ≤ flowNesting a j) ∧
  (∀ j, i ≤ j → j < a.size → flowNesting a j = d →
    a[j]!.val ≠ .flowEntry ∧ a[j]!.val ≠ .value)

def ExplicitQuiet (a : Array PT) (d : Nat) : Prop :=
  ∃ i, i < a.size ∧ a[i]!.val = .key ∧ Quiet a i d

def SimpleQuiet (a : Array PT) (k : SimpleKeyState) (d : Nat) : Prop :=
  k.possible = true → Quiet a k.tokenIndex d

lemma quiet_extend {a b : Array PT} {i d : Nat}
    (h : Quiet a i d) (ht : SlotTransport a b) (hd : DepthKept a b)
    (hf : ∀ j, a.size ≤ j → j ≤ b.size → d ≤ flowNesting b j)
    (hm : ∀ j, a.size ≤ j → j < b.size → flowNesting b j = d →
      b[j]!.val ≠ .flowEntry ∧ b[j]!.val ≠ .value) : Quiet b i d := by
  obtain ⟨hi,he,hfloor,hmark⟩ := h
  obtain ⟨hs,ht⟩ := ht
  refine ⟨by omega,(depth_kept hd i hi).trans he,?_,?_⟩
  · intro j h1 h2
    by_cases hold : j ≤ a.size
    · rw [depth_kept hd j hold]
      exact hfloor j h1 hold
    · exact hf j (by omega) h2
  · intro j h1 h2 h3
    by_cases hold : j < a.size
    · have hdep := depth_kept hd j (by omega)
      have hnot := hmark j h1 hold (by omega)
      rw [getElem!_pos a j hold] at hnot
      rw [getElem!_pos b j h2]
      rcases ht j hold with heq | ⟨_,heq | heq⟩
      · rwa [heq]
      · simp [heq]
      · simp [heq]
    · exact hm j (by omega) h2 h3

lemma explicit_extend {a b : Array PT} {d : Nat}
    (h : ExplicitQuiet a d) (ht : SlotTransport a b) (hd : DepthKept a b)
    (hf : ∀ j, a.size ≤ j → j ≤ b.size → d ≤ flowNesting b j)
    (hm : ∀ j, a.size ≤ j → j < b.size → flowNesting b j = d →
      b[j]!.val ≠ .flowEntry ∧ b[j]!.val ≠ .value) :
    ExplicitQuiet b d := by
  obtain ⟨i,hi,hkey,hq⟩ := h
  have hkeep := quiet_extend hq ht hd hf hm
  obtain ⟨hs,he⟩ := ht
  have hib : i < b.size := by omega
  refine ⟨i,hib,?_,hkeep⟩
  rw [getElem!_pos a i hi] at hkey
  rw [getElem!_pos b i hib]
  rcases he i hi with heq | ⟨hph,_⟩
  · rwa [heq]
  · rw [hph] at hkey; cases hkey

lemma quiet_one {a b : Array PT} {i d : Nat}
    (h : Quiet a i d) (ht : SlotTransport a b) (hd : DepthKept a b)
    (hs : b.size = a.size+1)
    (hstart : d ≤ flowNesting a a.size)
    (hend : d ≤ flowNesting b b.size)
    (hmark : flowNesting a a.size = d →
      b[a.size]!.val ≠ .flowEntry ∧ b[a.size]!.val ≠ .value) :
    Quiet b i d := by
  apply quiet_extend h ht hd
  · intro j h1 h2
    have he : j = a.size ∨ j = b.size := by omega
    rcases he with rfl | rfl
    · rwa [depth_kept hd _ (Nat.le_refl _)]
    · exact hend
  · intro j h1 h2 h3
    have he : j = a.size := by omega
    subst j
    rw [depth_kept hd _ (Nat.le_refl _)] at h3
    exact hmark h3

lemma explicit_one {a b : Array PT} {d : Nat}
    (h : ExplicitQuiet a d) (ht : SlotTransport a b) (hd : DepthKept a b)
    (hs : b.size = a.size+1)
    (hstart : d ≤ flowNesting a a.size)
    (hend : d ≤ flowNesting b b.size)
    (hmark : flowNesting a a.size = d →
      b[a.size]!.val ≠ .flowEntry ∧ b[a.size]!.val ≠ .value) :
    ExplicitQuiet b d := by
  apply explicit_extend h ht hd
  · intro j h1 h2
    have he : j = a.size ∨ j = b.size := by omega
    rcases he with rfl | rfl
    · rwa [depth_kept hd _ (Nat.le_refl _)]
    · exact hend
  · intro j h1 h2 h3
    have he : j = a.size := by omega
    subst j
    rw [depth_kept hd _ (Nat.le_refl _)] at h3
    exact hmark h3

/-- The active and suspended frame obligations; the post-dispatch active
frame may be ready to reserve, but an already parked frame must have
a simple reservation or an explicit key. -/
structure FrameEvidence (s : ScannerState) : Prop where
  stack : s.explicitKeyStack.size = s.simpleKeyStack.size
  demand : s.inFlow = true →
    s.simpleKeyAllowed = true ∨ s.simpleKey.possible = true ∨ s.explicitKeyLine.isSome = true
  simple : s.inFlow = true → SimpleQuiet s.tokens s.simpleKey s.flowLevel
  explicit : s.inFlow = true → s.explicitKeyLine.isSome = true → ExplicitQuiet s.tokens s.flowLevel
  parkDemand : ∀ j, 0 < j → j < s.simpleKeyStack.size →
    s.simpleKeyStack[j]!.possible = true ∨ s.explicitKeyStack[j]!.1.isSome = true
  parkSimple : ∀ j, 0 < j → j < s.simpleKeyStack.size →
    SimpleQuiet s.tokens s.simpleKeyStack[j]! j
  parkExplicit : ∀ j, 0 < j → j < s.explicitKeyStack.size →
    s.explicitKeyStack[j]!.1.isSome = true → ExplicitQuiet s.tokens j

structure ReadyFrame (s : ScannerState) : Prop extends FrameEvidence s where
  ready : s.inFlow = true → s.simpleKey.possible = true ∨ s.explicitKeyLine.isSome = true


lemma pre_suffix_depth {s p : ScannerState} {n : Nat} (hP : Pre s p n)
    (hfn : FlowNestingInv s) (j : Nat) (hlo : s.tokens.size ≤ j) :
    flowNesting p.tokens j = s.flowLevel := by
  have h := extend_depth (pre_depth hP) j hlo (fun k hk1 hk2 hk3 => by
    obtain ⟨t,ht,hv,-⟩ := hP.mid hk1 hk3
    rw [Array.getElem?_eq_getElem hk3] at ht
    rw [Option.some.inj ht]
    rcases hv with h | h <;> rw [h] <;> simp)
  exact h.trans hfn

lemma pre_suffix_not_marker {s p : ScannerState} {n : Nat} (hP : Pre s p n)
    (j : Nat) (hlo : s.tokens.size ≤ j) (hj : j < p.tokens.size) :
    p.tokens[j]!.val ≠ .flowEntry ∧ p.tokens[j]!.val ≠ .value := by
  rcases pre_new_plain hP hlo hj with he | he <;> simp [he]

lemma pre_quiet {s p : ScannerState} {n : Nat} (hP : Pre s p n)
    (hfn : FlowNestingInv s) {i d : Nat} (h : Quiet s.tokens i d)
    (hlevel : d ≤ s.flowLevel) : Quiet p.tokens i d :=
  quiet_extend h (pre_slots hP) (pre_depth hP)
    (fun j hlo _ => by rw [pre_suffix_depth hP hfn j hlo]; exact hlevel)
    (fun j hlo hj _ => pre_suffix_not_marker hP j hlo hj)

lemma pre_explicit_quiet {s p : ScannerState} {n : Nat} (hP : Pre s p n)
    (hfn : FlowNestingInv s) {d : Nat} (h : ExplicitQuiet s.tokens d)
    (hlevel : d ≤ s.flowLevel) : ExplicitQuiet p.tokens d :=
  explicit_extend h (pre_slots hP) (pre_depth hP)
    (fun j hlo _ => by rw [pre_suffix_depth hP hfn j hlo]; exact hlevel)
    (fun j hlo hj _ => pre_suffix_not_marker hP j hlo hj)

lemma pre_active_ready {s p : ScannerState} {c : Char}
    (hf : s.inFlow = true) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (h : s.simpleKeyAllowed = true ∨ s.simpleKey.possible = true ∨ s.explicitKeyLine.isSome = true) :
    p.simpleKey.possible = true ∨ p.explicitKeyLine.isSome = true := by
  have hfl : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨u,hu,hp⟩ := preprocess_inFlow_elim hfl hpre
  have huf : u.inFlow = true := by
    have he := skipToContent_preserves_flowLevel s u hu
    simpa [ScannerState.inFlow,he] using hf
  have hua := skipToContent_preserves_simpleKeyAllowed_inFlow s u hfl hu
  have hue := skipToContent_preserves_explicitKeyLine s u hu
  have huk := skipToContent_preserves_simpleKey s u hu
  unfold saveSimpleKey at hp
  split at hp
  · rename_i he
    rw [hp]
    exact .inr (by simpa [huf] using he)
  · rename_i he
    split at hp
    · rw [hp]
      exact .inl rfl
    · rename_i hn
      rw [hp,huk,hue]
      have hno : s.simpleKeyAllowed ≠ true := by rwa [hua] at hn
      exact h.resolve_left hno

lemma pre_explicit_line {s p : ScannerState} {c : Char}
    (hf : s.inFlow = true) (hpre : scanNextToken_preprocess s = .ok (some (p,c))) :
    p.explicitKeyLine = s.explicitKeyLine := by
  have hfl : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨u,hu,hp⟩ := preprocess_inFlow_elim hfl hpre
  rw [hp,L4YAML.Proofs.ExplicitKeyCoupling.saveSimpleKey_preserves_explicitKeyLine,
    skipToContent_preserves_explicitKeyLine s u hu]

lemma pre_frame {input : String} {s p : ScannerState} {n : Nat} {c : Char}
    (path : ScanPrefix input s) (hP : Pre s p n)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) (h : FrameEvidence s) :
    ReadyFrame p := by
  obtain ⟨_,hfn,_⟩ := fn_inv_of_prefix path
  have hlev := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have heks := L4YAML.Proofs.ScannerEkStack.preprocess_preserves_explicitKeyStack s p c hpre
  have hst := hP.stack
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsz := stack_size_eq_level hsync
  have hready (hf : p.inFlow = true) : p.simpleKey.possible = true ∨ p.explicitKeyLine.isSome = true := by
    have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hlev] using hf
    exact pre_active_ready hsf hpre (h.demand hsf)
  constructor
  · refine ⟨by rw [heks,hst]; exact h.stack,fun hf => .inr (hready hf),?_,?_,?_,?_,?_⟩
    · intro hf hp
      have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hlev] using hf
      rw [hlev]
      rcases hP.key with ⟨_,he⟩ | fresh
      · rw [he] at hp ⊢
        exact pre_quiet hP hfn (h.simple hsf hp) (Nat.le_refl _)
      · have hsize : s.tokens.size < p.tokens.size := by have := fresh.size; omega
        obtain ⟨_,_,hidx⟩ := fresh_ready hsf hpre hsize
        rw [hidx]
        refine ⟨hP.size_le,pre_suffix_depth hP hfn _ (Nat.le_refl _),?_,?_⟩
        · intro j hlo _; rw [pre_suffix_depth hP hfn j hlo]; exact Nat.le_refl _
        · intro j hlo hj _; exact pre_suffix_not_marker hP j hlo hj
    · intro hf hek
      have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hlev] using hf
      rw [pre_explicit_line hsf hpre] at hek
      rw [hlev]
      exact pre_explicit_quiet hP hfn (h.explicit hsf hek) (Nat.le_refl _)
    · intro j hj hjl
      rw [hst] at hjl ⊢
      rw [heks]
      exact h.parkDemand j hj hjl
    · intro j hj hjl hp
      rw [hst] at hjl hp
      rw [hst]
      exact pre_quiet hP hfn (h.parkSimple j hj hjl hp) (by omega)
    · intro j hj hjl hek
      rw [heks] at hjl hek
      have hsize := h.stack
      exact pre_explicit_quiet hP hfn (h.parkExplicit j hj hjl hek) (by omega)
  · exact hready


/-- Carry a suspended frame through one actual scanner append. It is
strictly below the scanner's active depth, so the new marker cannot
spend it. -/
lemma quiet_park {p q : ScannerState} {i d : Nat}
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hs : q.tokens.size = p.tokens.size+1)
    (h : Quiet p.tokens i d) (hbelow : d < p.flowLevel) (hle : d ≤ q.flowLevel) :
    Quiet q.tokens i d :=
  quiet_one h ht hd hs (by rw [hfnP]; omega) (by rwa [hfnQ])
    (by rw [hfnP]; intro he; omega)

lemma explicit_park {p q : ScannerState} {d : Nat}
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hs : q.tokens.size = p.tokens.size+1)
    (h : ExplicitQuiet p.tokens d) (hbelow : d < p.flowLevel) (hle : d ≤ q.flowLevel) :
    ExplicitQuiet q.tokens d :=
  explicit_one h ht hd hs (by rw [hfnP]; omega) (by rwa [hfnQ])
    (by rw [hfnP]; intro he; omega)

lemma frame_same {p q : ScannerState} (hp : ReadyFrame p)
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hs : p.inFlow = true → q.tokens.size = p.tokens.size+1)
    (hsync : FlowSync p) (hl : q.flowLevel = p.flowLevel)
    (hst : q.simpleKeyStack = p.simpleKeyStack) (heks : q.explicitKeyStack = p.explicitKeyStack)
    (hD : q.inFlow = true → q.simpleKeyAllowed = true ∨ q.simpleKey.possible = true ∨ q.explicitKeyLine.isSome = true)
    (hS : q.inFlow = true → SimpleQuiet q.tokens q.simpleKey q.flowLevel)
    (hE : q.inFlow = true → q.explicitKeyLine.isSome = true → ExplicitQuiet q.tokens q.flowLevel) :
    FrameEvidence q := by
  have hsz := stack_size_eq_level hsync
  refine ⟨by rw [hst,heks]; exact hp.stack,hD,hS,hE,?_,?_,?_⟩
  · intro j hj hjl
    rw [hst] at hjl ⊢
    rw [heks]
    exact hp.parkDemand j hj hjl
  · intro j hj hjl hposs
    rw [hst] at hjl hposs
    rw [hst]
    have hpf : p.inFlow = true := by unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
    exact quiet_park ht hd hfnP hfnQ (hs hpf) (hp.parkSimple j hj hjl hposs)
      (by omega) (by omega)
  · intro j hj hjl hek
    rw [heks] at hjl hek
    have hsz' := hp.stack
    have hpf : p.inFlow = true := by unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
    exact explicit_park ht hd hfnP hfnQ (hs hpf) (hp.parkExplicit j hj hjl hek)
      (by omega) (by omega)

lemma frame_push {p q : ScannerState} (hp : ReadyFrame p)
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hs : p.inFlow = true → q.tokens.size = p.tokens.size+1)
    (hsync : FlowSync p)
    (hl : q.flowLevel = p.flowLevel+1)
    (hst : q.simpleKeyStack = p.simpleKeyStack.push p.simpleKey)
    (heks : q.explicitKeyStack = p.explicitKeyStack.push (p.explicitKeyLine,p.explicitKeyCol))
    (ha : q.simpleKeyAllowed = true) (hclear : q.simpleKey.possible = false)
    (henone : q.explicitKeyLine = none)
    (hmark : q.tokens[p.tokens.size]!.val ≠ .flowEntry ∧ q.tokens[p.tokens.size]!.val ≠ .value) :
    FrameEvidence q := by
  have hsz := stack_size_eq_level hsync
  have hsz' := hp.stack
  refine ⟨by rw [hst,heks]; simp [hsz'],fun _ => .inl ha,?_,?_,?_,?_,?_⟩
  · intro _ he; rw [hclear] at he; cases he
  · intro _ he; rw [henone] at he; cases he
  · intro j hj hjl
    rw [hst,Array.size_push] at hjl
    by_cases hlt : j < p.simpleKeyStack.size
    · have hkey : q.simpleKeyStack[j]! = p.simpleKeyStack[j]! := by
        rw [hst,getElem!_pos _ _ (by simp; omega),getElem!_pos p.simpleKeyStack j hlt]
        simp [Array.getElem_push,hlt]
      have hek : q.explicitKeyStack[j]! = p.explicitKeyStack[j]! := by
        have he : j < p.explicitKeyStack.size := by omega
        rw [heks,getElem!_pos _ _ (by simp; omega),getElem!_pos p.explicitKeyStack j he]
        simp [Array.getElem_push,he]
      rw [hkey,hek]
      exact hp.parkDemand j hj hlt
    · have hjEq : j = p.simpleKeyStack.size := by omega
      have hpf : p.inFlow = true := by unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
      have hkey : q.simpleKeyStack[j]! = p.simpleKey := by
        rw [hst,hjEq,getElem!_pos _ _ (by simp)]
        simp [Array.getElem_push]
      have hek : q.explicitKeyStack[j]! = (p.explicitKeyLine,p.explicitKeyCol) := by
        have he : j = p.explicitKeyStack.size := by omega
        rw [heks,he,getElem!_pos _ _ (by simp)]
        simp [Array.getElem_push]
      rw [hkey,hek]
      exact hp.ready hpf
  · intro j hj hjl hposs
    rw [hst,Array.size_push] at hjl
    have hpf : p.inFlow = true := by unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
    by_cases hlt : j < p.simpleKeyStack.size
    · have hkey : q.simpleKeyStack[j]! = p.simpleKeyStack[j]! := by
        rw [hst,getElem!_pos _ _ (by simp; omega),getElem!_pos p.simpleKeyStack j hlt]
        simp [Array.getElem_push,hlt]
      rw [hkey] at hposs ⊢
      exact quiet_park ht hd hfnP hfnQ (hs hpf) (hp.parkSimple j hj hlt hposs)
        (by omega) (by omega)
    · have hjEq : j = p.simpleKeyStack.size := by omega
      have hkey : q.simpleKeyStack[j]! = p.simpleKey := by
        rw [hst,hjEq,getElem!_pos _ _ (by simp)]
        simp [Array.getElem_push]
      rw [hkey] at hposs
      have h := hp.simple hpf hposs
      rw [hkey,show j=p.flowLevel by omega]
      exact quiet_one h ht hd (hs hpf) (by rw [hfnP]; omega)
        (by rw [hfnQ]; omega) (fun _ => hmark)
  · intro j hj hjl hek
    rw [heks,Array.size_push] at hjl
    have hpf : p.inFlow = true := by unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
    by_cases hlt : j < p.explicitKeyStack.size
    · have he : q.explicitKeyStack[j]! = p.explicitKeyStack[j]! := by
        rw [heks,getElem!_pos _ _ (by simp; omega),getElem!_pos p.explicitKeyStack j hlt]
        simp [Array.getElem_push,hlt]
      rw [he] at hek
      exact explicit_park ht hd hfnP hfnQ (hs hpf) (hp.parkExplicit j hj hlt hek)
        (by omega) (by omega)
    · have hjEq : j = p.explicitKeyStack.size := by omega
      have he : q.explicitKeyStack[j]! = (p.explicitKeyLine,p.explicitKeyCol) := by
        rw [heks,hjEq,getElem!_pos _ _ (by simp)]
        simp [Array.getElem_push]
      rw [he] at hek
      have h := hp.explicit hpf hek
      rw [show j=p.flowLevel by omega]
      exact explicit_one h ht hd (hs hpf) (by rw [hfnP]; omega)
        (by rw [hfnQ]; omega) (fun _ => hmark)


lemma frame_pop {p q : ScannerState} (hp : ReadyFrame p)
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hs : p.inFlow = true → q.tokens.size = p.tokens.size+1)
    (hsync : FlowSync p)
    (hl : q.flowLevel = p.flowLevel-1)
    (hst : q.simpleKeyStack = p.simpleKeyStack.pop)
    (heks : q.explicitKeyStack = p.explicitKeyStack.pop)
    (hk : q.simpleKey = p.simpleKeyStack.back?.getD {})
    (hek : q.explicitKeyLine = (p.explicitKeyStack.back?.getD (none,-1)).1) :
    FrameEvidence q := by
  have hsz := stack_size_eq_level hsync
  have hsz' := hp.stack
  have restored (hflow : q.inFlow = true) :
      q.simpleKey = p.simpleKeyStack[q.flowLevel]! ∧
      q.explicitKeyLine = p.explicitKeyStack[q.flowLevel]!.1 ∧
      0 < q.flowLevel ∧ q.flowLevel < p.simpleKeyStack.size := by
    have hpos : 0 < q.flowLevel := by simpa [ScannerState.inFlow] using hflow
    have hi : q.flowLevel < p.simpleKeyStack.size := by omega
    have hie : q.flowLevel < p.explicitKeyStack.size := by omega
    have hidx : p.simpleKeyStack.size-1 = q.flowLevel := by omega
    have hidx' : p.explicitKeyStack.size-1 = q.flowLevel := by omega
    refine ⟨?_,?_,hpos,hi⟩
    · rw [hk]
      unfold Array.back?
      rw [hidx,Array.getElem?_eq_getElem hi,getElem!_pos p.simpleKeyStack _ hi]
      rfl
    · rw [hek]
      unfold Array.back?
      rw [hidx',Array.getElem?_eq_getElem hie,getElem!_pos p.explicitKeyStack _ hie]
      rfl
  refine ⟨by rw [hst,heks,Array.size_pop,Array.size_pop,hsz'],?_,?_,?_,?_,?_,?_⟩
  · intro hflow
    obtain ⟨hk',hek',hpos,hi⟩ := restored hflow
    rw [hk',hek']
    exact .inr (hp.parkDemand _ hpos hi)
  · intro hflow hposs
    obtain ⟨hk',_,hpos,hi⟩ := restored hflow
    rw [hk'] at hposs ⊢
    have hpf : p.inFlow = true := by unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
    exact quiet_park ht hd hfnP hfnQ (hs hpf) (hp.parkSimple _ hpos hi hposs)
      (by omega) (Nat.le_refl _)
  · intro hflow hposs
    obtain ⟨_,hek',hpos,hi⟩ := restored hflow
    rw [hek'] at hposs
    have hpf : p.inFlow = true := by unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
    exact explicit_park ht hd hfnP hfnQ (hs hpf) (hp.parkExplicit _ hpos (by omega) hposs)
      (by omega) (Nat.le_refl _)
  · intro j hj hjl
    have hlt : j < p.simpleKeyStack.size := by rw [hst,Array.size_pop] at hjl; omega
    have hlte : j < q.explicitKeyStack.size := by rw [hst,Array.size_pop] at hjl; rw [heks,Array.size_pop]; omega
    have hltpe : j < p.explicitKeyStack.size := by omega
    have he : q.simpleKeyStack[j]! = p.simpleKeyStack[j]! := by
      rw [getElem!_pos q.simpleKeyStack j hjl,getElem!_pos p.simpleKeyStack j hlt]
      simp [hst]
    have he' : q.explicitKeyStack[j]! = p.explicitKeyStack[j]! := by
      rw [getElem!_pos q.explicitKeyStack j hlte,getElem!_pos p.explicitKeyStack j hltpe]
      simp [heks]
    rw [he,he']
    exact hp.parkDemand j hj hlt
  · intro j hj hjl hposs
    have hlt : j < p.simpleKeyStack.size := by rw [hst,Array.size_pop] at hjl; omega
    have he : q.simpleKeyStack[j]! = p.simpleKeyStack[j]! := by
      rw [getElem!_pos q.simpleKeyStack j hjl,getElem!_pos p.simpleKeyStack j hlt]
      simp [hst]
    have hpf : p.inFlow = true := by unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
    rw [he] at hposs ⊢
    have hle : j ≤ q.flowLevel := by rw [hst,Array.size_pop] at hjl; omega
    exact quiet_park ht hd hfnP hfnQ (hs hpf) (hp.parkSimple j hj hlt hposs) (by omega) hle
  · intro j hj hjl hposs
    have hlt : j < p.explicitKeyStack.size := by rw [heks,Array.size_pop] at hjl; omega
    have he : q.explicitKeyStack[j]! = p.explicitKeyStack[j]! := by
      rw [getElem!_pos q.explicitKeyStack j hjl,getElem!_pos p.explicitKeyStack j hlt]
      simp [heks]
    have hpf : p.inFlow = true := by unfold ScannerState.inFlow; simp only [decide_eq_true_eq]; omega
    rw [he] at hposs
    have hle : j ≤ q.flowLevel := by rw [heks,Array.size_pop] at hjl; omega
    exact explicit_park ht hd hfnP hfnQ (hs hpf) (hp.parkExplicit j hj hlt hposs) (by omega) hle


lemma content_key_fields {p q : ScannerState} {c : Char} (hf : p.inFlow = true)
    (h : scanNextToken_dispatchContent p c = .ok q) :
    q.simpleKey.possible = p.simpleKey.possible ∧ q.simpleKey.tokenIndex = p.simpleKey.tokenIndex := by
  by_cases ha : c = '&'
  · subst c; rw [(dispatchContent_anchor_simpleKey h).1]; exact ⟨rfl,rfl⟩
  by_cases hb : c = '!'
  · subst c; rw [(dispatchContent_tag_simpleKey h).1]; exact ⟨rfl,rfl⟩
  have hnot : c ≠ '|' ∧ c ≠ '>' := by
    constructor <;> intro he <;> subst c <;> simp [scanNextToken_dispatchContent,hf,bind,Except.bind] at h
  have he := (dispatchContent_value_key_facts h ha hb hnot.1 hnot.2).1
  exact ⟨he.1,he.2.1⟩

lemma content_frame {p q : ScannerState} {c : Char} (hp : ReadyFrame p)
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hs : p.inFlow = true → q.tokens.size = p.tokens.size+1) (hsync : FlowSync p)
    (h : scanNextToken_dispatchContent p c = .ok q) : FrameEvidence q := by
  have hl := dispatchContent_preserves_flowLevel p c q h
  have hst := dispatchContent_preserves_simpleKeyStack p c q h
  have heks := L4YAML.Proofs.ScannerEkStack.dispatchContent_preserves_explicitKeyStack p c q h
  have hek := L4YAML.Proofs.ExplicitKeyCoupling.dispatchContent_preserves_explicitKeyLine p c q h
  have hm : q.tokens[p.tokens.size]!.val ≠ .flowEntry ∧ q.tokens[p.tokens.size]!.val ≠ .value := by
    obtain ⟨t,hbody,hpush⟩ := dispatchContent_tokens_push_node h
    rw [hpush,push_getElem!_top]
    cases t <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty]
  have flow (hf : q.inFlow = true) : p.inFlow = true := by
    simpa [ScannerState.inFlow,hl] using hf
  apply frame_same hp ht hd hfnP hfnQ hs hsync hl hst heks
  · intro hf
    obtain ⟨he,_⟩ := content_key_fields (flow hf) h
    rw [he,hek]
    exact .inr (hp.ready (flow hf))
  · intro hf hposs
    obtain ⟨he,hi⟩ := content_key_fields (flow hf) h
    rw [he] at hposs
    rw [hi,hl]
    exact quiet_one (hp.simple (flow hf) hposs) ht hd (hs (flow hf))
      (by rw [hfnP]; omega) (by rw [hfnQ,hl]; omega) (fun _ => hm)
  · intro hf hposs
    rw [hek] at hposs
    rw [hl]
    exact explicit_one (hp.explicit (flow hf) hposs) ht hd (hs (flow hf))
      (by rw [hfnP]; omega) (by rw [hfnQ,hl]; omega) (fun _ => hm)

lemma flow_frame {p q : ScannerState} {c : Char} (hp : ReadyFrame p)
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hs : p.inFlow = true → q.tokens.size = p.tokens.size+1) (hsync : FlowSync p)
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some q)) : FrameEvidence q := by
  replace h := peel_flowAdj h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · have he := Option.some.inj (Except.ok.inj h)
    subst he
    apply frame_push hp ht hd hfnP hfnQ hs hsync
      (L4YAML.Proofs.EmitterScannability.scanFlowSequenceStart_flowLevel_eq p)
      (scanFlowSequenceStart_stack_pushed p) (scanFlowSequenceStart_ek_pushed p)
      rfl (scanFlowSequenceStart_simpleKey_cleared p) rfl
    rw [scanFlowSequenceStart_tokens,push_getElem!_top]
    simp
  · split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · have he := Option.some.inj (Except.ok.inj h)
            subst he
            exact frame_pop hp ht hd hfnP hfnQ hs hsync
              (by rw [L4YAML.Proofs.EmitterScannability.scanFlowSequenceEnd_flowLevel]; split <;> omega)
              (scanFlowSequenceEnd_stack_popped p) (scanFlowSequenceEnd_ekstack_popped p)
              (scanFlowSequenceEnd_simpleKey_restored p) (scanFlowSequenceEnd_ek_restored p)
    · split at h
      · have he := Option.some.inj (Except.ok.inj h)
        subst he
        apply frame_push hp ht hd hfnP hfnQ hs hsync
          (L4YAML.Proofs.EmitterScannability.scanFlowMappingStart_flowLevel_eq p)
          (scanFlowMappingStart_stack_pushed p) (scanFlowMappingStart_ek_pushed p)
          rfl (scanFlowMappingStart_simpleKey_cleared p) rfl
        rw [scanFlowMappingStart_tokens,push_getElem!_top]
        simp
      · split at h
        · split at h
          · simp at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · have he := Option.some.inj (Except.ok.inj h)
                subst he
                exact frame_pop hp ht hd hfnP hfnQ hs hsync
                  (by rw [L4YAML.Proofs.EmitterScannability.scanFlowMappingEnd_flowLevel]; split <;> omega)
                  (scanFlowMappingEnd_stack_popped p) (scanFlowMappingEnd_ekstack_popped p)
                  (scanFlowMappingEnd_simpleKey_restored p) (scanFlowMappingEnd_ek_restored p)
        · split at h
          · split at h
            · simp at h
            · split at h
              · simp at h
              · rename_i sfe hfe
                have he := Option.some.inj (Except.ok.inj h)
                subst he
                apply frame_same hp ht hd hfnP hfnQ hs hsync
                  (scanFlowEntry_preserves_flowLevel _ _ hfe)
                  (scanFlowEntry_preserves_simpleKeyStack _ _ hfe)
                  (L4YAML.Proofs.ScannerEkStack.scanFlowEntry_preserves_explicitKeyStack _ _ hfe)
                · intro _; exact .inl (L4YAML.Proofs.IndentReplay.scanFlowEntry_allowed _ _ hfe)
                · intro _ he; rw [scanFlowEntry_clears_simpleKey _ _ hfe] at he; cases he
                · intro _ he; rw [L4YAML.Proofs.ExplicitKeyCoupling.scanFlowEntry_explicitKeyLine_none _ _ hfe] at he; cases he
          · simp at h


lemma new_explicit_quiet {p q : ScannerState} (hd : DepthKept p.tokens q.tokens)
    (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hs : q.tokens.size = p.tokens.size+1) (hl : q.flowLevel = p.flowLevel)
    (hk : q.tokens[p.tokens.size]!.val = .key) : ExplicitQuiet q.tokens q.flowLevel := by
  have he : flowNesting q.tokens p.tokens.size = q.flowLevel := by
    rw [depth_kept hd _ (Nat.le_refl _),hfnP,hl]
  refine ⟨p.tokens.size,by omega,hk,by omega,he,?_,?_⟩
  · intro j hj1 hj2
    have heq : j = p.tokens.size ∨ j = q.tokens.size := by omega
    rcases heq with rfl | rfl
    · rw [he]; exact Nat.le_refl _
    · rw [hfnQ]; exact Nat.le_refl _
  · intro j hj1 hj2 _
    have heq : j = p.tokens.size := by omega
    subst j
    simp [hk]

lemma block_frame {p q : ScannerState} {c : Char} (hp : ReadyFrame p)
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hs : p.inFlow = true → q.tokens.size = p.tokens.size+1) (hsync : FlowSync p)
    (h : scanNextToken_dispatchBlockIndicators p c = .ok (some q)) : FrameEvidence q := by
  have hl := dispatchBlockIndicators_preserves_flowLevel p c q h
  have hst := dispatchBlockIndicators_preserves_simpleKeyStack p c q h
  have heks := L4YAML.Proofs.ScannerEkStack.dispatchBlockIndicators_preserves_explicitKeyStack p c q h
  by_cases hf : p.inFlow = true
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim h with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · unfold scanNextToken_dispatchBlockIndicators at h
      simp [hf,pure,Except.pure] at h
    · have he := scanKey_inFlow_eq hf e
      have htoks := scanKey_inFlow_tokens hf e
      apply frame_same hp ht hd hfnP hfnQ hs hsync hl hst heks
      · intro _; exact .inl (by rw [he])
      · intro _ he'; rw [he] at he'; cases he'
      · intro _ _
        apply new_explicit_quiet hd hfnP hfnQ (hs hf) hl
        rw [htoks,push_getElem!_top]
    · obtain ⟨_,hal,hek,hcl,_,_,_,_⟩ := scanValue_inFlow_facts hf e
      apply frame_same hp ht hd hfnP hfnQ hs hsync hl hst heks
      · intro _; exact .inl hal
      · intro _ he'; rw [hcl] at he'; cases he'
      · intro _ he'; rw [hek] at he'; cases he'
  · have hn : q.inFlow ≠ true := by
      intro hq
      exact hf (by simpa [ScannerState.inFlow,hl] using hq)
    exact frame_same hp ht hd hfnP hfnQ hs hsync hl hst heks
      (fun hf => (hn hf).elim) (fun hf => (hn hf).elim) (fun hf => (hn hf).elim)

lemma frame_after {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q)) (hD : Disp p q)
    (hka : AllKeysPlaceholderInv p) (hfnP : FlowNestingInv p) (hfnQ : FlowNestingInv q)
    (hsyncP : FlowSync p) (hp : ReadyFrame p) : FrameEvidence q := by
  have ht := disp_slots hD hka
  have hd := disp_depth hD hka
  have hs := L4YAML.Tests.Guards.FlowKeyCarrier.step_appends_inFlow path hpre hscan
  have hlev := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hreadyA : ReadyFrame (adOf p) := by
    unfold adOf
    split
    · exact ⟨⟨hp.stack,hp.demand,hp.simple,hp.explicit,hp.parkDemand,hp.parkSimple,hp.parkExplicit⟩,hp.ready⟩
    · exact hp
  have htA : SlotTransport (adOf p).tokens q.tokens := by rwa [hadtok]
  have hdA : DepthKept (adOf p).tokens q.tokens := by rwa [hadtok]
  have hfnA : FlowNestingInv (adOf p) := by unfold adOf; split <;> exact hfnP
  have hsyncA : FlowSync (adOf p) := by unfold adOf; split <;> exact hsyncP
  have hsA : (adOf p).inFlow = true → q.tokens.size = (adOf p).tokens.size+1 := by
    intro hf
    rw [hadtok]
    apply hs
    unfold adOf at hf; split at hf <;> exact hf
  obtain ⟨p',c',he,harms⟩ := step_arms hscan
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · have hl := dispatchStructural_preserves_flowLevel p c q hstruct
    have hst := dispatchStructural_preserves_simpleKeyStack p c q hstruct
    have heks := L4YAML.Proofs.ScannerEkStack.dispatchStructural_preserves_explicitKeyStack p c q hstruct
    have hn : q.inFlow ≠ true := by
      intro hq
      have hpf : p.inFlow = true := by simpa [ScannerState.inFlow,hl] using hq
      have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hlev] using hpf
      have had := (preprocess_preserves_allowDirectives s p c hpre).trans (no_directive_in_flow_of_prefix path hsf)
      exact dispatchStructural_inFlow_no_success p q c hpf had hstruct
    exact frame_same hp ht hd hfnP hfnQ hs hsyncP hl hst heks
      (fun hf => (hn hf).elim) (fun hf => (hn hf).elim) (fun hf => (hn hf).elim)
  · exact flow_frame hreadyA htA hdA hfnA hfnQ hsA hsyncA hflow
  · exact block_frame hreadyA htA hdA hfnA hfnQ hsA hsyncA hblock
  · exact content_frame hreadyA htA hdA hfnA hfnQ hsA hsyncA hcontent

lemma frame_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (he : FrameEvidence s) (h : scanNextToken s = .ok (some q)) : FrameEvidence q := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,hfn,hak⟩ := fn_inv_of_prefix path
  obtain ⟨_,hfnQ,_⟩ := fn_inv_of_prefix (path.step h)
  have hready := pre_frame path hP hpre he
  have hfnP := preprocess_preserves_FlowNestingInv s p c hfn hpre
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := FlowSync_preprocess s p c hpre hsync
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have fin : Disp p q → FrameEvidence q := fun hD =>
    frame_after path hpre h hD hkaP hfnP hfnQ hsyncP hready
  have hpk := preprocess_peek_eq s p c hpre
  have had : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
  have hpk' : (adOf p).peek? = some c := had.trans hpk
  rcases harm with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · rcases structural_elim hstruct with ⟨hnf,hat,rfl⟩ | he | hd
    · obtain ⟨sp,hcorr⟩ := corr_of_prefix path
      obtain ⟨spp,hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
      have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [L4YAML.Tests.Guards.TopKeyTransport.stack_size_eq_level hsyncP]
        simpa [ScannerState.inFlow] using hnf
      have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simpa [ScannerState.inFlow,hfl] using hnf) hpre
      exact fin (disp_docStart (docStart_line hcp hat hnic) hst)
    · exact fin (disp_docEnd he)
    · exact fin (disp_directive hd)
  · exact fin (disp_ad (disp_flow hflow))
  · refine fin (disp_ad ?_)
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · exact disp_blockEntry hpk' e
    · exact disp_key hpk' e
    · exact disp_value hpk' e
  · exact fin (disp_ad (disp_content hcontent))

lemma frame_seed (input : String) : FrameEvidence (scanSeed input) := by
  let s := scanSeed input
  have hflow : s.inFlow = false := by
    unfold s scanSeed; split
    · unfold ScannerState.inFlow; rw [consumeBOM_preserves_flowLevel]
      simp [ScannerState.mk',ScannerState.emit]
    · simp [ScannerState.inFlow,ScannerState.mk',ScannerState.emit]
  have hss : s.simpleKeyStack = #[] := by
    unfold s scanSeed; split
    · rw [consumeBOM_preserves_simpleKeyStack]; rfl
    · rfl
  have hes : s.explicitKeyStack = #[] := by
    unfold s scanSeed; split
    · unfold ScannerState.consumeBOM; dsimp only []; rw [advance_preserves_explicitKeyStack]; rfl
    · rfl
  have hn : s.inFlow ≠ true := by simp [hflow]
  refine ⟨by rw [hss,hes]; rfl,fun hf => (hn hf).elim,fun hf => (hn hf).elim,
    fun hf => (hn hf).elim,?_,?_,?_⟩
  all_goals
    intro j hj hjl
    first | (rw [hss] at hjl; simp at hjl) | (rw [hes] at hjl; simp at hjl)

lemma frame_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    FrameEvidence s := by
  induction path with
  | seed => exact frame_seed input
  | step prev h ih => exact frame_step prev ih h


/-- A key marker inside an unbroken pending frame justifies the value
marker appended at the frame's end. -/
lemma witness_of_quiet {p q : ScannerState} {start i : Nat}
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfn : FlowNestingInv p) (hs : q.tokens.size = p.tokens.size+1)
    (hq : Quiet p.tokens start p.flowLevel)
    (hsi : start ≤ i) (hi : i < p.tokens.size)
    (hkey : q.tokens[i]!.val = .key)
    (hiDepth : flowNesting p.tokens i = p.flowLevel) :
    ∃ i, i < p.tokens.size ∧ q.tokens[i]!.val = .key ∧
      flowNesting q.tokens i = flowNesting q.tokens p.tokens.size ∧
      (∀ k, i ≤ k → k ≤ p.tokens.size → flowNesting q.tokens p.tokens.size ≤ flowNesting q.tokens k) ∧
      (∀ k, i < k → k < p.tokens.size →
        flowNesting q.tokens k = flowNesting q.tokens p.tokens.size →
        q.tokens[k]!.val ≠ .flowEntry ∧ q.tokens[k]!.val ≠ .value) := by
  have hend : flowNesting q.tokens p.tokens.size = p.flowLevel := (depth_kept hd _ (Nat.le_refl _)).trans hfn
  refine ⟨i,hi,hkey,?_,?_,?_⟩
  · rw [depth_kept hd i (by omega),hend,hiDepth]
  · intro k h1 h2
    rw [hend,depth_kept hd k h2]
    exact hq.2.2.1 k (by omega) h2
  · intro k h1 h2 he
    rw [hend,depth_kept hd k (by omega)] at he
    have hm := hq.2.2.2 k (by omega) h2 he
    obtain ⟨hsz,hslot⟩ := ht
    rw [getElem!_pos p.tokens k h2] at hm
    rw [getElem!_pos q.tokens k (by omega)]
    rcases hslot k h2 with hkeep | ⟨_,hnew | hnew⟩
    · rwa [hkeep]
    · simp [hnew]
    · simp [hnew]

lemma value_append_witness {p q : ScannerState}
    (ht : SlotTransport p.tokens q.tokens) (hd : DepthKept p.tokens q.tokens)
    (hfn : FlowNestingInv p) (hk : AllKeysPlaceholderInv p)
    (hp : ReadyFrame p) (hf : p.inFlow = true) (h : scanValue p = .ok q) :
    ∃ i, i < p.tokens.size ∧ q.tokens[i]!.val = .key ∧
      flowNesting q.tokens i = flowNesting q.tokens p.tokens.size ∧
      (∀ k, i ≤ k → k ≤ p.tokens.size → flowNesting q.tokens p.tokens.size ≤ flowNesting q.tokens k) ∧
      (∀ k, i < k → k < p.tokens.size →
        flowNesting q.tokens k = flowNesting q.tokens p.tokens.size →
        q.tokens[k]!.val ≠ .flowEntry ∧ q.tokens[k]!.val ≠ .value) := by
  have hsize := (scanValue_inFlow_facts hf h).1
  have hkc : (scanValueClearKey p).inFlow = true := by
    unfold ScannerState.inFlow
    rwa [L4YAML.Proofs.EmitterScannability.scanValueClearKey_preserves_flowLevel]
  rcases scanValuePrepare_inFlow_tokens hkc with ⟨hfalse,hprep⟩ | ⟨htrue,hprep⟩
  · have hsz : q.tokens.size = p.tokens.size+1 := by
      rw [hsize,hprep,scanValueClearKey_preserves_tokens,Array.size_push]
    have hek : p.explicitKeyLine.isSome = true := by
      cases he : p.explicitKeyLine with
      | some _ => rfl
      | none =>
        have hposs : p.simpleKey.possible = true := (hp.ready hf).resolve_right (by simp [he])
        rw [scanValueClearKey_id_of_ekLine_none he,hposs] at hfalse
        cases hfalse
    obtain ⟨i,hi,hkey,hq⟩ := hp.explicit hf hek
    have hk' : q.tokens[i]!.val = .key := by
      obtain ⟨hsz',hslot⟩ := ht
      rw [getElem!_pos p.tokens i hi] at hkey
      rw [getElem!_pos q.tokens i (by omega)]
      rcases hslot i hi with heq | ⟨hph,_⟩
      · rwa [heq]
      · rw [hph] at hkey; cases hkey
    exact witness_of_quiet ht hd hfn hsz hq (Nat.le_refl _) hi hk' hq.2.1
  · have hkey := scanValueClearKey_keeps p htrue
    have hposs : p.simpleKey.possible = true := by rwa [hkey] at htrue
    have hslot := hk.1 hposs
    have hi : p.simpleKey.tokenIndex+1 < p.tokens.size := hslot.2.1
    rw [hprep,scanValueClearKey_preserves_tokens,hkey] at hsize
    have hsz : q.tokens.size = p.tokens.size+1 := by rw [hsize,Array.size_push,Array.size_setIfInBounds]
    have hq := hp.simple hf hposs
    have hph := hslot.2.2.1 (by omega)
    have hs := L4YAML.Proofs.ParserWellBehaved.flowNesting_non_flow_step p.tokens p.simpleKey.tokenIndex (by omega)
      (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide)
    have hd' : flowNesting p.tokens (p.simpleKey.tokenIndex+1) = p.flowLevel := hs.trans hq.2.1
    have hk' : q.tokens[p.simpleKey.tokenIndex+1]!.val = .key := by
      rw [hsize,push_getElem!_below _ (by simpa only [Array.size_setIfInBounds] using hi),
        setIfInBounds_getElem!_self hi]
    exact witness_of_quiet ht hd hfn hsz hq (by omega) hi hk' hd'


lemma value_witness_old {a b : Array PT} (ht : SlotTransport a b) (hd : DepthKept a b)
    (h : ValueWitness a) {j : Nat} (hj : j < a.size) (hf : 0 < flowNesting b j)
    (hval : b[j]!.val = .value) :
    ∃ i, i < j ∧ b[i]!.val = .key ∧ flowNesting b i = flowNesting b j ∧
      (∀ k, i ≤ k → k ≤ j → flowNesting b j ≤ flowNesting b k) ∧
      (∀ k, i < k → k < j → flowNesting b k = flowNesting b j →
        b[k]!.val ≠ .flowEntry ∧ b[k]!.val ≠ .value) := by
  obtain ⟨hs,hslot⟩ := ht
  have hbj : j < b.size := by omega
  rw [getElem!_pos b j hbj] at hval
  have hold : a[j]!.val = .value := by
    rw [getElem!_pos a j hj]
    rcases hslot j hj with he | ⟨_,he | he⟩
    · rwa [he] at hval
    · rw [he] at hval; cases hval
    · rw [he] at hval; cases hval
  have he := depth_kept hd j (by omega)
  obtain ⟨i,hij,hkey,hdepth,hfloor,hmark⟩ := h j hj (by omega) hold
  have hi : i < a.size := by omega
  have hib : i < b.size := by omega
  refine ⟨i,hij,?_,?_,?_,?_⟩
  · rw [getElem!_pos a i hi] at hkey
    rw [getElem!_pos b i hib]
    rcases hslot i hi with heq | ⟨hph,_⟩
    · rwa [heq]
    · rw [hph] at hkey; cases hkey
  · rw [depth_kept hd i (by omega),he,hdepth]
  · intro k h1 h2
    rw [he,depth_kept hd k (by omega)]
    exact hfloor k h1 h2
  · intro k h1 h2 hf
    rw [he,depth_kept hd k (by omega)] at hf
    have hnot := hmark k h1 h2 hf
    have hka : k < a.size := by omega
    have hkb : k < b.size := by omega
    rw [getElem!_pos a k hka] at hnot
    rw [getElem!_pos b k hkb]
    rcases hslot k hka with heq | ⟨_,heq | heq⟩
    · rwa [heq]
    · simp [heq]
    · simp [heq]

lemma value_pre {s p : ScannerState} {n : Nat} (hP : Pre s p n)
    (h : ValueWitness s.tokens) : ValueWitness p.tokens := by
  intro j hj hf hval
  by_cases hold : j < s.tokens.size
  · exact value_witness_old (pre_slots hP) (pre_depth hP) h hold hf hval
  · rcases pre_new_plain hP (by omega) hj with he | he <;> rw [he] at hval <;> cases hval

lemma value_new {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hscan : scanNextToken s = .ok (some q))
    (hD : Disp p q) (hk : AllKeysPlaceholderInv p) (hfn : FlowNestingInv p)
    (hready : ReadyFrame p) (j : Nat) (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hf : 0 < flowNesting q.tokens j) (hv : q.tokens[j]!.val = .value) :
    ∃ i, i < j ∧ q.tokens[i]!.val = .key ∧ flowNesting q.tokens i = flowNesting q.tokens j ∧
      (∀ k, i ≤ k → k ≤ j → flowNesting q.tokens j ≤ flowNesting q.tokens k) ∧
      (∀ k, i < k → k < j → flowNesting q.tokens k = flowNesting q.tokens j →
        q.tokens[k]!.val ≠ .flowEntry ∧ q.tokens[k]!.val ≠ .value) := by
  obtain ⟨_,hsize⟩ := actual_positive_append path hpre hscan hD hk hfn j hlo hj hf
  have hje : j = p.tokens.size := by omega
  have hpf := flow_of_single_append hD hk hfn hsize j hlo hj hf
  have hslevel := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hsf : s.inFlow = true := by simpa [ScannerState.inFlow,hslevel] using hpf
  have haa := (preprocess_preserves_allowDirectives s p c hpre).trans (no_directive_in_flow_of_prefix path hsf)
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  have hreadyA : ReadyFrame (adOf p) := by
    unfold adOf
    split
    · exact ⟨⟨hready.stack,hready.demand,hready.simple,hready.explicit,
        hready.parkDemand,hready.parkSimple,hready.parkExplicit⟩,hready.ready⟩
    · exact hready
  have hkaA : AllKeysPlaceholderInv (adOf p) := by unfold adOf; split <;> exact hk
  have htA : SlotTransport (adOf p).tokens q.tokens := by rw [hadtok]; exact disp_slots hD hk
  have hdA : DepthKept (adOf p).tokens q.tokens := by rw [hadtok]; exact disp_depth hD hk
  have hfnA : FlowNestingInv (adOf p) := by unfold adOf; split <;> exact hfn
  have hlast : (vals q).getLast? = some .value := by
    unfold vals toks
    rw [List.getLast?_map,List.getLast?_eq_getElem?,Array.length_toList,
      show q.tokens.size-1 = j by omega,Array.getElem?_toList,Array.getElem?_eq_getElem hj]
    rw [getElem!_pos q.tokens j hj] at hv
    simp [hv]
  obtain ⟨p',c',he,harms⟩ := step_arms hscan
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  rcases harms with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · exact (dispatchStructural_inFlow_no_success p q c hpf haa hstruct).elim
  · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
    rw [ht] at hlast
    simp at hlast
    subst t
    simp [isBracket] at hm
  · have hpfa : (adOf p).inFlow = true := hadflow.trans hpf
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · unfold scanNextToken_dispatchBlockIndicators at hblock
      simp [hpfa,pure,Except.pure] at hblock
    · unfold vals toks at hlast
      rw [scanKey_inFlow_tokens hpfa e] at hlast
      simp [vals,toks] at hlast
    · have hw := value_append_witness htA hdA hfnA hkaA hreadyA hpfa e
      rw [hadtok] at hw
      rwa [hje]
  · obtain ⟨t,ht,hplain⟩ := dispatchContent_pushPlain (adOf p) c q hcontent
    rw [ht] at hlast; simp at hlast
    subst t; simp [plainTok] at hplain

lemma value_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (h : ValueWitness s.tokens) (hscan : scanNextToken s = .ok (some q)) : ValueWitness q.tokens := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms hscan
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,hfn,hak⟩ := fn_inv_of_prefix path
  have hp := value_pre hP h
  have hready := pre_frame path hP hpre (frame_of_prefix path)
  have hfnP := preprocess_preserves_FlowNestingInv s p c hfn hpre
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := FlowSync_preprocess s p c hpre hsync
  have hfl := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have fin (hD : Disp p q) : ValueWitness q.tokens := by
    intro j hj hf hv
    by_cases hold : j < p.tokens.size
    · exact value_witness_old (disp_slots hD hkaP) (disp_depth hD hkaP) hp hold hf hv
    · exact value_new path hpre hscan hD hkaP hfnP hready j (by omega) hj hf hv
  have hpk := preprocess_peek_eq s p c hpre
  have had : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
  have hpk' : (adOf p).peek? = some c := had.trans hpk
  rcases harm with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · rcases structural_elim hstruct with ⟨hnf,hat,rfl⟩ | he | hd
    · obtain ⟨sp,hcorr⟩ := corr_of_prefix path
      obtain ⟨spp,hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
      have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [L4YAML.Tests.Guards.TopKeyTransport.stack_size_eq_level hsyncP]
        simpa [ScannerState.inFlow] using hnf
      have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simpa [ScannerState.inFlow,hfl] using hnf) hpre
      exact fin (disp_docStart (docStart_line hcp hat hnic) hst)
    · exact fin (disp_docEnd he)
    · exact fin (disp_directive hd)
  · exact fin (disp_ad (disp_flow hflow))
  · refine fin (disp_ad ?_)
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · exact disp_blockEntry hpk' e
    · exact disp_key hpk' e
    · exact disp_value hpk' e
  · exact fin (disp_ad (disp_content hcontent))

lemma value_seed (input : String) : ValueWitness (scanSeed input).tokens := by
  have hs : ValueWitness ((ScannerState.mk' input).emit .streamStart).tokens := by
    intro j hj hf hk
    have he : j = 0 := by simp [ScannerState.emit,ScannerState.mk'] at hj; omega
    subst j
    simp [ScannerState.emit,ScannerState.mk'] at hk
  unfold scanSeed
  split
  · rw [consumeBOM_preserves_tokens]
    exact hs
  · exact hs

lemma value_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    ValueWitness s.tokens := by
  induction path with
  | seed => exact value_seed input
  | step prev h ih => exact value_step prev ih h


open L4YAML.Tests.Guards.TypedFlowClosure
lemma value_raw {input : String} {ts : Array PT} (h : scan input = .ok ts) :
    ValueWitness ts := by
  have hmatch := scan_FlowBracketsMatched input ts h
  have hb := top_raw h
  change scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok ts at h
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) h
  have hf := value_of_prefix path
  have hsz : s.tokens.size ≤ ts.size := by
    have hlen := congrArg List.length he
    simp at hlen
    omega
  have hpre : ∀ j (hj : j < s.tokens.size), (ts[j]'(by omega)).val = s.tokens[j].val := by
    intro j hj
    have e : ts.toList[j]'(by simpa using (show j < ts.size by omega)) = s.tokens.toList[j]'(by simpa using hj) := by
      grind only [List.getElem_append_left]
    exact congrArg Positioned.val e
  have hslots : SlotTransport s.tokens ts := ⟨hsz,fun j hj => .inl (hpre j hj)⟩
  have hdep : DepthKept s.tokens ts := ⟨hsz,fun j hj d => by rw [hpre j hj]⟩
  have hnew : ∀ j, s.tokens.size ≤ j → (hj : j < ts.size) → isBracket ts[j].val = false := by
    intro j hleft hj
    have hm : ts[j] ∈ E := by
      have hmem := List.getElem_mem (l := E) (n := j-s.tokens.size) (by
        have hlen := congrArg List.length he; simp at hlen; omega)
      have heq : ts[j] = E[j-s.tokens.size]'(by
        have hlen := congrArg List.length he; simp at hlen; omega) := by
        change ts.toList[j]'(by simpa using hj) = _
        have hleft' : s.tokens.toList.length ≤ j := by simpa using hleft
        have e : ts.toList[j]? = E[j-s.tokens.size]? := by
          rw [he,List.getElem?_append_right hleft']
          rfl
        have hj' : j < ts.toList.length := by simpa using hj
        have hr : j-s.tokens.size < E.length := by
          have hlen := congrArg List.length he; simp at hlen; omega
        rw [List.getElem?_eq_getElem hj',List.getElem?_eq_getElem hr] at e
        exact Option.some.inj e
      rwa [heq]
    rcases hE _ hm with hh | hh <;> rw [hh] <;> rfl
  have noFlow (j : Nat) (hlo : s.tokens.size ≤ j) : flowNesting ts j = flowNesting s.tokens s.tokens.size := by
    apply extend_depth hdep j hlo
    intro k hk1 _ hk3
    have hk := hnew k hk1 hk3
    cases heq : ts[k].val <;> simp_all [isBracket]
  have hz : flowNesting s.tokens s.tokens.size = 0 := by
    rw [←noFlow ts.size hsz]
    exact hmatch
  intro j hj hflow hv
  by_cases hold : j < s.tokens.size
  · exact value_witness_old hslots hdep hf hold hflow hv
  · have hzero := noFlow j (by omega)
    omega


lemma site_order_lt {raw : Array PT} {i j k l : Nat} (h1 : FilterSite raw i j)
    (h2 : FilterSite raw k l) (h : i < k) : j < l := by
  have hc1 := h1.2.2.2.1
  have hc2 := h2.2.2.2.1
  by_cases he : j < l
  · exact he
  · have hm := count_mono raw.toList keep (show l ≤ j by omega)
    omega

lemma site_order_le {raw : Array PT} {i j k l : Nat} (h1 : FilterSite raw i j)
    (h2 : FilterSite raw k l) (h : i ≤ k) : j ≤ l := by
  by_cases he : j ≤ l
  · exact he
  · have hl : l < raw.size := h2.1
    have hll : l < raw.toList.length := by simpa using hl
    have hp : keep raw.toList[l] = true := by
      have hp := h2.2.2.1
      rwa [getElem!_pos raw l hl] at hp
    have hs := count_succ_true raw.toList keep l hll hp
    have hm := count_mono raw.toList keep (show l+1 ≤ j by omega)
    have hc1 := h1.2.2.2.1
    have hc2 := h2.2.2.2.1
    omega

lemma real_site {raw : Array PT} {i : Nat} (hi : i < raw.size)
    (hkeep : keep raw[i]! = true) : ∃ u, FilterSite raw u i := by
  let u := countBefore raw.toList keep i
  have hil : i < raw.toList.length := by simpa using hi
  have hki : keep raw.toList[i] = true := by
    rwa [getElem!_pos raw i hi] at hkeep
  have hs := count_succ_true raw.toList keep i hil hki
  have hm := count_mono raw.toList keep (show i+1 ≤ raw.size by omega)
  have heq : countBefore raw.toList keep raw.size = (raw.filter keep).size := by
    unfold countBefore
    rw [List.take_of_length_le (by simp),←Array.toList_filter,Array.length_toList]
  have hul : u < (raw.filter keep).size := by
    dsimp [u] at *
    omega
  obtain ⟨j,hj⟩ := filter_site raw u hul
  have hcount := hj.2.2.2.1
  have he : i = j := by
    by_cases hlt : i < j
    · have hm := count_mono raw.toList keep (show i+1 ≤ j by omega)
      dsimp [u] at hcount; omega
    · by_cases hjlt : j < i
      · have hjl : j < raw.toList.length := by have := hj.1; simpa using this
        have hp := hj.2.2.1
        rw [getElem!_pos raw j hj.1] at hp
        have hstep := count_succ_true raw.toList keep j hjl hp
        have hm := count_mono raw.toList keep (show j+1 ≤ i by omega)
        dsimp [u] at hcount; omega
      · omega
  exact ⟨u,he.symm ▸ hj⟩

lemma filter_valueWitness {raw : Array PT} (h : ValueWitness raw) :
    ValueWitness (raw.filter keep) := by
  intro j hj hf hv
  obtain ⟨k,hk⟩ := filter_site raw j hj
  have hd := hk.2.2.2.2
  have hval : raw[k]!.val = .value := by rwa [hk.2.1] at hv
  obtain ⟨i,hik,hkey,hdepth,hfloor,hmark⟩ := h k hk.1 (by omega) hval
  have hki : keep raw[i]! = true := by simp [keep,hkey]
  have hil : i < raw.size := by have := hk.1; omega
  obtain ⟨u,hu⟩ := real_site hil hki
  have hu_lt : u < j := by
    by_cases he : u < j
    · exact he
    · have hki := site_order_le hk hu (by omega)
      omega
  refine ⟨u,hu_lt,?_,?_,?_,?_⟩
  · rwa [hu.2.1]
  · rw [hu.2.2.2.2,hd,hdepth]
  · intro m hm1 hm2
    have hml : m < (raw.filter keep).size := by omega
    obtain ⟨r,hr⟩ := filter_site raw m hml
    have h1 := site_order_le hu hr hm1
    have h2 := site_order_le hr hk hm2
    rw [hr.2.2.2.2,hd]
    exact hfloor r h1 h2
  · intro m hm1 hm2 he
    have hml : m < (raw.filter keep).size := by omega
    obtain ⟨r,hr⟩ := filter_site raw m hml
    have h1 := site_order_lt hu hr hm1
    have h2 := site_order_lt hr hk hm2
    rw [hr.2.1]
    exact hmark r h1 h2 (by rw [hr.2.2.2.2,hd] at he; exact he)

/-- The last scanner premise of the actual flow-closer parser theorem,
fully discharged on every successful filtered scan. -/
lemma value_witness {input : String} {ts : Array PT} (h : scanFiltered input = .ok ts) :
    ValueWitness ts := by
  unfold scanFiltered at h
  split at h
  · rename_i raw hr
    cases h
    exact filter_valueWitness (value_raw hr)
  · cases h

lemma universal_flow_closers {input : String} {ts : Array PT}
    (h : scanFiltered input = .ok ts) :
    L4YAML.Tests.Guards.FlowCloseReduction.FlowClosers ts :=
  closers_of_valueWitness h (value_witness h)

end L4YAML.Tests.Guards.FlowValueWitness
