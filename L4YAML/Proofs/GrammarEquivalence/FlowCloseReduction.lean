/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.InitialExpect
public import L4YAML.Proofs.GrammarEquivalence.NodeWalk
public import L4YAML.Proofs.Parser.StreamShapeFlow

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.NodeWalk
/-! Parser-side expectedToken reduction at a sufficient fuel budget; Section 7.7. -/

namespace L4YAML.Tests.Guards.FlowCloseReduction
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def rem (p : ParseState) : Nat := p.tokens.size - p.pos
def Bound (p : ParseState) (fuel credit : Nat) : Prop := 4 * rem p + credit ≤ fuel
def Safe {α : Type} (r : Except ScanError α) : Prop := ∀ e, r = .error e → e.ctorIdx ≠ 27

lemma safe_ok {α : Type} {v : α} : Safe (.ok v) := by intro e h; cases h
lemma safe_error {α : Type} {e : ScanError} (h : e.ctorIdx ≠ 27) : Safe (Except.error e : Except ScanError α) := by
  intro e' he; cases he; exact h
lemma safe_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Safe f) (hg : ∀ a, f = .ok a → Safe (g a)) : Safe (f >>= g) := by
  cases hf' : f with
  | error e => exact fun e' h => hf e' (by simpa [hf',bind,Except.bind] using h)
  | ok a => exact hg a hf'
lemma safe_pure {α : Type} {v : α} : Safe (pure v : Except ScanError α) := safe_ok
lemma safe_throw {α : Type} {e : ScanError} (h : e.ctorIdx ≠ 27) : Safe (throw e : Except ScanError α) := safe_error h
lemma safe_forIn {β : Type} {r : Std.Legacy.Range} {init : β} {f : Nat → β → Except ScanError (ForInStep β)}
    (hf : ∀ a b, Safe (f a b)) : Safe (forIn r init f) := by
  have h := NodeWalk.ok_forIn (k := 27) (r := r) (init := init) (fun a b => ⟨hf a b,fun _ _ => trivial⟩)
  exact h.err

lemma bound_mono {p q : ParseState} {fuel credit : Nat} (h : Bound p fuel credit)
    (ht : q.tokens = p.tokens) (hp : p.pos ≤ q.pos) : Bound q fuel credit := by
  unfold Bound rem at *
  rw [ht]
  omega

lemma bound_adv {p : ParseState} {fuel credit credit' : Nat} (h : Bound p fuel credit)
    (hlt : p.pos < p.tokens.size) (hcredit : credit' ≤ credit + 4) : Bound p.advance fuel credit' := by
  unfold Bound rem at *
  simp [ParseState.advance]
  omega

lemma tc_fields {p q : ParseState} {t : YamlToken} {b : Bool} (h : p.tryConsume t = (b,q)) :
    q.tokens = p.tokens ∧ p.pos ≤ q.pos ∧ (b = true → q.pos = p.pos + 1 ∧ p.pos < p.tokens.size) := by
  rcases tryConsume_eq p t b q h with ⟨rfl,rfl,_⟩ | ⟨rfl,hp,rfl⟩
  · exact ⟨rfl,Nat.le_refl _,fun h => by cases h⟩
  · exact ⟨rfl,by simp [ParseState.advance],fun _ => ⟨rfl,pos_lt_of_peek hp⟩⟩

abbrev Toks := Array (L4YAML.Positioned L4YAML.YamlToken)

-- The two scanner-output close sites, restricted to actual opener tokens and
-- sufficient loop fuel. All state changes preserve the exact token array.
def FlowClosers (ts : Toks) : Prop :=
  (∀ (p : ParseState) (k : Nat) (items : Array YamlValue) (q : ParseState), p.tokens = ts → p.peek? = some .flowSequenceStart → Bound p.advance k 6 →
    parseFlowSequenceLoop p.advance k #[] = .ok (items,q) → q.peek? = some .flowSequenceEnd) ∧
  (∀ (p : ParseState) (k : Nat) (items : Array (YamlValue × YamlValue)) (q : ParseState), p.tokens = ts → p.peek? = some .flowMappingStart → Bound p.advance k 6 →
    parseFlowMappingLoop p.advance k #[] = .ok (items,q) → q.peek? = some .flowMappingEnd)

macro "pin" : tactic => `(tactic| first
  | assumption
  | rfl
  | (simp only [ParseState.advance,tryConsume_tokens] at *; assumption)
  | (grind only [CF,ParseState.advance,tryConsume_tokens]))

variable {n : Nat} {ts : Toks}

def NodeSafe (ts : Toks) (n : Nat) : Prop :=
  ∀ p m, m ≤ n → Bound p m 4 → (_ht : p.tokens = ts := by pin) → Safe (parseNode p m)

lemma blockSeqLoop_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat)
    (h_fuel : fuel ≤ n+1) (items : Array YamlValue) (hf : Bound ps fuel 1) (ht : ps.tokens = ts := by pin) :
    Safe (parseBlockSequenceLoop ps fuel items) := by
  induction fuel generalizing ps items with
  | zero => unfold parseBlockSequenceLoop; exact safe_ok
  | succ k ih =>
    unfold parseBlockSequenceLoop
    split
    · rename_i hpk
      have hlt := pos_lt_of_peek hpk
      have hA : Bound ps.advance k 4 := by unfold Bound rem at *; simp [ParseState.advance]; omega
      have hL : Bound ps.advance k 1 := by unfold Bound at *; omega
      dsimp only []
      split
      · exact ih _ (by omega) _ hL (by pin)
      · exact ih _ (by omega) _ hL (by pin)
      · exact ih _ (by omega) _ hL (by pin)
      · refine safe_bind ?_ ?_
        · exact ihN _ k (by omega) (by exact hA)
        intro a ha
        rcases a with ⟨val,q⟩
        have cf := parseNode_cf _ _ _ _ ha
        have hq : Bound q k 1 := bound_mono hL cf.1 cf.2.1
        exact ih _ (by omega) _ (by exact hq) (by pin)
    · exact safe_ok

lemma implicitSeqLoop_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat)
    (h_fuel : fuel ≤ n+1) (items : Array YamlValue) (hf : Bound ps fuel 1) (ht : ps.tokens = ts := by pin) :
    Safe (parseImplicitBlockSequenceLoop ps fuel items) := by
  induction fuel generalizing ps items with
  | zero => unfold parseImplicitBlockSequenceLoop; exact safe_ok
  | succ k ih =>
    unfold parseImplicitBlockSequenceLoop
    split
    · rename_i hpk
      have hlt := pos_lt_of_peek hpk
      have hA : Bound ps.advance k 4 := by unfold Bound rem at *; simp [ParseState.advance]; omega
      have hL : Bound ps.advance k 1 := by unfold Bound at *; omega
      dsimp only []
      split
      · exact ih _ (by omega) _ hL (by pin)
      · exact ih _ (by omega) _ hL (by pin)
      · exact ih _ (by omega) _ hL (by pin)
      · exact ih _ (by omega) _ hL (by pin)
      · refine safe_bind ?_ ?_
        · exact ihN _ k (by omega) (by exact hA)
        intro a ha
        rcases a with ⟨val,q⟩
        have cf := parseNode_cf _ _ _ _ ha
        have hq : Bound q k 1 := bound_mono hL cf.1 cf.2.1
        exact ih _ (by omega) _ (by exact hq) (by pin)
    · exact safe_ok

lemma entryValue_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat) (hn : fuel ≤ n)
    (khc : Bool) (kl kc : Nat) (hf : Bound ps fuel 0) (ht : ps.tokens = ts := by pin) :
    Safe (parseBlockMappingEntryValue ps fuel khc kl kc) := by
  unfold parseBlockMappingEntryValue
  by_cases hv : ps.peek? = some .value
  · rw [tryConsume_of_peek ps _ hv]
    have hlt := pos_lt_of_peek hv
    have hA := bound_adv hf hlt (by decide : 4 ≤ 0+4)
    simp only [↓reduceIte]
    refine safe_bind (safe_forIn (by
      intro i b
      split
      all_goals repeat' first | exact safe_pure | (apply safe_error; exact Nat.ne_of_beq_eq_false rfl) | split)) ?_
    intro u hu
    try dsimp only []
    split
    · exact safe_ok
    · exact safe_ok
    · exact safe_ok
    · split
      · exact safe_throw (Nat.ne_of_beq_eq_false rfl)
      · exact ihN _ fuel hn hA
    · split
      · exact safe_throw (Nat.ne_of_beq_eq_false rfl)
      · exact ihN _ fuel hn hA
    · exact ihN _ fuel hn hA
  · have htc := tc_miss (ts := ps.tokens) (ps := ps) (t := .value) rfl (by rwa [← L4YAML.Proofs.StreamShape.peek_tok rfl])
    rw [htc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hk hv2
      have hv' : ps.advance.peek? = some .value := by
        rw [L4YAML.Proofs.StreamShape.peek_tok (ps := ps.advance) (ts := ps.tokens) rfl]; change Proofs.TokenGrammar.tok ps.tokens (ps.pos+1) = _; rw [← L4YAML.Proofs.StreamShape.peekNext_tok (ps := ps) (ts := ps.tokens) rfl]; exact hv2
      rw [tryConsume_of_peek ps _ hk, tryConsume_of_peek ps.advance _ hv']
      dsimp only []
      have hl := pos_lt_of_peek hk
      have hA : Bound ps.advance.advance fuel 4 := by
        have hAdv := bound_adv hf hl (by decide : 4 ≤ 0+4)
        exact bound_mono hAdv rfl (by simp [ParseState.advance])
      split
      · exact safe_ok
      · exact safe_ok
      · exact safe_ok
      · exact ihN _ fuel hn hA
    · exact safe_ok

lemma keyEntry_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat) (hn : fuel ≤ n)
    (idx : Nat) (hk : ps.peek? = some .key) (hf : Bound ps fuel 0) (ht : ps.tokens = ts := by pin) :
    Safe (handleBlockMappingKeyEntry ps fuel idx) := by
  unfold handleBlockMappingKeyEntry
  dsimp only []
  have hA := bound_adv hf (pos_lt_of_peek hk) (by decide : 4 ≤ 0+4)
  have hA0 : Bound ps.advance fuel 0 := by unfold Bound at *; omega
  split <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine safe_bind safe_ok ?_
    intro a ha
    cases ha
    dsimp only []
    refine safe_bind ?_ ?_
    · exact entryValue_safe (@ihN) _ fuel hn _ _ _ (by exact hA0)
    · intro a ha; exact safe_ok
  · refine safe_bind safe_ok ?_
    intro a ha
    cases ha
    dsimp only []
    refine safe_bind ?_ ?_
    · exact entryValue_safe (@ihN) _ fuel hn _ _ _ (by exact hA0)
    · intro a ha; exact safe_ok
  · refine safe_bind (ihN ps.advance fuel hn hA) ?_
    intro a ha
    rcases a with ⟨key,q⟩
    have cf := parseNode_cf _ _ _ _ ha
    have hq4 : Bound q fuel 4 := bound_mono hA cf.1 cf.2.1
    have hq : Bound q fuel 0 := by unfold Bound at *; omega
    dsimp only []
    refine safe_bind ?_ ?_
    · exact entryValue_safe (@ihN) _ fuel hn _ _ _ (by exact hq)
    · intro a ha; exact safe_ok

lemma valueEntry_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat) (hn : fuel ≤ n)
    (idx : Nat) (hk : ps.peek? = some .value) (hf : Bound ps fuel 0) (ht : ps.tokens = ts := by pin) :
    Safe (handleBlockMappingValueEntry ps fuel idx) := by
  unfold handleBlockMappingValueEntry
  dsimp only []
  have hA := bound_adv hf (pos_lt_of_peek hk) (by decide : 4 ≤ 0+4)
  split
  · simp only [bind,Except.bind]; exact safe_ok
  · simp only [bind,Except.bind]; exact safe_ok
  · simp only [bind,Except.bind]; exact safe_ok
  · refine safe_bind ?_ ?_
    · exact ihN _ fuel hn (by exact hA)
    · intro a ha; exact safe_ok

lemma keyEntry_progress (ps : ParseState) (fuel idx : Nat) (key val : YamlValue) (q : ParseState)
    (h : handleBlockMappingKeyEntry ps fuel idx = .ok (key,val,q)) : CF ps.advance q := by
  unfold handleBlockMappingKeyEntry at h
  simp only [bind, Except.bind] at h
  split at h
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, -, rfl⟩ := h)
  all_goals (first
    | exact CF.trans (CF.withField _ _)
        (CF.trans (parseBlockMappingEntryValue_cf (parseNode_cf_all fuel) _ fuel (Nat.le_refl _) _ _ _ _ _ ‹_›) (CF.withField _ _))
    | exact CF.trans (parseNode_cf_all fuel _ fuel _ _ (Nat.le_refl _) ‹_›) (CF.trans (CF.withField _ _)
        (CF.trans (parseBlockMappingEntryValue_cf (parseNode_cf_all fuel) _ fuel (Nat.le_refl _) _ _ _ _ _ ‹_›) (CF.withField _ _))))

lemma valueEntry_progress (ps : ParseState) (fuel idx : Nat) (val : YamlValue) (q : ParseState)
    (h : handleBlockMappingValueEntry ps fuel idx = .ok (val,q)) : CF ps.advance q := by
  unfold handleBlockMappingValueEntry at h
  simp only [bind, Except.bind] at h
  split at h
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h <;> first | contradiction | skip) | skip)
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h)
  all_goals (first
    | exact CF.trans (CF.withField _ _) (CF.withField _ _)
    | exact CF.trans (CF.withField _ _)
        (CF.trans (parseNode_cf_all fuel _ fuel _ _ (Nat.le_refl _) ‹_›) (CF.withField _ _)))

lemma blockMapLoop_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat)
    (h_fuel : fuel ≤ n+1) (items : Array (YamlValue × YamlValue)) (hf : Bound ps fuel 1) (ht : ps.tokens = ts := by pin) :
    Safe (parseBlockMappingLoop ps fuel items) := by
  induction fuel generalizing ps items with
  | zero => unfold parseBlockMappingLoop; exact safe_ok
  | succ k ih =>
    unfold parseBlockMappingLoop
    have h0 : Bound ps k 0 := by unfold Bound at *; omega
    split
    · rename_i hp
      refine safe_bind (keyEntry_safe (@ihN) _ k (by omega) _ hp h0) ?_
      intro a ha
      rcases a with ⟨key,val,q⟩
      have hq := keyEntry_progress _ _ _ _ _ _ ha
      have hA : Bound ps.advance k 1 := bound_adv h0 (pos_lt_of_peek hp) (by decide)
      exact ih _ (by omega) _ (bound_mono hA hq.1 hq.2.1) (hq.1.trans ht)
    · rename_i hp
      refine safe_bind (valueEntry_safe (@ihN) _ k (by omega) _ hp h0) ?_
      intro a ha
      rcases a with ⟨val,q⟩
      have hq := valueEntry_progress _ _ _ _ _ ha
      have hA : Bound ps.advance k 1 := bound_adv h0 (pos_lt_of_peek hp) (by decide)
      exact ih _ (by omega) _ (bound_mono hA hq.1 hq.2.1) (hq.1.trans ht)
    · exact safe_ok

lemma flowValue_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat) (hn : fuel ≤ n)
    (path : YamlPath) (key : String) (hf : Bound ps fuel 0) (ht : ps.tokens = ts := by pin) :
    Safe (parseFlowMappingValue ps fuel path key) := by
  unfold parseFlowMappingValue
  dsimp only []
  generalize h1 : ({ ps with currentPath := path.push (.key key) } : ParseState).tryConsume .key = a
  rcases a with ⟨b,p⟩
  have h1f := tc_fields h1
  have hp : Bound p fuel 0 := bound_mono hf h1f.1 h1f.2.1
  generalize h2 : p.tryConsume .value = a
  rcases a with ⟨b2,q⟩
  have h2f := tc_fields h2
  dsimp only []
  split
  · rename_i hb
    have hq : Bound q fuel 4 := by
      obtain ⟨heq,hlt⟩ := h2f.2.2 hb
      unfold Bound rem at *
      rw [h2f.1,heq]
      omega
    split
    · exact safe_bind safe_ok (fun _ _ => safe_ok)
    · exact safe_bind safe_ok (fun _ _ => safe_ok)
    · exact safe_bind safe_ok (fun _ _ => safe_ok)
    · exact safe_bind (ihN _ fuel hn hq) (fun _ _ => safe_ok)
  · exact safe_bind safe_ok (fun _ _ => safe_ok)

lemma singlePair_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat) (hn : fuel ≤ n+1)
    (hk : ps.peek? = some .key) (hf : Bound ps fuel 1) (ht : ps.tokens = ts := by pin) :
    Safe (parseSinglePairMapping ps fuel) := by
  cases fuel with
  | zero => unfold Bound at hf; omega
  | succ k =>
    unfold parseSinglePairMapping
    have hA : Bound ps.advance k 4 := by
      have b : Bound ps k 0 := by unfold Bound at *; omega
      exact bound_adv b (pos_lt_of_peek hk) (by decide)
    have step (key : YamlValue) (q : ParseState) (hq : Bound q k 4) (hqt : q.tokens = ts := by pin) :
        Safe (do
          let keyContent := keyPathSegment key
          let savedPath := q.currentPath
          let q := { q with currentPath := savedPath.push (.key keyContent) }
          let (consumed, q) := q.tryConsume .value
          let (val,q) ← if consumed then
            match q.peek? with
            | some .flowEntry | some .flowSequenceEnd | none => .ok (emptyNode,q)
            | _ => parseNode q k
          else .ok (emptyNode,q)
          .ok (YamlValue.mapping .flow #[(key,val)], {q with currentPath := savedPath})) := by
      dsimp only []
      generalize htc : ({ q with currentPath := q.currentPath.push (.key (keyPathSegment key)) } : ParseState).tryConsume .value = a
      rcases a with ⟨b,r⟩
      have htf := tc_fields htc
      have hr : Bound r k 4 := bound_mono hq htf.1 htf.2.1
      dsimp only []
      split
      · split
        · exact safe_bind safe_ok (fun _ _ => safe_ok)
        · exact safe_bind safe_ok (fun _ _ => safe_ok)
        · exact safe_bind safe_ok (fun _ _ => safe_ok)
        · exact safe_bind (ihN _ k (by omega) hr (htf.1.trans hqt)) (fun _ _ => safe_ok)
      · exact safe_bind safe_ok (fun _ _ => safe_ok)
    dsimp only []
    split
    · exact step _ _ hA
    · exact step _ _ hA
    · exact step _ _ hA
    · refine safe_bind (ihN _ k (by omega) hA) ?_
      intro a ha
      rcases a with ⟨key,q⟩
      have cf := parseNode_cf _ _ _ _ ha
      exact step _ _ (bound_mono hA cf.1 cf.2.1)

def loopCredit (size : Nat) := if size = 0 then 6 else 5

lemma flowSeqLoop_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat)
    (h_fuel : fuel ≤ n+1) (items : Array YamlValue) (hf : Bound ps fuel (loopCredit items.size)) (ht : ps.tokens = ts := by pin) :
    Safe (parseFlowSequenceLoop ps fuel items) := by
  induction fuel generalizing ps items with
  | zero => unfold parseFlowSequenceLoop; exact safe_ok
  | succ k ih =>
    unfold parseFlowSequenceLoop
    split
    · exact safe_ok
    · have step (q : ParseState) (hq : Bound q k 5) (hqt : q.tokens = ts := by pin) :
        Safe (match q.peek? with
        | some .key => do
          let savedPath := q.currentPath
          let q := { q with currentPath := savedPath.push (.index items.size) }
          let (v,q) ← parseSinglePairMapping q k
          let q := { q with currentPath := savedPath }
          parseFlowSequenceLoop q k (items.push v)
        | some .flowSequenceEnd => .ok (items,q)
        | _ => do
          let savedPath := q.currentPath
          let q := { q with currentPath := savedPath.push (.index items.size) }
          let (v,q) ← parseNode q k
          let q := { q with currentPath := savedPath }
          parseFlowSequenceLoop q k (items.push v)) := by
          split
          · rename_i hk
            have h1 : Bound q k 1 := by unfold Bound at *; omega
            refine safe_bind (singlePair_safe (@ihN) _ k (by omega) hk h1) ?_
            intro a ha
            rcases a with ⟨v,r⟩
            have cf := parseSinglePairMapping_cf (parseNode_cf_all k) _ k (by omega) (by exact hk) _ _ ha
            have hr := bound_mono hq cf.1 cf.2.1
            refine ih _ (by omega) _ ?_ (cf.1.trans hqt)
            simp [loopCredit]
            exact hr
          · exact safe_ok
          · have h4 : Bound q k 4 := by unfold Bound at *; omega
            refine safe_bind (ihN _ k (by omega) h4) ?_
            intro a ha
            rcases a with ⟨v,r⟩
            have cf := parseNode_cf _ _ _ _ ha
            have hr := bound_mono hq cf.1 cf.2.1
            refine ih _ (by omega) _ ?_ (cf.1.trans hqt)
            simp [loopCredit]
            exact hr
      split
      · rename_i hs
        split
        · rename_i hc
          have hb : Bound ps k 4 := by unfold Bound loopCredit at *; split at hf <;> omega
          have hq : Bound ps.advance k 5 := bound_adv hb (pos_lt_of_peek hc) (by decide)
          exact step _ hq
        · exact safe_ok
      · rename_i hs
        have hq : Bound ps k 5 := by
          have hzero : items.size = 0 := by omega
          simpa [loopCredit,hzero,Bound] using (show 4 * rem ps + 5 ≤ k by simp [loopCredit,hzero,Bound] at hf; omega)
        exact step _ hq

lemma flowMapLoop_safe (ihN : NodeSafe ts n) (ps : ParseState) (fuel : Nat)
    (h_fuel : fuel ≤ n+1) (items : Array (YamlValue × YamlValue)) (hf : Bound ps fuel (loopCredit items.size)) (ht : ps.tokens = ts := by pin) :
    Safe (parseFlowMappingLoop ps fuel items) := by
  induction fuel generalizing ps items with
  | zero => unfold parseFlowMappingLoop; exact safe_ok
  | succ k ih =>
    unfold parseFlowMappingLoop
    split
    · exact safe_ok
    · have finish (key : YamlValue) (q : ParseState) (hq : Bound q k 5) (hqt : q.tokens = ts := by pin) :
          Safe (do
            let kc := match key with | .scalar s => s.content | _ => s!"{items.size}"
            let (v,q) ← parseFlowMappingValue q k q.currentPath kc
            parseFlowMappingLoop q k (items.push (key,v))) := by
          have h0 : Bound q k 0 := by unfold Bound at *; omega
          refine safe_bind (flowValue_safe (@ihN) _ k (by omega) _ _ h0) ?_
          intro a ha
          rcases a with ⟨v,r⟩
          have cf := parseFlowMappingValue_cf (parseNode_cf_all k) _ k (Nat.le_refl _) _ _ _ _ ha
          have hr := bound_mono hq cf.1 cf.2.1
          refine ih _ (by omega) _ ?_ (cf.1.trans hqt)
          simp [loopCredit]
          exact hr
      have step (q : ParseState) (hq : Bound q k 5) (hqt : q.tokens = ts := by pin) :
          Safe (match q.peek? with
          | some .flowMappingEnd => .ok (items,q)
          | some .key => do
            let q := q.advance
            let (key,q) ← parseExplicitKey q k
            let kc := match key with | .scalar s => s.content | _ => s!"{items.size}"
            let (v,q) ← parseFlowMappingValue q k q.currentPath kc
            parseFlowMappingLoop q k (items.push (key,v))
          | _ => do
            let (key,q) ← parseNode q k
            let kc := match key with | .scalar s => s.content | _ => s!"{items.size}"
            let (v,q) ← parseFlowMappingValue q k q.currentPath kc
            parseFlowMappingLoop q k (items.push (key,v))) := by
          split
          · exact safe_ok
          · rename_i hk
            have hA : Bound q.advance k 5 := bound_adv hq (pos_lt_of_peek hk) (by decide)
            have h4 : Bound q.advance k 4 := by unfold Bound at *; omega
            refine safe_bind ?_ ?_
            · unfold parseExplicitKey
              split
              · exact safe_ok
              · exact safe_ok
              · exact safe_ok
              · exact ihN _ k (by omega) h4
            · intro a ha
              rcases a with ⟨key,r⟩
              have cf := parseExplicitKey_cf (parseNode_cf_all k) _ k (Nat.le_refl _) _ _ ha
              exact finish _ _ (bound_mono hA cf.1 cf.2.1) (cf.1.trans hqt)
          · have h4 : Bound q k 4 := by unfold Bound at *; omega
            refine safe_bind (ihN _ k (by omega) h4) ?_
            intro a ha
            rcases a with ⟨key,r⟩
            have cf := parseNode_cf _ _ _ _ ha
            exact finish _ _ (bound_mono hq cf.1 cf.2.1) (cf.1.trans hqt)
      split
      · rename_i hs
        split
        · rename_i hc
          have hb : Bound ps k 4 := by unfold Bound loopCredit at *; split at hf <;> omega
          have hq : Bound ps.advance k 5 := bound_adv hb (pos_lt_of_peek hc) (by decide)
          exact step _ hq
        · exact safe_ok
      · rename_i hs
        have hzero : items.size = 0 := by omega
        have hq : Bound ps k 5 := by simp [loopCredit,hzero,Bound] at hf; unfold Bound; omega
        exact step _ hq

lemma content_safe (ihN : NodeSafe ts n) (closers : FlowClosers ts) (ps : ParseState) (fuel : Nat) (hn : fuel ≤ n+2)
    (props : NodeProperties) (seqEntry : Bool) (hf : Bound ps fuel 3) (ht : ps.tokens = ts := by pin) :
    Safe (parseNodeContent ps fuel props seqEntry) := by
  unfold parseNodeContent
  split
  · exact safe_ok
  · rename_i hp
    cases fuel with
    | zero => unfold Bound at hf; omega
    | succ k =>
      unfold parseBlockSequence
      have hb : Bound ps k 2 := by unfold Bound at *; omega
      have hA : Bound ps.advance k 1 := bound_adv hb (pos_lt_of_peek hp) (by decide)
      refine safe_bind (blockSeqLoop_safe (@ihN) _ k (by omega) _ hA) (fun _ _ => safe_ok)
  · rename_i hp
    cases fuel with
    | zero => unfold Bound at hf; omega
    | succ k =>
      unfold parseBlockMapping
      have hb : Bound ps k 2 := by unfold Bound at *; omega
      have hA : Bound ps.advance k 1 := bound_adv hb (pos_lt_of_peek hp) (by decide)
      refine safe_bind (blockMapLoop_safe (@ihN) _ k (by omega) _ hA) (fun _ _ => safe_ok)
  · split
    · exact safe_ok
    · cases fuel with
      | zero => unfold Bound at hf; omega
      | succ k =>
        unfold parseImplicitBlockSequence
        have hb : Bound ps k 1 := by unfold Bound at *; omega
        refine safe_bind (implicitSeqLoop_safe (@ihN) _ k (by omega) _ hb) (fun _ _ => safe_ok)
  · rename_i hp
    cases fuel with
    | zero => unfold Bound at hf; omega
    | succ k =>
      unfold parseFlowSequence
      have hb : Bound ps k 2 := by unfold Bound at *; omega
      have hA : Bound ps.advance k 6 := bound_adv hb (pos_lt_of_peek hp) (by decide)
      refine safe_bind (flowSeqLoop_safe (@ihN) _ k (by omega) _ (by exact hA)) ?_
      intro a ha
      rcases a with ⟨items,q⟩
      dsimp only []
      split
      · exact safe_ok
      · rename_i hnot
        exact (hnot (closers.1 ps k items q ht hp hA ha)).elim
  · rename_i hp
    cases fuel with
    | zero => unfold Bound at hf; omega
    | succ k =>
      unfold parseFlowMapping
      have hb : Bound ps k 2 := by unfold Bound at *; omega
      have hA : Bound ps.advance k 6 := bound_adv hb (pos_lt_of_peek hp) (by decide)
      refine safe_bind (flowMapLoop_safe (@ihN) _ k (by omega) _ (by exact hA)) ?_
      intro a ha
      rcases a with ⟨items,q⟩
      dsimp only []
      split
      · exact safe_ok
      · rename_i hnot
        exact (hnot (closers.2 ps k items q ht hp hA ha)).elim
  · exact safe_ok

lemma props_safe (ps : ParseState) : Safe (parseNodeProperties ps) := by
  have h : Ok 27 (fun _ => True) (parseNodeProperties ps) := by
    generalize ht : ps.tokens = ts
    unfold parseNodeProperties
    dokw0 ts
    all_goals dsimp only []
    all_goals dokw0 ts
  exact h.err

lemma validate_safe (ps : ParseState) (pre : Nat) (props : NodeProperties) :
    Safe (validateNodeProps ps pre props) := by
  have h : Ok 27 (fun _ => True) (validateNodeProps ps pre props) := by
    generalize ht : ps.tokens = ts
    unfold validateNodeProps
    dokw0 ts
    all_goals dsimp only []
    all_goals dokw0 ts
  exact h.err

lemma node_safe_all (n : Nat) (closers : FlowClosers ts) : NodeSafe ts n := by
  induction n with
  | zero =>
    intro p m hm hf ht
    unfold Bound at hf
    omega
  | succ n ih =>
    intro p m hm hf ht
    cases m with
    | zero => unfold Bound at hf; omega
    | succ k =>
      unfold parseNode
      have hb : Bound p k 3 := by unfold Bound at *; omega
      dsimp only []
      split
      · split
        · exact safe_error (Nat.ne_of_beq_eq_false rfl)
        · exact safe_ok
      · refine safe_bind (props_safe p) ?_
        intro a ha
        rcases a with ⟨props,q⟩
        have cf := parseNodeProperties_cf p props q ha
        have hq := bound_mono hb cf.1 cf.2.1
        dsimp only []
        refine safe_bind (validate_safe _ _ _) ?_
        intro _ _
        refine safe_bind (content_safe (@ih) closers _ k (by omega) _ _ hq) ?_
        intro _ _
        exact safe_ok

lemma prepare_safe (p : ParseState) : Safe (prepareDocumentState p) := by
  unfold prepareDocumentState
  dsimp only []
  repeat' first | exact safe_ok | (apply safe_error; exact Nat.ne_of_beq_eq_false rfl) | split

lemma document_safe (p : ParseState) (closers : FlowClosers ts) (ht : p.tokens = ts := by pin) : Safe (parseDocument p) := by
  unfold parseDocument
  refine safe_bind (prepare_safe p) ?_
  intro a ha
  rcases a with ⟨dirs,q⟩
  dsimp only []
  have hb : Bound q (4*q.tokens.size+4) 4 := by unfold Bound rem; omega
  split
  · exact safe_bind safe_ok (fun _ _ => safe_ok)
  · exact safe_bind safe_ok (fun _ _ => safe_ok)
  · exact safe_bind safe_ok (fun _ _ => safe_ok)
  · exact safe_bind (node_safe_all _ closers _ _ (Nat.le_refl _) hb ((prepareDocumentState_tokens_preserved p dirs q ha).trans ht)) (fun _ _ => safe_ok)

lemma doc_tokens {p q : ParseState} {d : YamlDocument} (h : parseDocument p = .ok (d,q)) :
    q.tokens = p.tokens := by
  unfold parseDocument at h
  simp only [bind,Except.bind] at h
  split at h
  · cases h
  · rename_i a ha
    rcases a with ⟨dirs,r⟩
    dsimp only [] at h
    have ht := prepareDocumentState_tokens_preserved p dirs r ha
    split at h
    · cases h; exact ht
    · cases h; exact ht
    · cases h; exact ht
    · split at h
      · cases h
      · rename_i res he
        rcases res with ⟨v,t⟩
        dsimp only [] at h
        cases h
        exact (parseNode_cf _ _ _ _ he).1.trans ht

lemma streamLoop_safe (p : ParseState) (docs : Array YamlDocument) (st : StreamState) (fuel : Nat) (closers : FlowClosers ts) (ht : p.tokens = ts) :
    Safe (parseStreamLoop p docs st fuel) := by
  induction fuel generalizing p docs st with
  | zero => unfold parseStreamLoop; exact safe_ok
  | succ n ih =>
    unfold parseStreamLoop
    split
    · exact safe_ok
    · exact safe_ok
    · exact ih _ _ _ (by pin)
    · split
      · exact safe_error (Nat.ne_of_beq_eq_false rfl)
      · split
        · exact safe_error (document_safe p closers ht _ (by assumption))
        · rename_i d q hdoc
          have hqt := (doc_tokens hdoc).trans ht
          dsimp only []
          split
          · exact safe_error (Nat.ne_of_beq_eq_false rfl)
          · exact ih _ _ _ (by simpa only [tryConsume_tokens] using hqt)

lemma expectedToken_unraised {input : String} {ts : Toks} (hs : L4YAML.Scanner.scanFiltered input = .ok ts)
    (closers : FlowClosers ts) (track : Bool) : Safe (parseStream ts track) := by
  unfold parseStream
  dsimp only []
  rw [L4YAML.Tests.Guards.InitialExpect.expect_streamStart hs track]
  simp only [bind,Except.bind]
  exact streamLoop_safe _ _ _ _ closers rfl

end L4YAML.Tests.Guards.FlowCloseReduction
