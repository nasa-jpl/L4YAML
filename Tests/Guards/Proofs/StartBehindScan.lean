/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.StartBehindNode
public import L4YAML.Proofs.Scanner.FlowAdjacency

/-!
# `StartBehindNode a`, the scanner's refusals (item 1042)

Two of the five statements item 1040 split `StartRestSplit.StartBehindNode a` into are facts of the scanner alone,
true off the language as well.  **`StartBehindNode a` is not proved and no leaf is paid.**

* `content_path`: a step of a content arm fell through the flow and the block dispatchers, passed
  `scanNextToken_checkAdjacentValue`, and had no directive pending.  The other dispatchers end on no property and
  no node's body (`other_last`), and a content arm does (`content_last`).
* `no_content_in_flow` (S2): inside flow no content arm steps from behind a finished node, a closed collection
  included; `scanNextToken_checkFlowAdjacency` refuses it.
* `front_finished` (S0): a content step whose front is no property, no indicator and not the stream's start alone
  stands behind a finished node.  No invariant along the scan is needed: every step leaves pending directives, an
  indicator, a property or a finished node last (`lastKind_step`).

`last_real_flow` reads the last real token through preprocessing inside flow only: outside flow preprocessing may
push block ends, which `lastRealTokenVal?` does not skip.
-/

public section
namespace L4YAML.Tests.Guards.StartBehindScan
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.OwedAliasRest (lastIs)
open L4YAML.Tests.Guards.StartRestSplit L4YAML.Tests.Guards.StartBehindNode
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs.DirectiveRuns (vals toks)

/-- Every content arm is a step of the content dispatcher. -/
lemma content_ok {a : Arm} (hm : a ∈ OwedStart.content) {p s' : ScannerState} {c : Char} (ha : a.At p c s') :
    scanNextToken_dispatchContent (adOf p) c = .ok s' := by
  cases a <;> first | exact ha.2 | exact ha.2.2 | exact absurd hm (by decide)

/-- The token a content arm pushes is the last one, a property or a node's body. -/
lemma content_last {p s' : ScannerState} {c : Char} (hc : scanNextToken_dispatchContent (adOf p) c = .ok s') :
    ∃ t, vals s' = vals p ++ [t] ∧ (t.isNodeBody = true ∨ t.isNodeProperty = true) := by
  obtain ⟨t, ht, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hc
  have had : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  exact ⟨t, by simp [vals, toks, hpush, had], ht⟩

/-- No other arm ends on such a token. -/
lemma other_last {p s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some s') ∨
      scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some s') ∨
      scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some s')) :
    vals s' = vals p ∨ ∃ l t, vals s' = l ++ [t] ∧ t.isNodeBody = false ∧ t.isNodeProperty = false := by
  have key : ∀ {a : Arm} {v : YamlToken}, a.At p c s' → a.last = some v → v.isNodeBody = false →
      v.isNodeProperty = false → ∃ l t, vals s' = l ++ [t] ∧ t.isNodeBody = false ∧ t.isNodeProperty = false :=
    fun ha hv h1 h2 => let ⟨l, hl⟩ := arm_last ha hv; ⟨l, _, hl, h1, h2⟩
  rcases h with hs | hf | hb
  · rcases L4YAML.Tests.Guards.PositionalStepProofs.structural_elim hs with h1 | h1 | h1
    · exact .inr (key (a := .docStart) h1 rfl rfl rfl)
    · exact .inr (key (a := .docEnd) h1 rfl rfl rfl)
    · rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' h1).1 with h2 | ⟨d, h2, hd⟩
      · exact .inl h2
      · have h3 : d.isNodeBody = false ∧ d.isNodeProperty = false := by
          cases d <;> first | exact ⟨rfl, rfl⟩ | cases hd
        exact .inr ⟨_, d, h2, h3⟩
  · have had : vals (adOf p) = vals p := by unfold adOf; split <;> rfl
    rcases flow_elim hf with h1 | h1 | h1 | h1 | h1
    · exact .inr (key (a := .seqStart) h1 rfl rfl rfl)
    · exact .inr ⟨_, _, h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _, rfl, rfl⟩
    · exact .inr (key (a := .mapStart) h1 rfl rfl rfl)
    · exact .inr ⟨_, _, h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _, rfl, rfl⟩
    · exact .inr (key (a := .flowEntry) h1 rfl rfl rfl)
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
    · exact .inr (key (a := .blockEntry) h1 rfl rfl rfl)
    · exact .inr (key (a := .key) h1 rfl rfl rfl)
    · exact .inr (key (a := .value) h1 rfl rfl rfl)

/-- **A content step went through every dispatcher in front of the content one, and the two adjacency checks.** -/
lemma content_path {a : Arm} (hm : a ∈ OwedStart.content) {s p s' : ScannerState} {c : Char}
    (hstep : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : a.At p c s') :
    scanNextToken_dispatchFlowIndicators (adOf p) c = .ok none ∧
      scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none ∧
      scanNextToken_checkAdjacentValue (adOf p) c = .ok () ∧ p.directivesPresent = false := by
  obtain ⟨t, ht, hT⟩ := content_last (content_ok hm ha)
  have no : ¬ (scanNextToken_dispatchStructural p c = .ok (some s') ∨
      scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some s') ∨
      scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some s')) := fun h => by
    rcases other_last h with h1 | ⟨l, u, h1, h2, h3⟩
    · rw [ht] at h1; simpa using congrArg List.length h1
    · rw [ht] at h1
      obtain ⟨-, h4⟩ := List.append_inj' h1 rfl
      obtain rfl : t = u := by simpa using h4
      rcases hT with h | h <;> simp_all
  unfold scanNextToken at hstep
  simp only [bind, Except.bind, pure, Except.pure, hpre] at hstep
  split at hstep
  · cases hstep
  split at hstep
  · cases hstep
  split at hstep
  · cases hstep
  rename_i r hs
  cases r with
  | some r => simp only [Except.ok.injEq, Option.some.injEq] at hstep; subst hstep; exact (no (.inl hs)).elim
  | none =>
    simp only at hstep
    split at hstep
    · cases hstep
    rename_i u₀ hdir
    split at hstep
    · cases hstep
    split at hstep
    · cases hstep
    rename_i r hf
    cases r with
    | some r => simp only [Except.ok.injEq, Option.some.injEq] at hstep; subst hstep; exact (no (.inr (.inl hf))).elim
    | none =>
      simp only at hstep
      split at hstep
      · cases hstep
      rename_i r hb
      cases r with
      | some r => simp only [Except.ok.injEq, Option.some.injEq] at hstep; subst hstep; exact (no (.inr (.inr hb))).elim
      | none =>
        simp only at hstep
        split at hstep
        · cases hstep
        rename_i u hadj
        exact ⟨hf, hb, by cases u; exact hadj, L4YAML.Proofs.DirectiveRuns.checkNoPendingDirectives_ok _ _ hdir⟩

/-- The flow dispatcher falls through at no `,`, `]` or `}`, and only behind the adjacency check. -/
lemma flow_none {q : ScannerState} {c : Char} (h : scanNextToken_dispatchFlowIndicators q c = .ok none) :
    scanNextToken_checkFlowAdjacency q c = .ok () ∧ c ≠ ',' ∧ c ≠ ']' ∧ c ≠ '}' := by
  have hadj : scanNextToken_checkFlowAdjacency q c = .ok () := by
    unfold scanNextToken_dispatchFlowIndicators at h
    cases hc : scanNextToken_checkFlowAdjacency q c with
    | ok u => rfl
    | error e => rw [hc] at h; simp [bind, Except.bind] at h
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  refine ⟨hadj, ?_, ?_, ?_⟩ <;> rintro rfl <;> (repeat' split at h) <;> simp_all

/-- The block dispatcher falls through at a `:` that is no value's. -/
lemma block_none {q : ScannerState} (h : scanNextToken_dispatchBlockIndicators q ':' = .ok none) :
    isValueCandidate q = false := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  cases hv : isValueCandidate q with
  | false => rfl
  | true =>
    simp only [hv, show (':' == '-') = false from rfl, show (':' == '?') = false from rfl, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self] at h
    split at h <;> cases h

/-- In flow, preprocessing adds two placeholders or nothing, so the last real token is read through them. -/
lemma last_real_flow {s p : ScannerState} {c : Char} (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hf : s.flowLevel ≠ 0) {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v])
    (hv : finished v.val = true) : lastRealTokenVal? (adOf p).tokens = some v.val := by
  obtain ⟨k, hk, rfl⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim (Nat.pos_of_ne_zero hf) hpre
  have ht := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s k hk
  have had : (adOf (saveSimpleKey k)).tokens = (saveSimpleKey k).tokens := by unfold adOf; split <;> rfl
  have hs : s.tokens = (L₀ ++ [v]).toArray := by rw [← hl]
  have hph : (v.val == YamlToken.placeholder) = false := by cases h : v.val <;> simp [h, finished] at hv ⊢
  rw [had]
  rcases L4YAML.Proofs.StreamAccum.saveSimpleKey_cases k with ⟨e, -⟩ | ⟨e, -⟩
  · rw [e, ht, hs]; simp [lastRealTokenVal?, hph]
  · rw [e, ht, hs]; simp [lastRealTokenVal?]

/-- **S2**: inside flow no content arm steps from behind a finished node, a closed collection included. -/
lemma no_content_in_flow {a : Arm} (hm : a ∈ OwedStart.content) {s p s' : ScannerState} {c : Char}
    (hstep : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : a.At p c s') {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v]) (hv : finished v.val = true)
    (hf : s.flowLevel ≠ 0) : False := by
  obtain ⟨hfl, hb, -, -⟩ := content_path hm hstep hpre ha
  obtain ⟨hadj, hc⟩ := flow_none hfl
  have hin : (adOf p).inFlow = true := by
    have h1 := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre
    have h2 : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
    simp only [ScannerState.inFlow, h2, h1, gt_iff_lt, decide_eq_true_eq]; omega
  have := L4YAML.Proofs.FlowAdjacency.notCompletes_of_checkFlowAdjacency_ok_nodeStart hadj hin hc
    (fun h => block_none (h ▸ hb)) _ (last_real_flow hpre hf hl hv)
  cases h : v.val <;> simp [h, finished, YamlToken.completesFlowValue] at hv this

/-- What a step leaves last: pending directives, or an indicator, a property or a finished node. -/
def LastKind (s : ScannerState) : Prop :=
  s.directivesPresent = true ∨ ∃ l t, vals s = l ++ [t] ∧
    (OwedStart.indicator t ≠ none ∨ t.isNodeProperty = true ∨ finished t = true)

lemma lastKind_step {s s' : ScannerState} (h : scanNextToken s = .ok (some s')) : LastKind s' := by
  obtain ⟨p, c, a, -, ha⟩ := step_arm h
  have key : ∀ {v : YamlToken}, a.last = some v → OwedStart.indicator v ≠ none → LastKind s' :=
    fun hv h1 => let ⟨l, hl⟩ := arm_last ha hv; .inr ⟨l, _, hl, .inl h1⟩
  have body : scanNextToken_dispatchContent (adOf p) c = .ok s' → LastKind s' := fun hc => by
    obtain ⟨t, ht, hT⟩ := content_last hc
    refine .inr ⟨_, t, ht, ?_⟩
    rcases hT with h | h
    · exact .inr (.inr (by cases t <;> simp [YamlToken.isNodeBody] at h <;> rfl))
    · exact .inr (.inl h)
  cases a
  case directive => exact .inl (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' ha).2.1
  case seqEnd => exact .inr ⟨_, _, ha ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _, .inr (.inr rfl)⟩
  case mapEnd => exact .inr ⟨_, _, ha ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _, .inr (.inr rfl)⟩
  case plain => exact body ha.2.2
  all_goals first | exact key rfl (by decide) | exact body ha.2

/-- **S0**: a content step whose front is no property, no indicator and not the stream's start alone stands
behind a finished node. -/
lemma front_finished {a : Arm} (hm : a ∈ OwedStart.content) {i : String} {s p s' : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hstep : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s')
    (hl : lastIs s (·.isNodeProperty) = false)
    (hi : ∀ L₀ v, s.tokens.toList = L₀ ++ [v] → OwedStart.indicator v.val = none ∧ (v.val = .streamStart → L₀ ≠ [])) :
    ∃ L₀ v, s.tokens.toList = L₀ ++ [v] ∧ finished v.val = true := by
  have hd : s.directivesPresent = false :=
    (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hpre).symm.trans
      (content_path hm hstep hpre ha).2.2.2
  cases path with
  | seed =>
    have h1 : (scanSeed i).tokens.toList = [] ++ [⟨(ScannerState.mk' i).currentPos, .streamStart, (ScannerState.mk' i).currentPos⟩] := by
      unfold scanSeed; split
      · rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]; rfl
      · rfl
    exact absurd rfl ((hi _ _ h1).2 rfl)
  | step _ h0 =>
    rcases lastKind_step h0 with h | ⟨l, t, ht, hk⟩
    · rw [hd] at h; cases h
    · obtain ⟨L₀, v, hL, rfl⟩ : ∃ L₀ v, s.tokens.toList = L₀ ++ [v] ∧ v.val = t := by
        have h2 : s.tokens.toList.map (·.val) = l ++ [t] := ht
        rcases List.eq_nil_or_concat s.tokens.toList with h3 | ⟨L₀, v, h3⟩
        · rw [h3] at h2; simp at h2
        · rw [h3] at h2 ⊢
          simp only [List.concat_eq_append, List.map_append, List.map_cons, List.map_nil] at h2
          exact ⟨L₀, v, by simp, by simpa using (List.append_inj' h2 rfl).2⟩
      refine ⟨L₀, v, hL, ?_⟩
      rcases hk with h | h | h
      · exact absurd (hi _ _ hL).1 h
      · have hr : isReal v = true := by cases hv : v.val <;> simp [hv, YamlToken.isNodeProperty] at h <;> simp [isReal, hv]
        simp [lastIs, realToks, hL, hr, h] at hl
      · exact h

/-- info: 'L4YAML.Tests.Guards.StartBehindScan.content_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms content_path

/-- info: 'L4YAML.Tests.Guards.StartBehindScan.no_content_in_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms no_content_in_flow

/-- info: 'L4YAML.Tests.Guards.StartBehindScan.front_finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms front_finished

end L4YAML.Tests.Guards.StartBehindScan
