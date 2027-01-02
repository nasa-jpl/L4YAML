/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.OwedStepSplit
public import Tests.Guards.Proofs.CursorReplayAgreement
public import Tests.Guards.Proofs.OwedFlowOpen

/-!
# The `start` field behind a content arm, by what the step stands behind (item 900)

A content arm (`&`, `*`, `!`, a block scalar, a quoted or a plain scalar) pushes one token and leaves a node
pending.  Where `rewind` puts that node's start depends on the last real token in front of the step:

* a property: the start the state in front already owed (`start_behind_property`);
* an indicator, a marker or an open bracket: the state in front itself (`start_behind_indicator`), given
  that its cursor is the token's offset plus its width;
* the stream's start or a finished node: not proved here.  `rewind` then stands at byte 0 in front of a
  leading byte-order mark, or at the first column of the node's line, and no state of the scan does.

No leaf of `OwedStepSplit` is paid: each of the seven still asks for the last case.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedStart
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix levelsOf adOf)
open L4YAML.Proofs.IndentReplay (IndentReplay)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PositionalStepFacts (PT replay cursorOf)
open L4YAML.Tests.Guards.CursorReplayAgreement (cursorOf_of_prefix)

/-! ## The cursor relation reads six fields and the saved key -/

/-- The fields the cursor relation reads, on a blank state with no key saved. -/
def core (s : ScannerState) : ScannerState :=
  let b := ScannerState.mk' ""
  { b with tokens := s.tokens, offset := s.offset, col := s.col, indents := s.indents, flowLevel := s.flowLevel,
           flowStack := s.flowStack }

lemma core_eq {a b : ScannerState} (ht : a.tokens = b.tokens) (ho : a.offset = b.offset) (hc : a.col = b.col)
    (hi : a.indents = b.indents) (hl : a.flowLevel = b.flowLevel) (hs : a.flowStack = b.flowStack) :
    core a = core b := by simp only [core, ht, ho, hc, hi, hl, hs]

lemma guard_off (P : TRel) : Guard (false = true) P = Nope := by
  funext a b e; simp [Guard, Nope]

/-- With no key saved the head is the head of the six fields. -/
lemma head_core {i : String} {s : ScannerState} (h : keyOk s = false) : OwedStatement.Head i s = OwedStatement.Head i (core s) := by
  have hc : keyOk (core s) = false := rfl
  have hb : BlockHead i s = BlockHead i (core s) := by
    unfold BlockHead
    simp only [h, hc, guard_off]
    try rfl
  have hf : ∀ n c st, FlowInner n c i s st = FlowInner n c i (core s) st := by
    intro n c st
    cases st with
    | nil => rfl
    | cons top rest =>
      simp only [FlowInner, FlowEntry, h, hc, guard_off]
      try rfl
  unfold OwedStatement.Head FlowHead
  simp only [hb, hf]
  try rfl

lemma cursor_of_head {i : String} {s : ScannerState} (h : OwedStatement.Head i s = OwedStatement.Head i (core s)) :
    Cursor i s ↔ Cursor i (core s) := by
  have ht : ∀ ls, Tails i (core s) ls = Tails i s ls := OwedHere.tails_congr (fun _ => rfl)
  unfold Cursor
  rw [h, show levelsOf (core s) = levelsOf s from rfl, ht, show surf i (core s) = surf i s from rfl]

/-! ## `rewind`, by the tokens it keeps and the byte it stands at -/

/-- The start `rewind` builds on the tokens `pre` at byte `off`. -/
def startAt (i : String) (s : ScannerState) (pre : List PT) (off : Nat) : ScannerState :=
  { s with tokens := pre.toArray, offset := off, line := (cursorOf i off).1, col := (cursorOf i off).2,
           indents := (#[{ column := -1, isSequence := false }] : Array IndentEntry) ++
             ((replay pre.toArray).map fun (cq : Int × Bool) =>
               ({ column := cq.1, isSequence := cq.2 } : IndentEntry)).toArray,
           simpleKey := { s.simpleKey with possible := false } }

/-- The byte: behind the last token in front of the node when it has a width, else the start of the
node's line when that is a later one. -/
def startOff (L pre : List PT) (last : PT) : Option Nat :=
  let width : Option Nat := match last.val with
    | .value | .blockEntry | .key | .flowEntry | .flowSequenceStart | .flowMappingStart
    | .flowSequenceEnd | .flowMappingEnd => some 1
    | .documentStart | .documentEnd => some 3
    | .streamStart => some 0
    | _ => none
  let node := (L.drop pre.length).find? isReal
  let lineStart : Option Nat := node.bind fun t =>
    if t.pos.line > last.pos.line then some (t.pos.offset - t.pos.col) else none
  match width with | some wd => some (last.pos.offset + wd) | none => lineStart

lemma rewind_eq (i : String) (s : ScannerState) : rewind i s =
    if target s = (realToks s).length then none else
    match (cutAt s.tokens.toList (target s)).getLast? with
    | none => none
    | some last => (startOff s.tokens.toList (cutAt s.tokens.toList (target s)) last).map
        (startAt i s (cutAt s.tokens.toList (target s))) := rfl

lemma afterNode_length : ∀ (l : List PT) (d : Nat), (afterNode l d).length ≤ l.length
  | [], _ => by simp [afterNode]
  | t :: r, d => by
    unfold afterNode
    dsimp only
    split <;> first
      | exact Nat.le_succ_of_le (afterNode_length r _)
      | (split <;> first | exact Nat.le_succ_of_le (afterNode_length r _) | simp)

lemma target_le (s : ScannerState) : target s ≤ (realToks s).length := by
  unfold target
  dsimp only
  refine Nat.le_trans (List.dropWhile_sublist _).length_le ?_
  split
  · exact afterNode_length _ _
  · exact Nat.le_refl _

lemma cutAt_length : ∀ (L : List PT) (k : Nat), (cutAt L k).length ≤ L.length
  | [], k => by cases k <;> simp [cutAt]
  | t :: r, 0 => by simp [cutAt]
  | t :: r, k + 1 => by simpa [cutAt] using cutAt_length r _

lemma cutAt_append (N : List PT) : ∀ (L : List PT) (k : Nat), k ≤ (L.filter isReal).length →
    cutAt (L ++ N) k = cutAt L k
  | [], k, h => by obtain rfl : k = 0 := by simpa using h
                   cases N <;> simp [cutAt]
  | t :: r, 0, _ => by simp [cutAt]
  | t :: r, k + 1, h => by
    simp only [List.cons_append, cutAt, List.cons.injEq, true_and]
    apply cutAt_append N r
    by_cases ht : isReal t = true <;> simp [ht] at h ⊢ <;> omega

/-- Through the last real token: all of the tokens it ends. -/
lemma cutAt_all (N : List PT) {v : PT} (hv : isReal v = true) : ∀ L : List PT,
    cutAt (L ++ v :: N) ((L.filter isReal).length + 1) = L ++ [v]
  | [] => by cases N <;> simp [cutAt, hv]
  | t :: r => by by_cases ht : isReal t = true <;> simp [cutAt, ht, cutAt_all N hv r]

/-- Behind a pushed property, scalar or alias the target is the real tokens in front less their properties. -/
lemma target_push {s s' : ScannerState} {t : PT} (hr : realToks s' = t :: realToks s)
    (ht : t.val.isNodeProperty = true ∨ t.val.isNodeBody = true) :
    target s' = ((realToks s).dropWhile (·.val.isNodeProperty)).length := by
  unfold target
  rw [hr]
  rcases ht with ht | ht
  · have hf : finished t.val = false := by
      cases hv : t.val <;> simp [hv, YamlToken.isNodeProperty] at ht <;> rfl
    simp [hf, ht]
  · have hf : finished t.val = true ∧ afterNode (t :: realToks s) 0 = realToks s := by
      cases hv : t.val <;> simp [hv, YamlToken.isNodeBody] at ht <;> simp [finished, afterNode, hv]
    simp [hf.1, hf.2]

lemma startOff_append {L pre N : List PT} {last : PT} {off : Nat} (hle : pre.length ≤ L.length)
    (h : startOff L pre last = some off) : startOff (L ++ N) pre last = some off := by
  cases hv : last.val <;> simp only [startOff, hv] at h ⊢ <;> first
    | exact h
    | (obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 h
       rw [List.drop_append_of_le_length hle, List.find?_append, h1]
       exact h2)

/-- **The start is kept by a step that appends and keeps the target.** -/
lemma rewind_push {i : String} {s s' r : ScannerState} {N : List PT}
    (ht : s'.tokens.toList = s.tokens.toList ++ N) (hk : target s' = target s) (hp : Pending s')
    (h : rewind i s = some r) :
    ∃ pre off, r = startAt i s pre off ∧ rewind i s' = some (startAt i s' pre off) := by
  have hcut : cutAt s'.tokens.toList (target s') = cutAt s.tokens.toList (target s) := by
    rw [ht, hk]; exact cutAt_append N _ _ (by simpa [realToks] using target_le s)
  have hp' : ¬ target s' = (realToks s').length := hp
  rw [rewind_eq] at h ⊢
  simp only [hp', ↓reduceIte, hcut]
  split at h
  · cases h
  · cases hl : (cutAt s.tokens.toList (target s)).getLast? with
    | none => simp [hl] at h
    | some last =>
      simp only [hl, Option.map_eq_some_iff] at h ⊢
      obtain ⟨off, ho, rfl⟩ := h
      exact ⟨_, off, rfl, off, ht ▸ startOff_append (cutAt_length _ _) ho, rfl⟩

/-! ## A content arm's step -/

/-- The seven arms that push a property or a node. -/
def content : List Arm := [.anchor, .alias, .tag, .blockScalar, .doubleQuoted, .singleQuoted, .plain]

/-- Preprocessing appends no real token. -/
lemma toks_preprocess {s p : ScannerState} {c : Char} (h : scanNextToken_preprocess s = .ok (some (p, c))) :
    ∃ N, p.tokens.toList = s.tokens.toList ++ N ∧ ∀ t ∈ N, isReal t = false := by
  obtain ⟨u, k, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim h
  have ht := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s k hsk
  obtain ⟨E, h1, h2⟩ : ∃ E, u.tokens.toList = s.tokens.toList ++ E ∧ ∀ t ∈ E, isReal t = false := by
    rcases hu with rfl | rfl
    · exact ⟨[], by simp [ht], by simp⟩
    · obtain ⟨E, h1, h2⟩ := PositionalStepProofs.unwind_toks k k.col
      exact ⟨E, by rw [← ht]; exact h1, fun t hm => by rw [isReal, (h2 t hm).1]; decide⟩
  rcases L4YAML.Proofs.StreamAccum.saveSimpleKey_cases u with ⟨e, -⟩ | ⟨e, -⟩
  · exact ⟨E, by simp [e, h1], h2⟩
  · refine ⟨E ++ [⟨u.currentPos, .placeholder, u.currentPos⟩, ⟨u.currentPos, .placeholder, u.currentPos⟩],
      by simp [e, h1], fun t hm => ?_⟩
    rcases List.mem_append.1 hm with hm | hm
    · exact h2 t hm
    · simp at hm; rcases hm with rfl | rfl <;> rfl

/-- **A content arm's step**: tokens that are not real, then one property, scalar or alias; the flow kept. -/
lemma content_step {a : Arm} (hm : a ∈ content) {s p s' : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') :
    ∃ N T, s'.tokens.toList = s.tokens.toList ++ (N ++ [T]) ∧ realToks s' = T :: realToks s ∧
      (T.val.isNodeProperty = true ∨ T.val.isNodeBody = true) ∧
      s'.flowLevel = s.flowLevel ∧ s'.flowStack = s.flowStack := by
  have hc : scanNextToken_dispatchContent (adOf p) c = .ok s' := by
    cases a <;> first | exact ha.2 | exact ha.2.2 | exact absurd hm (by decide)
  obtain ⟨N, hN, hreal⟩ := toks_preprocess hpre
  obtain ⟨tk, htk, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hc
  have had : (adOf p).tokens = p.tokens ∧ (adOf p).flowLevel = p.flowLevel ∧ (adOf p).flowStack = p.flowStack := by
    unfold adOf; split <;> exact ⟨rfl, rfl, rfl⟩
  have ht : s'.tokens.toList = s.tokens.toList ++ (N ++ [⟨(adOf p).currentPos, tk, (adOf p).currentPos⟩]) := by
    rw [hpush, had.1]; simp [hN]
  have hT : isReal (⟨(adOf p).currentPos, tk, (adOf p).currentPos⟩ : PT) = true := by
    rcases htk with h | h <;> cases tk <;> simp [YamlToken.isNodeBody, YamlToken.isNodeProperty] at h <;> rfl
  refine ⟨N, _, ht, ?_, htk.symm, ?_, ?_⟩
  · have hN0 : N.filter isReal = [] := List.filter_eq_nil_iff.2 fun t hm => by simpa using hreal t hm
    rw [OwedHere.realToks_append ht]; simp [hN0, hT]
  · rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc, had.2.1,
      L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hpre]
  · rw [L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack _ _ _ hc, had.2.2,
      L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hpre]

/-! ## Behind a property -/

/-- **The start behind a property** is the start the state in front owed. -/
lemma start_behind_property {a : Arm} (hm : a ∈ content) {i : String} {s p s' : ScannerState} {c : Char}
    (hO : Owed i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s')
    {h : PT} {rest : List PT} (hr : realToks s = h :: rest) (hh : h.val.isNodeProperty = true) :
    Field.start.Holds i s' := by
  intro hpend
  obtain ⟨N, T, ht, hr', hT, hfl, hfs⟩ := content_step hm hpre ha
  have hf : finished h.val = false := by
    cases hv : h.val <;> simp [hv, YamlToken.isNodeProperty] at hh <;> rfl
  have hts : target s = ((realToks s).dropWhile (·.val.isNodeProperty)).length := by
    unfold target; simp [hr, hf]
  have hps : Pending s := by
    unfold Pending
    rw [hts, hr, List.dropWhile_cons_of_pos (by simpa using hh)]
    have := (List.dropWhile_sublist (l := rest) fun t : PT => t.val.isNodeProperty).length_le
    simp only [List.length_cons]; omega
  obtain ⟨r, hrw, hcur⟩ := hO.start hps
  obtain ⟨pre, off, rfl, hrw'⟩ := rewind_push ht ((target_push hr' hT).trans hts.symm) hpend hrw
  refine ⟨_, hrw', ?_⟩
  have e : core (startAt i s' pre off) = core (startAt i s pre off) := core_eq rfl rfl rfl rfl hfl hfs
  rw [cursor_of_head (head_core rfl), e]
  exact (cursor_of_head (head_core rfl)).1 hcur

/-! ## Behind an indicator, a marker or an open bracket -/

/-- The width of a token that ends no node and is no property, when `rewind` reads one off it. -/
def indicator : YamlToken → Option Nat
  | .value | .blockEntry | .key | .flowEntry | .flowSequenceStart | .flowMappingStart => some 1
  | .documentStart | .documentEnd => some 3
  | _ => none

/-- `indents` is the sentinel and the replay of the tokens. -/
lemma indents_of_replay {s : ScannerState} (h : IndentReplay s) :
    s.indents = (#[{ column := -1, isSequence := false }] : Array IndentEntry) ++
      ((replay s.tokens).map fun (cq : Int × Bool) => ({ column := cq.1, isSequence := cq.2 } : IndentEntry)).toArray := by
  obtain ⟨⟨h1, -⟩, h2⟩ := h
  have hid : ∀ l : List IndentEntry, l.map (fun e => ({ column := e.column, isSequence := e.isSequence } : IndentEntry)) = l :=
    fun l => by induction l <;> simp_all
  have hm : s.indents.toList.map (fun e => (e.column, e.isSequence)) = (-1, false) :: replay s.tokens := by
    have h2' : (s.indents.toList.drop 1).map (fun e => (e.column, e.isSequence)) = replay s.tokens := h2
    rw [show s.indents.toList = s.indents.toList.take 1 ++ s.indents.toList.drop 1 from (List.take_append_drop 1 _).symm,
      List.map_append, h1, h2']; rfl
  have := congrArg (List.map fun (cq : Int × Bool) => ({ column := cq.1, isSequence := cq.2 } : IndentEntry)) hm
  rw [List.map_map] at this
  apply Array.toList_inj.1
  rw [← hid s.indents.toList]
  simpa [Function.comp_def] using this

/-- Behind such a token the head reads no saved key. -/
lemma head_plain {i : String} {s : ScannerState} {L₀ : List PT} {v : PT} {wd : Nat}
    (hl : s.tokens.toList = L₀ ++ [v]) (hw : indicator v.val = some wd) : OwedStatement.Head i s = OwedStatement.Head i (core s) := by
  have hp : propsOf s = [] := by
    simp only [propsOf, hl, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [List.takeWhile_cons_of_neg (by cases hv : v.val <;> simp [indicator, hv] at hw <;> simp [YamlToken.isNodeProperty])]
    rfl
  have hR : realToks s = v :: L₀.reverse.filter isReal := by
    have : isReal v = true := by cases hv : v.val <;> simp [indicator, hv] at hw <;> simp [isReal, hv]
    simp [realToks, hl, this]
  have hpk : parkOf s ≠ .finished := by
    simp only [parkOf, hp, hl, List.reverse_append, List.reverse_singleton, List.singleton_append]
    cases hv : v.val <;> simp [indicator, hv] at hw <;> simp [hv, isDirective, finished, YamlToken.isNodeProperty]
  have e1 : propsOf (core s) = propsOf s := rfl
  have e2 : parkOf (core s) = parkOf s := rfl
  have e3 : realToks (core s) = realToks s := rfl
  have hb : BlockHead i s = BlockHead i (core s) := by
    unfold BlockHead
    simp only [e1, e2, hp, hpk, List.isEmpty_nil, ↓reduceIte]
    try rfl
  have hf : ∀ n c st, FlowInner n c i s st = FlowInner n c i (core s) st := by
    intro n c st
    cases st with
    | nil => rfl
    | cons top rest =>
      cases hv : v.val <;> simp [indicator, hv] at hw <;>
        (simp only [FlowInner, FlowEntry, e3, hR, List.head?_cons, Option.map_some, hv, finished]; try rfl)
  unfold OwedStatement.Head FlowHead
  simp only [hb, hf]
  try rfl

/-- **The start behind an indicator, a marker or an open bracket** is the state in front, given that
its cursor stands at the token's offset plus its width. -/
lemma start_behind_indicator {a : Arm} (hm : a ∈ content) {i : String} {s p s' : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hO : Owed i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : a.At p c s') {L₀ : List PT} {v : PT} {wd : Nat} (hl : s.tokens.toList = L₀ ++ [v])
    (hw : indicator v.val = some wd) (ho : s.offset = v.pos.offset + wd) : Field.start.Holds i s' := by
  intro hpend
  obtain ⟨N, T, ht, hr', hT, hfl, hfs⟩ := content_step hm hpre ha
  have hv : isReal v = true ∧ v.val.isNodeProperty = false := by
    cases hvv : v.val <;> simp [indicator, hvv] at hw <;> simp [isReal, hvv, YamlToken.isNodeProperty]
  have hR : realToks s = v :: L₀.reverse.filter isReal := by simp [realToks, hl, hv.1]
  have hk : target s' = (L₀.filter isReal).length + 1 := by
    rw [target_push hr' hT, hR, List.dropWhile_cons_of_neg (by simp [hv.2])]; simp
  have hcut : cutAt s'.tokens.toList (target s') = L₀ ++ [v] := by
    rw [ht, hl, hk]; simpa using cutAt_all (N ++ [T]) hv.1 L₀
  have hoff : startOff s'.tokens.toList (L₀ ++ [v]) v = some s.offset := by
    cases hvv : v.val <;> simp [indicator, hvv] at hw <;> subst hw <;> simp [startOff, hvv, ho]
  have hrw : rewind i s' = some (startAt i s' (L₀ ++ [v]) s.offset) := by
    have hp' : ¬ target s' = (realToks s').length := hpend
    rw [rewind_eq]; simp [hp', hcut, hoff]
  refine ⟨_, hrw, ?_⟩
  have htok : (L₀ ++ [v]).toArray = s.tokens := by rw [← hl]
  have e : core (startAt i s' (L₀ ++ [v]) s.offset) = core s :=
    core_eq htok rfl (by show (cursorOf i s.offset).2 = s.col; rw [cursorOf_of_prefix path])
      (by unfold startAt; dsimp only; rw [htok]; exact (indents_of_replay hO.indents).symm) hfl hfs
  rw [cursor_of_head (head_core rfl), e]
  exact (cursor_of_head (head_plain hl hw)).1 hO.here

/-- info: 'L4YAML.Tests.Guards.OwedStart.start_behind_property' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_behind_property

/-- info: 'L4YAML.Tests.Guards.OwedStart.start_behind_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms start_behind_indicator

end L4YAML.Tests.Guards.OwedStart
