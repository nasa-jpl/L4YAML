/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedStatement

/-!
# The continuation as a left fold of the token prefix (experiment, branch `feature/state-as-token-fold`)

`OwedStatement`'s projections look back from the end of the token list.  Here one state `Cont` with
one step per token, and each projection read off `cont i tokens = tokens.foldl (step i) {}`.  The tie
lemmas (`*_eq`) say each folded projection is the present one; `Cursor` and `Owed` are not restated.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.ContFold
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf frameOf walk_push)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.PositionalStepFacts (PT replay IndentCols)
open L4YAML.Tests.Guards.OwedStatement

/-- What the fold keeps of the last `.key` at a column. -/
structure KeyInfo where
  /-- it sits on a `?` -/
  q : Bool
  off : Nat
  /-- the offset of the token behind it -/
  next : Option Nat
  /-- a `.value` at its column stands behind it -/
  val : Bool

/-- The continuation state. -/
structure Cont where
  /-- `realToks` -/
  real : List PT := []
  /-- `sameIndentSequenceOpen`, per column -/
  seqOpen : Int → Bool := fun _ => false
  /-- `IndentReplay.replay` -/
  ind : List (Int × Bool) := []
  /-- the last `.key` per column -/
  keys : Nat → Option KeyInfo := fun _ => none
  /-- the last token is a `.key`, at this column -/
  lastKey : Option Nat := none
  /-- `propsOf` -/
  props : List PT := []
  /-- the tokens that are no placeholder, last first -/
  np : List PT := []
  /-- the last token is a placeholder -/
  lastPh : Bool := false

/-- One token. -/
def step (i : String) (k : Cont) (t : PT) : Cont :=
  let keys₁ : Nat → Option KeyInfo := fun w =>
    if k.lastKey = some w then (k.keys w).map fun x => { x with next := some t.pos.offset } else k.keys w
  { real := if isReal t then t :: k.real else k.real
    seqOpen := fun c =>
      if t.val == .blockEntry && (t.pos.col : Int) == c then true
      else if (t.val == .key || t.val == .value) && (t.pos.col : Int) <= c then false
      else k.seqOpen c
    ind := L4YAML.Proofs.IndentReplay.act k.ind t
    keys := fun w =>
      if t.val == .key && t.pos.col == w then
        some { q := charAt i t.pos.offset == some '?', off := t.pos.offset, next := none, val := false }
      else if t.val == .value && t.pos.col == w then (keys₁ w).map fun x => { x with val := true }
      else keys₁ w
    lastKey := if t.val == .key then some t.pos.col else none
    props := if t.val.isNodeProperty then t :: k.props else if t.val == .placeholder then k.props else []
    np := if t.val != .placeholder then t :: k.np else k.np
    lastPh := t.val == .placeholder }

/-- The continuation behind a token list. -/
def cont (i : String) (l : List PT) : Cont := l.foldl (step i) {}

lemma cont_append (i : String) (l m : List PT) : cont i (l ++ m) = m.foldl (step i) (cont i l) :=
  List.foldl_append ..

lemma cont_snoc (i : String) (l : List PT) (t : PT) : cont i (l ++ [t]) = step i (cont i l) t := by
  simp [cont]

lemma snoc_ind {α : Type} {P : List α → Prop} (nil : P []) (snoc : ∀ l t, P l → P (l ++ [t])) : ∀ l, P l := by
  intro l
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons t r ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- A projection every token of a list leaves, the list leaves. -/
lemma foldl_keep {α : Type} (f : Cont → α) (i : String) {P : PT → Prop} (h : ∀ k t, P t → f (step i k t) = f k) :
    ∀ (m : List PT) (k : Cont), (∀ t ∈ m, P t) → f (m.foldl (step i) k) = f k
  | [], _, _ => rfl
  | t :: m, k, hm => by
    rw [List.foldl_cons, foldl_keep f i h m _ fun u hu => hm u (by simp [hu]), h k t (hm t (by simp))]

/-! ## The folded projections -/

def Cont.frame (k : Cont) (e : Int × Bool) : List FrameLevel :=
  if !e.2 && k.seqOpen e.1 then [FrameLevel.seq e.1.toNat, { width := e.1.toNat, isSeq := e.2 }]
  else [{ width := e.1.toNat, isSeq := e.2 }]

def Cont.levels (k : Cont) : List FrameLevel := k.ind.reverse.flatMap k.frame

def Cont.explicitKey (k : Cont) (w : Nat) : Bool :=
  ((k.keys w).map fun x => x.q && (x.next.map (· != x.off)).getD true).getD false

def Cont.explicitOpen (k : Cont) (w : Nat) : Bool :=
  k.explicitKey w && !((k.keys w).map (·.val)).getD false

/-! ## The ties -/

lemma real_eq (i : String) (l : List PT) : (cont i l).real = l.reverse.filter isReal := by
  induction l using snoc_ind with
  | nil => rfl
  | snoc l t ih =>
    rw [cont_snoc, List.reverse_append]
    by_cases h : isReal t = true <;> simp [step, ih, h]

lemma realToks_eq (i : String) (s : ScannerState) : realToks s = (cont i s.tokens.toList).real := (real_eq ..).symm

lemma seqOpen_eq (i : String) (l : List PT) (c : Int) :
    (cont i l).seqOpen c = sameIndentSequenceOpen l.toArray c := by
  induction l using snoc_ind with
  | nil => rfl
  | snoc l t ih => rw [cont_snoc, ← List.push_toArray, walk_push, ← ih]; rfl

lemma ind_eq (i : String) (l : List PT) : (cont i l).ind = replay l.toArray := by
  induction l using snoc_ind with
  | nil => rfl
  | snoc l t ih =>
    rw [cont_snoc, show (step i (cont i l) t).ind = L4YAML.Proofs.IndentReplay.act (cont i l).ind t from rfl, ih]
    simp [replay, L4YAML.Proofs.IndentReplay.replay]

/-- `levelsOf` is the folded levels, where `indents` replays the tokens. -/
lemma levels_eq (i : String) {s : ScannerState} (h : IndentCols s) : levelsOf s = (cont i s.tokens.toList).levels := by
  have hf : ∀ e : IndentEntry, frameOf s.tokens e = (cont i s.tokens.toList).frame (e.column, e.isSequence) := by
    intro e
    simp only [frameOf, Cont.frame, seqOpen_eq, Array.toArray_toList, FrameLevel.ofEntry]
  unfold levelsOf Cont.levels
  rw [ind_eq, Array.toArray_toList, ← h, ← List.map_reverse, List.flatMap_map]
  rw [show frameOf s.tokens = _ from funext hf]

/-- The last `.key` at column `w` in a reversed list, as the fold keeps it. -/
def keyAt (i : String) (rev : List PT) (w : Nat) : Option KeyInfo :=
  let after := rev.takeWhile fun t => !(t.val == .key && t.pos.col == w)
  (rev.drop after.length).head?.map fun k =>
    { q := charAt i k.pos.offset == some '?', off := k.pos.offset, next := after.getLast?.map (·.pos.offset),
      val := after.any fun t => t.val == .value && t.pos.col == w }

lemma keys_eq (i : String) (l : List PT) :
    (∀ w, (cont i l).keys w = keyAt i l.reverse w) ∧
      (cont i l).lastKey = (l.reverse.head?.filter (·.val == .key)).map (·.pos.col) := by
  induction l using snoc_ind with
  | nil => exact ⟨fun _ => rfl, rfl⟩
  | snoc l t ih =>
    obtain ⟨ihk, ihl⟩ := ih
    rw [cont_snoc, List.reverse_append, List.reverse_singleton, List.singleton_append]
    refine ⟨fun w => ?_, ?_⟩
    · by_cases hk : (t.val == .key && t.pos.col == w) = true
      · obtain ⟨h1, rfl⟩ : (t.val == .key) = true ∧ t.pos.col = w := by simpa using hk
        simp [step, keyAt, h1]
      · have hk' : (t.val == .key && t.pos.col == w) = false := by simpa using hk
        -- the entry behind the pending `next`
        have h₁ : (if (cont i l).lastKey = some w then ((cont i l).keys w).map fun x => { x with next := some t.pos.offset }
            else (cont i l).keys w) =
            ((l.reverse.drop (l.reverse.takeWhile fun t => !(t.val == .key && t.pos.col == w)).length).head?.map fun k =>
              ({ q := charAt i k.pos.offset == some '?', off := k.pos.offset,
                 next := ((t :: l.reverse.takeWhile fun t => !(t.val == .key && t.pos.col == w)).getLast?).map (·.pos.offset),
                 val := (l.reverse.takeWhile fun t => !(t.val == .key && t.pos.col == w)).any fun t => t.val == .value && t.pos.col == w } : KeyInfo)) := by
          rw [ihk, ihl]
          cases hr : l.reverse with
          | nil => simp [keyAt]
          | cons u r =>
            by_cases hu : (u.val == .key && u.pos.col == w) = true
            · have : u.val == .key ∧ u.pos.col = w := by simpa using hu
              simp [keyAt, this.1, this.2, Option.filter]
            · have hu' : (u.val == .key && u.pos.col == w) = false := by simpa using hu
              have hne : ¬ ((some u).filter (·.val == .key)).map (·.pos.col) = some w := by
                intro h
                by_cases hv : (u.val == .key) = true
                · simp [Option.filter, hv] at h; simp [hv, h] at hu'
                · simp [Option.filter, hv] at h
              simp only [List.head?_cons, hne, ↓reduceIte, keyAt, List.takeWhile_cons, hu', Bool.not_false,
                List.length_cons, List.drop_succ_cons, List.getLast?_cons_cons]
        by_cases hv : (t.val == .value && t.pos.col == w) = true
        · simp only [step, hk', hv, Bool.false_eq_true, ↓reduceIte, h₁]
          simp only [keyAt, List.takeWhile_cons, hk', Bool.not_false, ↓reduceIte, List.length_cons, List.drop_succ_cons, List.any_cons, hv, Bool.true_or, Option.map_map]
          rfl
        · have hv' : (t.val == .value && t.pos.col == w) = false := by simpa using hv
          simp only [step, hk', hv', Bool.false_eq_true, ↓reduceIte, h₁]
          simp only [keyAt, List.takeWhile_cons, hk', Bool.not_false, ↓reduceIte, List.length_cons, List.drop_succ_cons, List.any_cons, hv', Bool.false_or]
    · by_cases hv : (t.val == .key) = true <;> simp [step, hv, Option.filter]

lemma explicit_eq (i : String) (s : ScannerState) (w : Nat) :
    explicitKey i s w = (cont i s.tokens.toList).explicitKey w ∧
      explicitOpen i s w = (cont i s.tokens.toList).explicitOpen w := by
  have hk : explicitKey i s w = (cont i s.tokens.toList).explicitKey w := by
    rw [Cont.explicitKey, (keys_eq i _).1 w]
    simp [OwedStatement.explicitKey, keyAt, Option.map_map, Function.comp_def]
  refine ⟨hk, ?_⟩
  rw [OwedStatement.explicitOpen, hk, Cont.explicitOpen, (keys_eq i _).1 w]
  cases h : (s.tokens.toList.reverse.drop
      (s.tokens.toList.reverse.takeWhile fun t => !(t.val == .key && t.pos.col == w)).length).head? with
  | none => simp only [Cont.explicitKey, (keys_eq i _).1 w, keyAt, h, Option.map_none, Option.getD_none, Bool.false_and]
  | some k => simp only [keyAt, h, Option.map_some, Option.getD_some]

/-! ## The park -/

/-- `parkOf`, off the fold. -/
def Cont.park (k : Cont) : Park :=
  let real := k.np.dropWhile (·.val.isNodeProperty)
  let named : Option YamlToken → Park := fun
    | some YamlToken.streamStart => .streamStart
    | some YamlToken.documentStart => .documentStart
    | some YamlToken.documentEnd => .documentEnd
    | some YamlToken.value => .value
    | some YamlToken.blockEntry => .blockEntry
    | some YamlToken.key => .key
    | some v => if finished v then .finished else .other
    | none => .other
  let p := named (real.head?.map (·.val))
  let start := fun (q : Park) => q == .streamStart || q == .documentEnd
  if (real.head?.map (isDirective ·.val)).getD false then
    if k.props.isEmpty && start (named ((real.dropWhile (isDirective ·.val)).head?.map (·.val))) then .directive
    else .other
  else if start p && k.props.isEmpty && k.lastPh then .directive else p

lemma props_eq (i : String) (l : List PT) :
    (cont i l).props = (l.reverse.takeWhile fun t => t.val.isNodeProperty || t.val == .placeholder).filter
      (·.val.isNodeProperty) := by
  induction l using snoc_ind with
  | nil => rfl
  | snoc l t ih =>
    rw [cont_snoc, List.reverse_append, List.reverse_singleton, List.singleton_append]
    by_cases hp : t.val.isNodeProperty = true
    · simp [step, hp, ih]
    · by_cases hh : (t.val == .placeholder) = true <;> simp [step, hp, hh, ih]

lemma propsOf_eq (i : String) (s : ScannerState) : propsOf s = (cont i s.tokens.toList).props := (props_eq ..).symm

lemma np_eq (i : String) (l : List PT) :
    (cont i l).np = l.reverse.filter (·.val != .placeholder) ∧
      (cont i l).lastPh = (l.reverse.head?.map fun (t : PT) => t.val == .placeholder).getD false := by
  induction l using snoc_ind with
  | nil => exact ⟨rfl, rfl⟩
  | snoc l t ih =>
    rw [cont_snoc, List.reverse_append, List.reverse_singleton, List.singleton_append]
    refine ⟨?_, by simp [step]⟩
    by_cases hh : (t.val != .placeholder) = true <;> simp [step, hh, ih.1]

/-- Behind properties and placeholders, the tokens that are no placeholder. -/
lemma behind_run : ∀ R : List PT,
    (R.dropWhile fun t => t.val.isNodeProperty || t.val == .placeholder).filter (·.val != .placeholder) =
      (R.filter (·.val != .placeholder)).dropWhile (·.val.isNodeProperty)
  | [] => rfl
  | t :: R => by
    by_cases hp : t.val.isNodeProperty = true
    · have hn : (t.val != .placeholder) = true := by cases hv : t.val <;> simp_all [YamlToken.isNodeProperty]
      simp [List.dropWhile_cons, List.filter_cons, hp, hn, behind_run R]
    · by_cases hh : (t.val == .placeholder) = true
      · have hn : (t.val != .placeholder) = false := by simpa using hh
        simp [List.dropWhile_cons, List.filter_cons, hh, hn, behind_run R]
      · have hn : (t.val != .placeholder) = true := by simpa using hh
        simp [List.dropWhile_cons, List.filter_cons, hp, hh, hn]

/-- With no property in the run, nothing is dropped. -/
lemma behind_bare : ∀ R : List PT,
    ((R.takeWhile fun t => t.val.isNodeProperty || t.val == .placeholder).filter (·.val.isNodeProperty)) = [] →
    (R.filter (·.val != .placeholder)).dropWhile (·.val.isNodeProperty) = R.filter (·.val != .placeholder) ∧
      R.dropWhile (·.val.isNodeProperty) = R
  | [], _ => ⟨rfl, rfl⟩
  | t :: R, h => by
    by_cases hp : t.val.isNodeProperty = true
    · simp [List.takeWhile_cons, hp] at h
    · by_cases hh : (t.val == .placeholder) = true
      · have hn : (t.val != .placeholder) = false := by simpa using hh
        simp only [List.takeWhile_cons, hp, hh, Bool.or_true, ↓reduceIte, List.filter_cons, Bool.false_eq_true] at h
        simp [List.filter_cons, hn, List.dropWhile_cons, hp, (behind_bare R h).1]
      · have hn : (t.val != .placeholder) = true := by simpa using hh
        simp [List.filter_cons, hn, List.dropWhile_cons, hp]

lemma park_eq (i : String) (s : ScannerState) : parkOf s = (cont i s.tokens.toList).park := by
  have hb : (s.tokens.toList.reverse.dropWhile fun t =>
      t.val.isNodeProperty || (t.val == .placeholder && !(propsOf s).isEmpty)).filter (·.val != .placeholder) =
      (cont i s.tokens.toList).np.dropWhile (·.val.isNodeProperty) := by
    rw [(np_eq i _).1]
    by_cases he : (propsOf s).isEmpty = true
    · have h0 : propsOf s = [] := by simpa using he
      obtain ⟨h1, h2⟩ := behind_bare _ h0
      simp only [he, Bool.not_true, Bool.and_false, Bool.or_false, h1, h2]
    · simp only [he, Bool.not_false, Bool.and_true, behind_run]
  unfold parkOf Cont.park
  simp only [hb, ← propsOf_eq, (np_eq i _).2]
  rfl

end L4YAML.Tests.Guards.ContFold
