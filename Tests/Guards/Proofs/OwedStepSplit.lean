/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedStatement
public meta import Tests.Guards.Proofs.OwedStatement
public meta import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public meta import L4YAML.Scanner.Scanner
public import Tests.Guards.Proofs.PositionalStepAssembly
public import L4YAML.Proofs.Scanner.FlowReplay
public import L4YAML.Proofs.Scanner.IndentReplay

/-!
# The step of `Owed` without `SideContentRest`, SPLIT into leaves (item 885)

`OwedStepFree` is item 868's `OwedStep` less its `SideContentRest` premise.  It is split by `Owed`'s
four fields against the 18 arms of `scanNextToken` that return a state: `Leaf f a` is one field at one
arm.  A leaf is a `Prop`, stated and not proved; `owedStepFree_of_open` proves the step from the leaves
`payment` leaves open, so the count of leaves and of paid leaves is read off this build
(`expectedLeaves`).  No `sorry`: an open leaf is a hypothesis of the split, never a declaration.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedStepSplit
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf scanSeed)
open L4YAML.Proofs.DirectiveRuns (vals toks)
open L4YAML.Proofs.FlowReplay (FlowReplay)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Tests.Guards.PositionalStepProofs (step_arms structural_elim)

/-- A step keeps `Owed` on a string of the language: `OwedStep` without `SideContentRest`. -/
def OwedStepFree : Prop := ∀ i s s', (∃ ev, TraceOf i ev) → ScanPrefix i s →
  Owed i s → scanNextToken s = .ok (some s') → Owed i s'

/-- Item 868's step follows from the premise-free one. -/
lemma owedStep_of_free (h : OwedStepFree) : OwedStep := fun i s s' m _ => h i s s' m

/-! ## The two axes -/

/-- `Owed`'s fields. -/
inductive Field where
  | indents | flow | here | start
deriving DecidableEq, Repr

/-- The arms of `scanNextToken` that return a state, in dispatch order. -/
inductive Arm where
  | docStart | docEnd | directive
  | seqStart | seqEnd | mapStart | mapEnd | flowEntry
  | blockEntry | key | value
  | anchor | alias | tag | blockScalar | doubleQuoted | singleQuoted | plain
deriving DecidableEq, Repr

def Field.all : List Field := [.indents, .flow, .here, .start]

def Arm.all : List Arm :=
  [.docStart, .docEnd, .directive, .seqStart, .seqEnd, .mapStart, .mapEnd, .flowEntry,
   .blockEntry, .key, .value, .anchor, .alias, .tag, .blockScalar, .doubleQuoted, .singleQuoted, .plain]

lemma Field.mem_all (f : Field) : f ∈ Field.all := by cases f <;> decide
lemma Arm.mem_all (a : Arm) : a ∈ Arm.all := by cases a <;> decide

/-- One field of `Owed` at a state. -/
def Field.Holds (f : Field) (i : String) (s : ScannerState) : Prop :=
  match f with
  | .indents => IndentReplay s
  | .flow => FlowReplay s
  | .here => Cursor i s
  | .start => Pending s → ∃ s₀, rewind i s = some s₀ ∧ Cursor i s₀

/-- The arm that took the preprocessed state `p` at the character `c` to `s'`. -/
def Arm.At (a : Arm) (p : ScannerState) (c : Char) (s' : ScannerState) : Prop :=
  match a with
  | .docStart => p.inFlow = false ∧ atDocumentStart p = true ∧ s' = scanDocumentStart p
  | .docEnd => scanDocumentEnd p = .ok s'
  | .directive => scanDirective p = .ok s'
  | .seqStart => s' = scanFlowSequenceStart (adOf p)
  | .seqEnd => s' = scanFlowSequenceEnd (adOf p)
  | .mapStart => s' = scanFlowMappingStart (adOf p)
  | .mapEnd => s' = scanFlowMappingEnd (adOf p)
  | .flowEntry => scanFlowEntry (adOf p) = .ok s'
  | .blockEntry => c = '-' ∧ scanBlockEntry (adOf p) = .ok s'
  | .key => c = '?' ∧ scanKey (adOf p) = .ok s'
  | .value => c = ':' ∧ scanValue (adOf p) = .ok s'
  | .anchor => c = '&' ∧ scanNextToken_dispatchContent (adOf p) c = .ok s'
  | .alias => c = '*' ∧ scanNextToken_dispatchContent (adOf p) c = .ok s'
  | .tag => c = '!' ∧ scanNextToken_dispatchContent (adOf p) c = .ok s'
  | .blockScalar => (c = '|' ∨ c = '>') ∧ scanNextToken_dispatchContent (adOf p) c = .ok s'
  | .doubleQuoted => c = '"' ∧ scanNextToken_dispatchContent (adOf p) c = .ok s'
  | .singleQuoted => c = '\'' ∧ scanNextToken_dispatchContent (adOf p) c = .ok s'
  | .plain => (c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'') ∧
      scanNextToken_dispatchContent (adOf p) c = .ok s'

/-- **A leaf**: one field of `Owed` behind one arm of a member's step. -/
def Leaf (f : Field) (a : Arm) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s →
  Owed i s → scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) →
  a.At p c s' → f.Holds i s'

/-! ## A step takes one arm -/

/-- The flow dispatcher by its five arms. -/
lemma flow_elim {q s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators q c = .ok (some s')) :
    s' = scanFlowSequenceStart q ∨ s' = scanFlowSequenceEnd q ∨ s' = scanFlowMappingStart q ∨
      s' = scanFlowMappingEnd q ∨ scanFlowEntry q = .ok s' := by
  unfold scanNextToken_dispatchFlowIndicators at h
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h; simp; done)
    | (rename_i he; simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
       exact .inr (.inr (.inr (.inr he))))

/-- The content dispatcher by the character it reads. -/
lemma content_elim {q s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent q c = .ok s') :
    ∃ a, a ∈ [Arm.anchor, .alias, .tag, .blockScalar, .doubleQuoted, .singleQuoted, .plain] ∧
      ∀ p, adOf p = q → a.At p c s' := by
  by_cases h1 : c = '&'
  · exact ⟨.anchor, by simp, fun p e => ⟨h1, e ▸ h⟩⟩
  by_cases h2 : c = '*'
  · exact ⟨.alias, by simp, fun p e => ⟨h2, e ▸ h⟩⟩
  by_cases h3 : c = '!'
  · exact ⟨.tag, by simp, fun p e => ⟨h3, e ▸ h⟩⟩
  by_cases h4 : c = '|'
  · exact ⟨.blockScalar, by simp, fun p e => ⟨.inl h4, e ▸ h⟩⟩
  by_cases h5 : c = '>'
  · exact ⟨.blockScalar, by simp, fun p e => ⟨.inr h5, e ▸ h⟩⟩
  by_cases h6 : c = '"'
  · exact ⟨.doubleQuoted, by simp, fun p e => ⟨h6, e ▸ h⟩⟩
  by_cases h7 : c = '\''
  · exact ⟨.singleQuoted, by simp, fun p e => ⟨h7, e ▸ h⟩⟩
  exact ⟨.plain, by simp, fun p e => ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, e ▸ h⟩⟩

/-- **Every step that returns a state takes one of the 18 arms.** -/
lemma step_arm {s s' : ScannerState} (h : scanNextToken s = .ok (some s')) :
    ∃ p c a, scanNextToken_preprocess s = .ok (some (p, c)) ∧ Arm.At a p c s' := by
  obtain ⟨p, c, hpre, harm⟩ := step_arms h
  refine ⟨p, c, ?_⟩
  rcases harm with hs | hf | hb | ⟨-, hc⟩
  · rcases structural_elim hs with h1 | h1 | h1
    · exact ⟨.docStart, hpre, h1⟩
    · exact ⟨.docEnd, hpre, h1⟩
    · exact ⟨.directive, hpre, h1⟩
  · rcases flow_elim hf with h1 | h1 | h1 | h1 | h1
    · exact ⟨.seqStart, hpre, h1⟩
    · exact ⟨.seqEnd, hpre, h1⟩
    · exact ⟨.mapStart, hpre, h1⟩
    · exact ⟨.mapEnd, hpre, h1⟩
    · exact ⟨.flowEntry, hpre, h1⟩
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
    · exact ⟨.blockEntry, hpre, h1⟩
    · exact ⟨.key, hpre, h1⟩
    · exact ⟨.value, hpre, h1⟩
  · obtain ⟨a, -, ha⟩ := content_elim hc
    exact ⟨a, hpre, ha p rfl⟩

/-- **The split.**  The 72 leaves give the premise-free step. -/
lemma owedStepFree_of_leaves (L : ∀ f a, Leaf f a) : OwedStepFree := fun i s s' m path hO h => by
  obtain ⟨p, c, a, hpre, ha⟩ := step_arm h
  exact ⟨L .indents a i s s' p c m path hO h hpre ha, L .flow a i s s' p c m path hO h hpre ha,
    L .here a i s s' p c m path hO h hpre ha, L .start a i s s' p c m path hO h hpre ha⟩

/-! ## The leaves already paid -/

/-- No node is pending behind a last token that is real, ends no node and is no property. -/
lemma not_pending_of_last {s : ScannerState} {l : List YamlToken} {v : YamlToken} (hv : vals s = l ++ [v])
    (hr : (v != .placeholder && v != .blockEnd) = true) (hf : finished v = false)
    (hp : v.isNodeProperty = false) : ¬ Pending s := by
  obtain ⟨l', r, ht, -, hr'⟩ := List.map_eq_append_iff.1 hv
  obtain ⟨t, rfl, rfl⟩ := List.map_eq_singleton_iff.1 hr'
  have h : realToks s = t :: l'.reverse.filter isReal := by simp [realToks, ht, isReal, hr]
  simp [Pending, target, h, hf, hp]

/-- The last token value behind an arm that leaves no node pending. -/
def Arm.last : Arm → Option YamlToken
  | .docStart => some .documentStart
  | .docEnd => some .documentEnd
  | .seqStart => some .flowSequenceStart
  | .mapStart => some .flowMappingStart
  | .flowEntry => some .flowEntry
  | .blockEntry => some .blockEntry
  | .key => some .key
  | .value => some .value
  | _ => none

/-- The arm's token lemma: its token is the last one. -/
lemma arm_last {a : Arm} {p s' : ScannerState} {c : Char} {v : YamlToken} (ha : a.At p c s')
    (hv : a.last = some v) : ∃ l, vals s' = l ++ [v] := by
  cases a <;> simp only [Arm.last, Option.some.injEq, reduceCtorEq] at hv <;> subst hv
  · exact ⟨vals (unwindIndents p (-1)), by rw [ha.2.2]; simp [vals, toks, scanDocumentStart, L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_tokens, ScannerState.emit]⟩
  · exact ⟨_, by simp [vals, toks, L4YAML.Proofs.IndentReplay.scanDocumentEnd_tokens p s' ha]; rfl⟩
  · exact ⟨_, ha ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceStart_vals _⟩
  · exact ⟨_, ha ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingStart_vals _⟩
  · exact ⟨_, L4YAML.Proofs.BlockBalance.scanFlowEntry_vals _ _ ha⟩
  · exact ⟨_, by rw [vals, L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ ha.2]
                 exact L4YAML.Proofs.DirectiveRuns.vals_emit _ _⟩
  · exact ⟨_, by rw [vals, L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ ha.2]
                 exact L4YAML.Proofs.DirectiveRuns.vals_emit _ _⟩
  · exact ⟨_, L4YAML.Proofs.DirectiveRuns.scanValue_vals _ _ ha.2⟩

/-- What pays a leaf. -/
inductive Payment where
  /-- `owed_indent`: `indentReplay_of_prefix` (item 878). -/
  | indentReplay
  /-- `owed_flow`: `flowReplay_of_prefix` (item 877). -/
  | flowReplay
  /-- No node is pending behind the arm's last token: `not_pending_of_last` on the arm's token lemma. -/
  | notPending
  | «open»
deriving DecidableEq, Repr

/-- The payment of each leaf.  `leaf_of_paid` holds it to the build. -/
def payment : Field → Arm → Payment
  | .indents, _ => .indentReplay
  | .flow, _ => .flowReplay
  | .here, _ => .open
  | .start, a => if a.last.isSome then .notPending else .open

/-- **Every leaf marked paid is proved.** -/
lemma leaf_of_paid (f : Field) (a : Arm) (hp : payment f a ≠ .open) : Leaf f a := by
  intro i s s' p c _ path _ h _ ha
  have path' : ScanPrefix i s' := .step path h
  cases f with
  | indents => exact owed_indent path'
  | flow => exact owed_flow path'
  | here => exact absurd rfl hp
  | start =>
    cases hl : a.last with
    | none => exact absurd (by simp [payment, hl]) hp
    | some v =>
      obtain ⟨l, hv⟩ := arm_last ha hl
      refine fun hpend => absurd hpend (not_pending_of_last hv ?_ ?_ ?_) <;>
        cases a <;> simp only [Arm.last, Option.some.injEq, reduceCtorEq] at hl <;> subst hl <;> rfl

/-- **The split over the open leaves only.** -/
lemma owedStepFree_of_open (L : ∀ f a, payment f a = .open → Leaf f a) : OwedStepFree :=
  owedStepFree_of_leaves fun f a =>
    if h : payment f a = .open then L f a h else leaf_of_paid f a h

/-! ## The arm a step takes, decided (the sweeps' twin of `Arm.At`; not proved against it) -/

def armOf (s : ScannerState) : Option Arm :=
  match scanNextToken s, scanNextToken_preprocess s with
  | .ok (some _), .ok (some (p, c)) =>
    match scanNextToken_dispatchStructural p c with
    | .ok (some _) =>
      some (if atDocumentStart p then .docStart else if atDocumentEnd p then .docEnd else .directive)
    | _ =>
      match scanNextToken_dispatchFlowIndicators (adOf p) c with
      | .ok (some _) =>
        some (if c == '[' then .seqStart else if c == ']' then .seqEnd else if c == '{' then .mapStart
          else if c == '}' then .mapEnd else .flowEntry)
      | _ =>
        match scanNextToken_dispatchBlockIndicators (adOf p) c with
        | .ok (some _) => some (if c == '-' then .blockEntry else if c == '?' then .key else .value)
        | _ =>
          some (if c == '&' then .anchor else if c == '*' then .alias else if c == '!' then .tag
            else if c == '|' || c == '>' then .blockScalar else if c == '"' then .doubleQuoted
            else if c == '\'' then .singleQuoted else .plain)
  | _, _ => none

/-! ## REFUTED: the cursor field behind the directive arm -/

/-- Outside flow, with no property in front of the cursor, a park that is none of `parkOf`'s named
ones has the head `Nope`: no cursor relation. -/
lemma not_cursor_of_other {i : String} {s : ScannerState} (hf : s.flowLevel = 0)
    (hp : propsOf s = []) (hk : parkOf s = .other) : ¬ Cursor i s := by
  rintro ⟨fin, ev, h, -⟩
  cases h with
  | mk s₁ s₂ s₃ e₁ e₂ h₁ h₂ =>
    simp [Head, hf, BlockHead, hp, hk, Node, Nope] at h₁

def dirIn : String := "%YAML 1.2\n---\na"
def dirState : ScannerState := match scanNextToken (scanSeed dirIn) with
  | .ok (some s) => s
  | _ => scanSeed dirIn

lemma dir_prefix : ScanPrefix dirIn dirState := by
  unfold dirState
  split
  · exact .step .seed ‹_›
  · exact .seed

/-- **The cursor leaf of the directive arm is refuted, and the premise-free step with it, for a member
with a directive.**  Behind `%YAML 1.2` the tokens end in the directive, not in a placeholder, so
`parkOf` reads `.other`.  That the input has a trace and that the seed has `Owed` are the sweep's
readings (`scansweep --owed-prop-at`), not proved here. -/
lemma owed_fails_behind_directive : ScanPrefix dirIn dirState ∧ armOf (scanSeed dirIn) = some .directive ∧
    ¬ Owed dirIn dirState :=
  ⟨dir_prefix, by native_decide,
    fun h => not_cursor_of_other (by native_decide) (by native_decide) (by native_decide) h.here⟩

/-! ## REFUTED: the cursor field behind `? node` in a flow sequence (item 888) -/

/-- No separation starts at a `:` off column 0. -/
lemma sep_at_colon {n : Nat} {c : YamlContext} {a b : SurfPos} (hc : a.chars.head? = some ':')
    (h0 : a.col ≠ 0) (h : GOpt (SSeparate n c) a b) : b = a := by
  have inl : ∀ {b}, ¬ SSeparateInLine a b := by
    intro b h
    cases h
    · rename_i h; cases h; rename_i h _; cases h <;> simp at hc
    · exact h0 rfl
  have lines : ∀ {b}, ¬ SSeparateLines n a b := by
    intro b h
    cases h
    · rename_i h _
      cases h
      · rename_i h _
        cases h
        · rename_i h _ _; exact inl h
        · rename_i h; cases h
          · rename_i h; cases h <;> simp at hc
          · simp at hc
      · exact h0 rfl
    · rename_i h; exact inl h
  cases h
  · rfl
  · rename_i h; cases c <;> first | exact absurd h lines | exact absurd h inl

/-- A flow sequence's tail does not start at a `:` off column 0. -/
lemma not_flowTail_at_colon {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event}
    (hc : a.chars.head? = some ':') (h0 : a.col ≠ 0) : ¬ FlowTail n c true a b e := by
  intro h
  cases h; rename_i h h'
  cases sep_at_colon hc h0 h.1
  cases h'
  · rename_i h; cases h.1; simp at hc
  · rename_i h; cases h; rename_i h _; cases h.1; simp at hc

/-- Behind a finished node of a flow sequence with no simple key saved, no cursor relation reads on
from a `:` off column 0: the entry's `:` asks for the saved key, and the tail starts at `,` or `]`. -/
lemma not_flowInner_at_colon {n : Nat} {c : YamlContext} {i : String} {s : ScannerState}
    {a b : SurfPos} {e : List Event} (hr : ((realToks s).head?.map (·.val)).any finished = true)
    (hk : keyOk s = false) (hc : a.chars.head? = some ':') (h0 : a.col ≠ 0) :
    ¬ FlowInner n c i s [true] a b e := by
  intro h
  obtain ⟨v, hr, hv⟩ : ∃ v, (realToks s).head?.map (·.val) = some v ∧ finished v = true := by
    cases h' : (realToks s).head?.map (·.val) with
    | none => simp [h'] at hr
    | some v => exact ⟨v, rfl, by simpa [h'] using hr⟩
  have hE : (FlowEntry n c i s true).1 = OptT (Guard (keyOk s = true) (TSeq (Lift (RSeq (GOpt SSeparateInLine) (GLit ':')))
      (OptT (TSeq (if jsonLast i s then OSep n c else Lift (SSeparate n c)) (TFlowNode n c))))) ∧
      (FlowEntry n c i s true).2 = Nope := by
    cases v <;> simp [finished] at hv <;> simp [FlowEntry, hr, finished]
  cases h; rename_i h _
  cases h
  · rename_i h; cases h; rename_i h h'
    rw [hE.1] at h
    cases h
    · rename_i h; cases h.1; exact not_flowTail_at_colon hc h0 h'
    · rename_i h; have := h.1; simp [hk] at this
  · rename_i h; rw [hE.2] at h; exact h

/-- In a flow sequence, behind a finished node with no simple key saved and a `:` next off column 0:
no cursor relation. -/
lemma not_cursor_behind_flow_key {i : String} {s : ScannerState} (hf : s.flowLevel ≠ 0)
    (hst : s.flowStack.toList.reverse = [true]) (hr : ((realToks s).head?.map (·.val)).any finished = true)
    (hk : keyOk s = false) (hc : (surf i s).chars.head? = some ':')
    (h0 : (surf i s).col ≠ 0) : ¬ Cursor i s := by
  rintro ⟨fin, ev, h, -⟩
  cases h; rename_i h _
  simp only [Head, hf, ↓reduceIte, FlowHead, hst] at h
  cases h <;> (rename_i h; cases h; rename_i h _; exact not_flowInner_at_colon hr hk hc h0 h)

def flowIn : String := "[? a: b]"
/-- The state `k` steps on, or the last one reached. -/
def stepN : Nat → ScannerState → ScannerState
  | 0, s => s
  | k + 1, s => match scanNextToken s with
    | .ok (some s') => stepN k s'
    | _ => s
lemma stepN_prefix {i : String} : ∀ (k : Nat) {s : ScannerState}, ScanPrefix i s → ScanPrefix i (stepN k s)
  | 0, _, h => h
  | k + 1, s, h => by
    unfold stepN
    split
    · exact stepN_prefix k (.step h ‹_›)
    · exact h
def flowState : ScannerState := stepN 3 (scanSeed flowIn)

/-- **The cursor leaf of the plain arm is refuted for a member with `? node` in a flow sequence.**
Behind `[? a` no simple key is saved (item 871), and `FlowEntry` asks for one at the `:`.  That the
input has a trace and that the state before has `Owed` are the sweep's readings. -/
lemma owed_fails_behind_flow_key : ScanPrefix flowIn flowState ∧
    armOf (stepN 2 (scanSeed flowIn)) = some .plain ∧ ¬ Owed flowIn flowState :=
  ⟨stepN_prefix 3 .seed, by native_decide, fun h => not_cursor_behind_flow_key (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) h.here⟩
/-! ## The count, off this build -/

def paidAt (f : Field) : Nat := (Arm.all.filter fun a => payment f a != .open).length

def paidBy (a : Arm) : Nat := (Field.all.filter fun f => payment f a != .open).length

/-- The leaves refuted as stated, each with its lemma: `owed_fails_behind_directive`.  A refuted leaf is
not paid; it stays a hypothesis of `owedStepFree_of_open`, which is then no route to the step. -/
def refuted : List (Field × Arm) := [(.here, .directive), (.here, .plain)]

/-- Cursor leaves the sweep's twin reads false and no lemma refutes: behind `? node` in a flow sequence
with the `:` next (`[? a: b]`), by the arm that ends the node (`scansweep --owed-arms-at`).  Counted open. -/
def twinFalse : List (Field × Arm) :=
  [(.here, .seqEnd), (.here, .mapEnd), (.here, .alias), (.here, .doubleQuoted), (.here, .singleQuoted)]

def short (f : Std.Format) : String := ((toString f).splitOn ".").getLastD ""

/-- Leaves, paid, refuted, open; then paid per field of 18; then paid per arm of 4, in dispatch order. -/
def leafCount : String :=
  let total := Field.all.length * Arm.all.length
  let paid := (Field.all.map paidAt).sum
  let ref := (refuted.filter fun (f, a) => payment f a == .open).length
  s!"leaves={total} paid={paid} refuted={ref} open={total - paid - ref} (twin-false={twinFalse.length}) | " ++
    " ".intercalate (Field.all.map fun f => s!"{short (repr f)}={paidAt f}/{Arm.all.length}") ++ " | " ++
    " ".intercalate (Arm.all.map fun a => s!"{short (repr a)}={paidBy a}/{Field.all.length}")

/-- The count: `leaf_of_paid` proves every leaf `payment` marks paid, and `owedStepFree_of_open` takes
the rest as hypotheses, so a leaf moves from open to paid here only with its proof.  The premise-free
step is false as it stands: one of the 28 unpaid leaves is refuted. -/
def expectedLeaves : String :=
  "leaves=72 paid=44 refuted=2 open=26 (twin-false=5) | indents=18/18 flow=18/18 here=0/18 start=8/18 | docStart=3/4 docEnd=3/4 " ++
  "directive=2/4 seqStart=3/4 seqEnd=2/4 mapStart=3/4 mapEnd=2/4 flowEntry=3/4 blockEntry=3/4 key=3/4 " ++
  "value=3/4 anchor=2/4 alias=2/4 tag=2/4 blockScalar=2/4 doubleQuoted=2/4 singleQuoted=2/4 plain=2/4"

#guard leafCount == expectedLeaves

end L4YAML.Tests.Guards.OwedStepSplit
