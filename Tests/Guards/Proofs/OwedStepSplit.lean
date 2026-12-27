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
public import Tests.Guards.Proofs.OwedHere
public import Tests.Guards.Proofs.OwedHereFlow
public import Tests.Guards.Proofs.OwedHereDirective
public import L4YAML.Proofs.Scanner.FlowReplay
public import L4YAML.Proofs.Scanner.IndentReplay

/-!
# The step of `Owed` without `SideContentRest`, SPLIT into leaves (item 885)

`OwedStepFree` is item 868's `OwedStep` less its `SideContentRest` premise.  It is split by `Owed`'s
four fields against the 18 arms of `scanNextToken` that return a state: `Leaf f a` is one field at one
arm.  A leaf is a `Prop`, stated and not proved; `owedStepFree_of_open` proves the step from the leaves
`payment` leaves open, so the count of leaves and of paid leaves is read off this build
(`expectedLeaves`).  No `sorry`: an open leaf is a hypothesis of the split, never a declaration.

Item 888 restated `Owed` at the two places it was refuted; `cursor_fails_behind_wrong_key` shows the
restated cursor still false at a non-member's state.

Item 894 paid the pending start at a directive.  The other nine open `start` leaves need the scanner's exact
column: `ScannerSurfCorr` gives `ColAt`, which on the first line behind a byte-order mark holds of two columns,
while `rewind` recomputes one from the input.  The two at a closing bracket also need the `here` leaves
(`fromHere`).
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

/-! ### The pending start at a directive (item 894) -/

/-- The last real token ends no node and is no property. -/
def LastPlain (s : ScannerState) : Prop := ∃ l v m, vals s = l ++ v :: m ∧
  (∀ t ∈ m, (t != .placeholder && t != .blockEnd) = false) ∧ (v != .placeholder && v != .blockEnd) = true ∧
  finished v = false ∧ v.isNodeProperty = false

/-- No node is pending behind it. -/
lemma LastPlain.not_pending {s : ScannerState} (h : LastPlain s) : ¬ Pending s := by
  obtain ⟨l, v, m, hv, hm, hr, hf, hp⟩ := h
  obtain ⟨l', r, ht, -, hr'⟩ := List.map_eq_append_iff.1 hv
  obtain ⟨t, r, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr'
  have h0 : r.reverse.filter isReal = [] := List.filter_eq_nil_iff.2 fun x hx => by
    simpa [isReal] using hm x.val (List.mem_map_of_mem (List.mem_reverse.1 hx))
  have h : realToks s = t :: l'.reverse.filter isReal := by simp [realToks, ht, isReal, hr, h0]
  simp [Pending, target, h, hf, hp]

/-- Preprocessing appends only `.blockEnd`s and placeholders. -/
lemma LastPlain.preprocess {s p : ScannerState} {c : Char} (hs : LastPlain s)
    (h : scanNextToken_preprocess s = .ok (some (p, c))) : LastPlain p := by
  obtain ⟨l, v, m, hv, hm, hr⟩ := hs
  obtain ⟨E, P, he, hE, hP⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_preExt h
  refine ⟨l, v, m ++ E ++ P, by simp [he, hv], fun t ht => ?_, hr⟩
  simp only [List.mem_append] at ht
  rcases ht with (ht | ht) | ht
  · exact hm t ht
  · rw [hE t ht]; rfl
  · rcases hP with rfl | rfl
    · cases ht
    · simp at ht; subst ht; rfl

/-- A pushed last token that ends no node and is no property. -/
lemma LastPlain.of_last {s : ScannerState} {l : List YamlToken} {v : YamlToken} (hv : vals s = l ++ [v])
    (hr : (v != .placeholder && v != .blockEnd) = true) (hf : finished v = false) (hp : v.isNodeProperty = false) :
    LastPlain s := ⟨l, v, [], hv, by simp, hr, hf, hp⟩

/-- A directive leaves the tokens' last real one plain. -/
lemma LastPlain.directive {p s' : ScannerState} (hp : LastPlain p) (h : scanDirective p = .ok s') : LastPlain s' := by
  obtain ⟨l, v, m, hv, hm, hr⟩ := hp
  obtain ⟨hv', -⟩ := L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' h
  rcases hv' with h1 | ⟨t, h1, ht⟩
  · exact ⟨l, v, m, h1.trans hv, hm, hr⟩
  · have h2 : (t != .placeholder && t != .blockEnd) = true ∧ finished t = false ∧ t.isNodeProperty = false := by
      cases t <;> first | exact ⟨rfl, rfl, rfl⟩ | cases ht
    exact .of_last h1 h2.1 h2.2.1 h2.2.2

open L4YAML.Proofs.ScannerAllowDirectives in
/-- **While directives are allowed no node is pending**: the last real token is the stream's start, a `...` or a
directive. -/
lemma lastPlain_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) (had : s.allowDirectives = true) :
    LastPlain s := by
  induction path with
  | seed =>
    obtain ⟨t, ht, hv, -⟩ := L4YAML.Tests.Guards.PositionalStepProofs.seed_tokens i
    exact .of_last (l := []) (v := .streamStart) (by simp [vals, toks, ht, hv]) rfl rfl rfl
  | @step s t _ h ih =>
    obtain ⟨p, c, hpre, harm⟩ := step_arms h
    have ha := preprocess_preserves_allowDirectives _ _ _ hpre
    have h0 : (adOf p).allowDirectives = false := by unfold adOf; split <;> simp_all
    rcases harm with hs | hf | hb | ⟨-, hc⟩
    · rcases structural_elim hs with ⟨-, -, h1⟩ | h1 | h1
      · subst h1; exact absurd had (by simp [scanDocumentStart])
      · obtain ⟨l, hl⟩ := arm_last (a := .docEnd) (c := c) h1 rfl
        exact .of_last hl rfl rfl rfl
      · exact ((ih (ha ▸ scanDirective_allowDirectives h1)).preprocess hpre).directive h1
    · rw [dispatchFlowIndicators_preserves_allowDirectives hf, h0] at had; cases had
    · rw [dispatchBlockIndicators_preserves_allowDirectives hb, h0] at had; cases had
    · rw [dispatchContent_preserves_allowDirectives _ _ _ hc, h0] at had; cases had

open L4YAML.Proofs.ScannerAllowDirectives in
/-- **The `start` leaf at a directive.** -/
lemma start_directive : Leaf .start .directive := fun _ _ _ _ _ _ path _ _ hpre ha hpend =>
  absurd hpend (((lastPlain_of_prefix path
    (preprocess_preserves_allowDirectives _ _ _ hpre ▸
      scanDirective_allowDirectives ha)).preprocess hpre).directive ha).not_pending

/-- What pays a leaf. -/
inductive Payment where
  /-- `owed_indent`: `indentReplay_of_prefix` (item 878). -/
  | indentReplay
  /-- `owed_flow`: `flowReplay_of_prefix` (item 877). -/
  | flowReplay
  /-- No node is pending behind the arm's last token: `not_pending_of_last` on the arm's token lemma. -/
  | notPending
  /-- No node is pending while directives are allowed: `start_directive` (item 894). -/
  | directive
  /-- `cursor_marker`: a marker at a line start of a member is read as one (item 895). -/
  | marker
  /-- `cursor_flowEntry`: no flow node is empty, so the entry in front of a `,` is at its end (item 895). -/
  | comma
  /-- `cursor_directive`: where a directive may stand the park reads a directive document at the `%` (item 952). -/
  | directiveLine
  | «open»
deriving DecidableEq, Repr

/-- The payment of each leaf.  `leaf_of_paid` holds it to the build. -/
def payment : Field → Arm → Payment
  | .indents, _ => .indentReplay
  | .flow, _ => .flowReplay
  | .here, .docStart | .here, .docEnd => .marker
  | .here, .flowEntry => .comma
  | .here, .directive => .directiveLine
  | .here, _ => .open
  | .start, .directive => .directive
  | .start, a => if a.last.isSome then .notPending else .open

/-- The open leaves the item 894 reading finds no proof for from their own premises: behind a closing bracket the
pending node's start is the state in front of its opener, and no field of `Owed` at the step's state speaks of
it.  They are to come from the `here` leaves by induction on `ScanPrefix`.  Read, not proved. -/
def fromHere : List (Field × Arm) := [(.start, .seqEnd), (.start, .mapEnd)]
#guard fromHere.all fun (f, a) => payment f a == .open

/-- **Every leaf marked paid is proved.** -/
lemma leaf_of_paid (f : Field) (a : Arm) (hp : payment f a ≠ .open) : Leaf f a := by
  intro i s s' p c m path hO h hpre ha
  have path' : ScanPrefix i s' := .step path h
  cases f with
  | indents => exact owed_indent path'
  | flow => exact owed_flow path'
  | here =>
    cases a <;> first
      | exact absurd rfl hp
      | exact OwedHere.cursor_marker m path h hpre ha.1 (.inl ha.2)
      | (obtain ⟨hat, hnf⟩ := OwedHere.docEnd_boundary h hpre ha
         exact OwedHere.cursor_marker m path h hpre hnf (.inr ⟨hat, ha⟩))
      | exact OwedHere.cursor_flowEntry path hO h hpre ha
      | exact OwedHere.cursor_directive m path hO.here h hpre ha
  | start =>
    cases hl : a.last with
    | none =>
      by_cases hd : a = .directive
      · subst hd; exact start_directive i s s' p c m path hO h hpre ha
      · exact absurd (by cases a <;> first | rfl | exact absurd rfl hd | cases hl) hp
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

/-! ## The repaired cursor field still discriminates (item 888) -/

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

/-- Behind a finished node of a flow sequence with no `?` open and no simple key saved, no cursor relation reads on
from a `:` off column 0: the entry's `:` asks for the saved key, and the tail starts at `,` or `]`. -/
lemma not_flowInner_at_colon {n : Nat} {c : YamlContext} {i : String} {s : ScannerState}
    {a b : SurfPos} {e : List Event} (hr : ((realToks s).head?.map (·.val)).any finished = true)
    (hx : flowExplicitOpen i s = false) (hk : keyOk s = false) (hc : a.chars.head? = some ':') (h0 : a.col ≠ 0) :
    ¬ FlowInner n c i s [true] a b e := by
  intro h
  obtain ⟨v, hr, hv⟩ : ∃ v, (realToks s).head?.map (·.val) = some v ∧ finished v = true := by
    cases h' : (realToks s).head?.map (·.val) with
    | none => simp [h'] at hr
    | some v => exact ⟨v, rfl, by simpa [h'] using hr⟩
  have hE : (FlowEntry n c i s true).1 = TSeq (if (charBefore i s.offset).any fun c => c == ' ' || c == '\t' then
        OptT (Lift (RSeq SCNbCommentText (RSeq SBComment (GStar SLComment)))) else Here)
      (OptT (Guard (keyOk s = true) (TSeq (Lift (RSeq (GOpt SSeparateInLine) (GLit ':')))
      (OptT (TSeq (if jsonLast i s then OSep n c else Lift (SSeparate n c)) (TFlowNode n c)))))) ∧
      (FlowEntry n c i s true).2 = Nope := by
    cases v <;> simp [finished] at hv <;> simp [FlowEntry, hr, finished, hx]
  cases h; rename_i h _
  cases h
  · rename_i h; cases h; rename_i h h'
    rw [hE.1] at h
    cases h; rename_i hl h
    obtain rfl : _ = a := by
      split at hl
      · cases hl with
        | left _ _ _ hl => exact hl.1
        | right _ _ _ hl => obtain ⟨⟨x, hx, -⟩, -⟩ := hl; cases hx; simp at hc
      · exact hl.1
    cases h
    · rename_i h; cases h.1; exact not_flowTail_at_colon hc h0 h'
    · rename_i h; have := h.1; simp [hk] at this
  · rename_i h; rw [hE.2] at h; exact h

/-- In a flow sequence, behind a finished node with no `?` open, no simple key saved and a `:` next off column 0:
no cursor relation. -/
lemma not_cursor_behind_flow_key {i : String} {s : ScannerState} (hf : s.flowLevel ≠ 0)
    (hst : s.flowStack.toList.reverse = [true]) (hr : ((realToks s).head?.map (·.val)).any finished = true)
    (hx : flowExplicitOpen i s = false) (hk : keyOk s = false) (hc : (surf i s).chars.head? = some ':')
    (h0 : (surf i s).col ≠ 0) : ¬ Cursor i s := by
  rintro ⟨fin, ev, h, -⟩
  cases h; rename_i h _
  simp only [OwedStatement.Head, hf, ↓reduceIte, FlowHead, hst] at h
  cases h <;> (rename_i h; cases h; rename_i h _; exact not_flowInner_at_colon hr hx hk hc h0 h)

/-- A non-member: an implicit key of a flow sequence on two lines. -/
def wrongIn : String := "[\"a\n b\": c]"
/-- A member with `? node` in a flow sequence. -/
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
/-- **The repaired cursor field is false at a non-member's state.**  Behind the two-line `"a⏎ b"` of
`["a⏎ b": c]` no key is saved on the cursor's line and no `?` is open: no cursor relation, as before
the repair.  At the same place behind `[? a` (`flowIn`) the `?` is open, which is all that differs. -/
lemma cursor_fails_behind_wrong_key : ScanPrefix wrongIn (stepN 2 (scanSeed wrongIn)) ∧
    ¬ Cursor wrongIn (stepN 2 (scanSeed wrongIn)) ∧
    flowExplicitOpen flowIn (stepN 3 (scanSeed flowIn)) = true :=
  ⟨stepN_prefix 2 .seed, not_cursor_behind_flow_key (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide), by native_decide⟩

/-! ## The count, off this build -/

def paidAt (f : Field) : Nat := (Arm.all.filter fun a => payment f a != .open).length

def paidBy (a : Arm) : Nat := (Field.all.filter fun f => payment f a != .open).length

/-- The leaves refuted as stated, each with its lemma.  None since item 888 restated `parkOf` behind a
directive and `FlowEntry` behind a flow `?` (item 885 held one, item 888 proved a second before the repair). -/
def refuted : List (Field × Arm) := []

/-- Cursor leaves a sweep's twin reads false at a member and no lemma refutes.  Hand-written, not computed:
item 941's wider sweep found three (`P941.lostProp`, `lostTag`, `lostPlain`); item 943 restated `Node` at the
document's end and `FlowEntry` behind a finished node, and the rows read none.  Counted open. -/
def twinFalse : List (Field × Arm) := []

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
step is neither proved nor refuted: no unpaid leaf is refuted by a lemma, and the twin reads none false on its rows.
Item 895 moved `here` 0 → 3: the cursor behind `---` and `...` is `cursor_marker`, behind `,` `cursor_flowEntry`.
Item 952 moved it 3 → 4: the cursor behind a directive is `cursor_directive`. -/
def expectedLeaves : String :=
  "leaves=72 paid=49 refuted=0 open=23 (twin-false=0) | indents=18/18 flow=18/18 here=4/18 start=9/18 | docStart=4/4 docEnd=4/4 " ++
  "directive=4/4 seqStart=3/4 seqEnd=2/4 mapStart=3/4 mapEnd=2/4 flowEntry=4/4 blockEntry=3/4 key=3/4 " ++
  "value=3/4 anchor=2/4 alias=2/4 tag=2/4 blockScalar=2/4 doubleQuoted=2/4 singleQuoted=2/4 plain=2/4"

#guard leafCount == expectedLeaves

end L4YAML.Tests.Guards.OwedStepSplit
