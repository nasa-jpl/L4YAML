module

public import Tests.AdversarialInstantiation.KeySlot
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public meta import Tests.AdversarialInstantiation.KeySlot
public meta import L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-!
# Item 919: the form of `KeySlot` a step carries, by its text

`KeySlot` is the conclusion along a scan.  A step does not keep it from an arbitrary state; what a step keeps is
`Kept`, through `Ready` behind preprocessing.  A search over populations and hand-built states, not a proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P919
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Proofs.StepFacts
open L4YAML.Proofs.ScalarWalkColFloor (LiveKeyTop KeyFollower)
open L4YAML.Proofs.ScannerPlainScalarValid (AllKeysPlaceholderInv)
open L4YAML.Proofs.KeySlot (Past SlotOf KeySlot Filled Kept Ready)
open Tests.AdversarialInstantiation.P915 (walk worse)

instance (s : ScannerState) (k : SimpleKeyState) : Decidable (Filled s k) := by unfold Filled; infer_instance
instance (s : ScannerState) : Decidable (Kept s) := by unfold Kept; infer_instance
instance (s : ScannerState) : Decidable (Ready s) := by unfold Ready; infer_instance
instance {α : Type} (o : Option α) (P : α → Prop) [DecidablePred P] : Decidable (∃ t, o = some t ∧ P t) :=
  match o with
  | none => isFalse (by simp)
  | some a => decidable_of_iff (P a) (by simp)
instance (s : ScannerState) : Decidable (KeyFollower s) := by unfold KeyFollower; infer_instance
instance (s : ScannerState) : Decidable (LiveKeyTop s) := by unfold LiveKeyTop; infer_instance
instance (s : ScannerState) : Decidable (AllKeysPlaceholderInv s) := by
  unfold AllKeysPlaceholderInv L4YAML.Proofs.ScannerPlainScalarValid.SimpleKeyPlaceholderInv
    L4YAML.Proofs.ScannerPlainScalarValid.SimpleKeyStackPlaceholderInv
    L4YAML.Proofs.ScannerPlainScalarValid.SimpleKeyTokenDisjoint
    L4YAML.Proofs.ScannerPlainScalarValid.SimpleKeyStackOrdering
  infer_instance

/-- the facts of `ScanBundle` the step lemmas read: the slots in bounds and apart, the stack as deep as the flow -/
def Side (s : ScannerState) : Prop := AllKeysPlaceholderInv s ∧ LiveKeyTop s
instance (s : ScannerState) : Decidable (Side s) := by unfold Side; infer_instance

/-- (states, `Kept` fails, `Kept` holds and `KeySlot` fails, `Side` fails, preprocessed states, `Ready` fails there,
seeds where `Kept` fails) -/
def kept (rs : List String) : List Nat := Id.run do
  let mut c : Array Nat := Array.replicate 7 0
  for i in rs do
    let ss := (walk i).1
    if !(ss.head?.map fun s => decide (Kept s)).getD false then c := c.modify 6 (· + 1)
    for s in ss do
      c := c.modify 0 (· + 1)
      let h := decide (Kept s)
      if !h then c := c.modify 1 (· + 1)
      if h && !decide (KeySlot s) then c := c.modify 2 (· + 1)
      if !decide (Side s) then c := c.modify 3 (· + 1)
      match scanNextToken_preprocess s with
      | .ok (some (p, _)) =>
        c := c.modify 4 (· + 1)
        if !decide (Ready p) then c := c.modify 5 (· + 1)
      | _ => pure ()
  return c.toList

/-- hand-built: `P915.worse`'s seven; no key allowed; a key allowed; an explicit key's line set; the saved key's
last token dropped; the cursor one column right; a key saved at the cursor and no
key allowed behind it -/
def built (s : ScannerState) : List ScannerState :=
  worse s ++ [{ s with simpleKeyAllowed := false }, { s with simpleKeyAllowed := true },
    { s with explicitKeyLine := some s.line }, { s with tokens := s.tokens.pop },
    { s with col := s.col + 1, offset := s.offset + 1 },
    { saveSimpleKey { s with simpleKeyAllowed := true, explicitKeyLine := none } with simpleKeyAllowed := false }]

/-- per perturbation of every state: (`KeySlot` holds and the step loses it; `Kept` holds; `Kept` holds and the step
loses it; `Kept` and `Side` hold; they hold and the step loses `Kept`; they hold and `Ready` fails behind
preprocessing; `Ready` holds behind preprocessing; it holds and the step loses `Kept`; `Kept` holds and `Ready`
fails behind preprocessing) -/
def steps (rs : List String) : List (List Nat) := (List.range 13).map fun n => Id.run do
  let mut c : Array Nat := Array.replicate 9 0
  for i in rs do
    for s in (walk i).1 do
      match (built s)[n]? with
      | none => pure ()
      | some b =>
        let h := decide (Kept b)
        let hs := h && decide (Side b)
        let after := match scanNextToken b with | .ok (some t) => some t | _ => none
        let lost := (after.map fun t => !decide (Kept t)).getD false
        if decide (KeySlot b) && (after.map fun t => !decide (KeySlot t)).getD false then c := c.modify 0 (· + 1)
        if h then c := c.modify 1 (· + 1)
        if h && lost then c := c.modify 2 (· + 1)
        if hs then c := c.modify 3 (· + 1)
        if hs && lost then c := c.modify 4 (· + 1)
        match scanNextToken_preprocess b with
        | .ok (some (p, _)) =>
          let r := decide (Ready p)
          if hs && !r then c := c.modify 5 (· + 1)
          if r then c := c.modify 6 (· + 1)
          if r && lost then c := c.modify 7 (· + 1)
          if h && !r then c := c.modify 8 (· + 1)
        | _ => pure ()
  return c.toList

/-- the first input and state where a step from a hand-built state with `Kept` and `Side` loses `Kept` -/
def firstLost (rs : List String) : Option (String × Nat × Nat) := Id.run do
  for i in rs do
    for (s, j) in (walk i).1.zipIdx do
      for (b, n) in (built s).zipIdx do
        if decide (Kept b) && decide (Side b) then
          match scanNextToken b with
          | .ok (some t) => if !decide (Kept t) then return some (i, j, n)
          | _ => pure ()
  return none

/-- `KeySlot s ∧ LiveKeyTop s → ColonAtIndent t` at a step `s` to `t`, by its text: per state and per perturbation,
(steps that push a `:` outside flow, those with both hypotheses, those where the conclusion fails with them,
those where it fails with `KeySlot` alone, those with `Kept` and `LiveKeyTop`, those where it fails with them) -/
def colons (rs : List String) (hand : Bool) : List Nat := Id.run do
  let mut c : Array Nat := Array.replicate 6 0
  for i in rs do
    for s in (walk i).1 do
      for b in (if hand then built s else [s]) do
        match scanNextToken b with
        | .ok (some t) =>
          if t.flowLevel == 0 && t.tokens.size != b.tokens.size && (t.tokens.back?.map (·.val == .value)).getD false then
            c := c.modify 0 (· + 1)
            let k := decide (KeySlot b)
            let h := k && decide (LiveKeyTop b)
            if h then c := c.modify 1 (· + 1)
            if h && !decide (ColonAtIndent t) then c := c.modify 2 (· + 1)
            if k && !decide (ColonAtIndent t) then c := c.modify 3 (· + 1)
            let h' := decide (Kept b) && decide (LiveKeyTop b)
            if h' then c := c.modify 4 (· + 1)
            if h' && !decide (ColonAtIndent t) then c := c.modify 5 (· + 1)
        | _ => pure ()
  return c.toList

/-- `KeySlot.BlockArm` by its text (`hand = false`: the states of the scans; `true`: hand-built states, which the
text does not speak of): (block-indicator steps behind a preprocessing, those with `Ready`, those where `Kept`
fails behind `Ready`, the `-`, the `?`, the `:` among the steps with `Ready`) -/
def arm (rs : List String) (hand : Bool) : List Nat := Id.run do
  let mut c : Array Nat := Array.replicate 6 0
  for i in rs do
    for s in (walk i).1 do
      for b in (if hand then built s else [s]) do
        match scanNextToken_preprocess b with
        | .ok (some (p, ch)) =>
          if p.directivesPresent == false then
            match scanNextToken_dispatchBlockIndicators (if p.allowDirectives then
              { p with allowDirectives := false, documentEverStarted := true } else p) ch with
            | .ok (some t) =>
              c := c.modify 0 (· + 1)
              if decide (Ready p) then
                c := c.modify 1 (· + 1)
                if !decide (Kept t) then c := c.modify 2 (· + 1)
                c := c.modify (if ch == '-' then 3 else if ch == '?' then 4 else 5) (· + 1)
            | _ => pure ()
        | _ => pure ()
  return c.toList

/-- Item 915's `KeySlot` along a scan, behind the open block-indicator arm: the library walk applied. -/
lemma keySlot_of_prefix (hB : L4YAML.Proofs.KeySlot.BlockArm) {input : String} {s : ScannerState}
    (path : L4YAML.Proofs.Serialization.TraceOf.StreamBridge.ScanPrefix input s) : KeySlot s :=
  (L4YAML.Proofs.KeySlot.kept_of_prefix hB path).keySlot

end Tests.AdversarialInstantiation.P919

/-! ## Item 921: the block-indicator arm's form, by its text

`Ready.block`: tokens pushed at the cursor, the first not a `.key` when the saved key stays, the cursor moving
past them, the stack as it was.  The `?` drops the saved key and pushes a `.key`; the `-` keeps the key. -/

namespace Tests.AdversarialInstantiation.P921
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.KeySlot (Past Kept Ready)
open Tests.AdversarialInstantiation.P915 (walk)
open Tests.AdversarialInstantiation.P919 (built)

deriving instance DecidableEq for SimpleKeyState, Positioned
instance (p q : YamlPos) : Decidable (Past p q) := by unfold Past; infer_instance

/-- the hypotheses of `Ready.block` at `p`, `s'`, the pushed tokens read off the two token arrays; the saved key's
clause is `v`: 0 the first text (refuted), 1 the repaired text, 2 the key's exception alone, 3 either -/
def hyps (v : Nat) (p s' : ScannerState) : Bool :=
  match s'.tokens.toList.drop p.tokens.size with
  | [] => false
  | u :: m =>
    let keep := s'.simpleKey = p.simpleKey ∧ u.val ≠ .key
    let one := keep ∧ (m = [] ∨ p.simpleKey.tokenIndex + 2 < p.tokens.size)
    let exc := s'.simpleKeyAllowed = true ∧ s'.inFlow = false
    decide (Ready p ∧ (p.simpleKey.possible = true → p.simpleKey.tokenIndex + 2 ≤ p.tokens.size) ∧
      s'.tokens.toList = p.tokens.toList ++ u :: m ∧ (∀ v ∈ u :: m, v.pos = p.currentPos) ∧
      Past p.currentPos s'.currentPos ∧
      (s'.simpleKey.possible = true → if v = 0 then keep else if v = 1 then one else if v = 2 then exc else one ∨ exc) ∧
      s'.simpleKeyStack = p.simpleKeyStack)

/-- the hypotheses of the final text of `Ready.block` at `p`, `s'`: the pushed tokens `m`, which may be none, at
the cursor; the cursor past them; a key still saved is one a key is allowed at, outside flow; the stack as it was -/
def fin (p s' : ScannerState) : Bool :=
  let m := s'.tokens.toList.drop p.tokens.size
  decide (Ready p ∧ s'.tokens.toList = p.tokens.toList ++ m ∧ (∀ v ∈ m, v.pos = p.currentPos) ∧
    Past p.currentPos s'.currentPos ∧ (s'.simpleKey.possible = true → s'.simpleKeyAllowed = true ∧ s'.inFlow = false) ∧
    s'.simpleKeyStack = p.simpleKeyStack)

/-- the states behind a preprocessing, of the scans or of the hand-built states -/
def pres (rs : List String) (hand : Bool) : List (ScannerState × Char) := rs.flatMap fun i =>
  (walk i).1.flatMap fun s => (if hand then built s else [s]).filterMap fun b =>
    match scanNextToken_preprocess b with | .ok (some pc) => some pc | _ => none

/-- per indicator (`-`, `?`, `:`): (block-indicator steps behind a preprocessing, those where the form's
hypotheses hold, those where they hold and `Kept` fails) -/
def form (v : Nat) (rs : List String) (hand : Bool) : List (Nat × Nat × Nat) := Id.run do
  let mut c : Array (Nat × Nat × Nat) := Array.replicate 3 (0, 0, 0)
  for (p, ch) in pres rs hand do
    if p.directivesPresent == false then
      match scanNextToken_dispatchBlockIndicators (if p.allowDirectives then
        { p with allowDirectives := false, documentEverStarted := true } else p) ch with
      | .ok (some t) =>
        let h := if v = 4 then fin p t else hyps v p t
        c := c.modify (if ch == '-' then 0 else if ch == '?' then 1 else 2) fun (x, y, z) =>
          (x + 1, y + h.toNat, z + (h && !decide (Kept t)).toNat)
      | _ => pure ()
  return c.toList

/-- states built behind `p`, not by the scanner: a `.key` pushed and the saved key dropped; a level and a `.key`
pushed, the key dropped; a `.key` pushed and the saved key kept; a level and a `-` pushed, the key kept; a `-`
pushed and the cursor left; a `-` pushed at the input's start; a `-` pushed and a key with no slot stacked; no token; no
token and a key allowed; a level and a `-` pushed, a key allowed -/
def made (p : ScannerState) : List ScannerState :=
  let tok (v : YamlToken) : Positioned YamlToken := ⟨p.currentPos, v, p.currentPos⟩
  let adv (q : ScannerState) : ScannerState := { q with col := q.col + 1, offset := q.offset + 1 }
  let far : SimpleKeyState := { possible := true, tokenIndex := p.tokens.size + 5, pos := p.currentPos }
  [adv { p with tokens := p.tokens.push (tok .key), simpleKey := { possible := false } },
   adv { p with tokens := (p.tokens.push (tok .blockMappingStart)).push (tok .key), simpleKey := { possible := false } },
   adv { p with tokens := p.tokens.push (tok .key) },
   adv { p with tokens := (p.tokens.push (tok .blockSequenceStart)).push (tok .blockEntry) },
   { p with tokens := p.tokens.push (tok .blockEntry) },
   adv { p with tokens := p.tokens.push ⟨⟨0, 0, 0⟩, .blockEntry, ⟨0, 0, 0⟩⟩ },
   adv { p with tokens := p.tokens.push (tok .blockEntry), simpleKeyStack := p.simpleKeyStack.push far },
   adv p, adv { p with simpleKeyAllowed := true },
   adv { p with tokens := (p.tokens.push (tok .blockSequenceStart)).push (tok .blockEntry), simpleKeyAllowed := true }]

/-- per built state: (the form's hypotheses hold, they hold and `Kept` fails, they fail and `Kept` fails) -/
def synth (v : Nat) (rs : List String) (hand : Bool) : List (Nat × Nat × Nat) := (List.range 10).map fun n => Id.run do
  let mut c : Nat × Nat × Nat := (0, 0, 0)
  for (p, _) in pres rs hand do
    match (made p)[n]? with
    | some t =>
      let h := if v = 4 then fin p t else hyps v p t
      let k := decide (Kept t)
      c := (c.1 + h.toNat, c.2.1 + (h && !k).toNat, c.2.2 + (!h && !k).toNat)
    | none => pure ()
  return c

/-- the `-` behind a saved key whose slot is empty: (such steps, two tokens pushed, the key still saved behind
them, a key allowed outside flow behind them, the repaired text's hypotheses hold) -/
def dash (rs : List String) : List Nat := Id.run do
  let mut c : Array Nat := Array.replicate 5 0
  for (p, ch) in pres rs false do
    if ch == '-' && p.directivesPresent == false && p.simpleKey.possible && p.simpleKey.tokenIndex + 2 == p.tokens.size then
      match scanNextToken_dispatchBlockIndicators (if p.allowDirectives then
        { p with allowDirectives := false, documentEverStarted := true } else p) ch with
      | .ok (some t) =>
        c := c.modify 0 (· + 1)
        if t.tokens.size == p.tokens.size + 2 then
          c := c.modify 1 (· + 1)
          if t.simpleKey.possible then c := c.modify 2 (· + 1)
          if t.simpleKeyAllowed && !t.inFlow then c := c.modify 3 (· + 1)
          if hyps 1 p t then c := c.modify 4 (· + 1)
      | _ => pure ()
  return c.toList

/-- the `:` arm's side facts: the saved key's slots right of every stacked key's, no stacked key outside flow -/
def Apart (p : ScannerState) : Prop :=
  (p.simpleKey.possible = true → ∀ k ∈ p.simpleKeyStack.toList, k.possible = true → k.tokenIndex + 1 < p.simpleKey.tokenIndex) ∧
    (p.inFlow = false → p.simpleKeyStack = #[])
instance (p : ScannerState) : Decidable (Apart p) := by unfold Apart; infer_instance

/-- states built behind `p` for the `:`: the saved key's second slot moved to the input's start and a stacked key behind it; the saved
key's first slot moved to the input's start and a stacked key behind it -/
def spoil (p : ScannerState) : List ScannerState :=
  let i := p.simpleKey.tokenIndex
  [{ p with tokens := p.tokens.setIfInBounds (i + 1) ⟨⟨0, 0, 0⟩, .placeholder, ⟨0, 0, 0⟩⟩,
            simpleKeyStack := p.simpleKeyStack.push { possible := true, tokenIndex := i - 1, pos := ⟨0, 0, 0⟩ } },
   { p with tokens := p.tokens.setIfInBounds i ⟨⟨0, 0, 0⟩, .placeholder, ⟨0, 0, 0⟩⟩,
            simpleKeyStack := p.simpleKeyStack.push { possible := true, tokenIndex := i - 2, pos := ⟨0, 0, 0⟩ } }]

/-- `Ready p → Apart p → scanValue p = .ok s' → Kept s'` at the states `w` builds from those behind a
preprocessing: (`scanValue` succeeds, `Ready`, `Ready` and `Apart`, `Kept` fails behind both, `Ready` without
`Apart`, `Kept` fails behind it) -/
def colon (rs : List String) (hand : Bool) (w : ScannerState → List ScannerState := fun p => [p]) : List Nat := Id.run do
  let mut c : Array Nat := Array.replicate 6 0
  for (p, _) in pres rs hand do
    for q in w p do
      match scanValue q with
      | .ok t =>
        c := c.modify 0 (· + 1)
        if decide (Ready q) then
          c := c.modify 1 (· + 1)
          let k := decide (Kept t)
          if decide (Apart q) then
            c := c.modify 2 (· + 1)
            if !k then c := c.modify 3 (· + 1)
          else
            c := c.modify 4 (· + 1)
            if !k then c := c.modify 5 (· + 1)
      | _ => pure ()
  return c.toList

/-- `Apart` behind the preprocessing of a scan state: (states, `Apart` fails) -/
def apart (rs : List String) : Nat × Nat := (pres rs false).foldl (fun (a, b) (p, _) => (a + 1, b + (!decide (Apart p)).toNat)) (0, 0)

/-- the hypotheses of `colonAt_value` (the `:` step for `ColonAtIndent`) at `q`, clause `n` left out: 0 the saved
key's slot, 2 the top level at or left of the cursor, 3 a key saved on the line at the cursor or at or right of the
top level; 1 is the key's two slots in bounds, which the lemma does not take; 4 none left out -/
def colHyps (n : Nat) (q : ScannerState) : Bool :=
  decide ((n = 0 ∨ (q.simpleKey.possible = true → L4YAML.Proofs.KeySlot.SlotOf q q.simpleKey)) ∧
    (n = 1 ∨ (q.simpleKey.possible = true → q.simpleKey.tokenIndex + 2 ≤ q.tokens.size)) ∧
    (n = 2 ∨ q.currentIndent ≤ (q.col : Int)) ∧
    (n = 3 ∨ (q.simpleKey.possible = true → q.simpleKey.pos.line = q.line →
      q.simpleKey.pos = q.currentPos ∨ q.currentIndent ≤ (q.simpleKey.pos.col : Int))))

/-- a key saved at the cursor of `p` with its two slots past the tokens' end -/
def loose (p : ScannerState) : List ScannerState :=
  [{ p with simpleKey := { possible := true, tokenIndex := p.tokens.size + 3, pos := p.currentPos } }]

/-- `colonAt_value` by its text at the states `w` builds from those behind a preprocessing: (`scanValue` succeeds
outside flow, the four clauses hold, `ColonAtIndent` fails behind them, then per clause left out: it fails behind
the other three; the entry for clause 1 is the lemma's own text failing) -/
def colonAt (rs : List String) (hand : Bool) (w : ScannerState → List ScannerState := fun p => [p]) : List Nat := Id.run do
  let mut c : Array Nat := Array.replicate 7 0
  for (p, _) in pres rs hand do
    for q in w p do
      if q.flowLevel == 0 then
        match scanValue q with
        | .ok t =>
          c := c.modify 0 (· + 1)
          let bad := !decide (L4YAML.Proofs.StepFacts.ColonAtIndent t)
          if colHyps 4 q then
            c := c.modify 1 (· + 1)
            if bad then c := c.modify 2 (· + 1)
          for n in [0, 1, 2, 3] do
            if bad && colHyps n q then c := c.modify (3 + n) (· + 1)
        | _ => pure ()
  return c.toList

end Tests.AdversarialInstantiation.P921
