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
