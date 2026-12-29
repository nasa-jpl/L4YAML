module

public import Tests.AdversarialInstantiation.OwedSideCollect
public meta import Tests.AdversarialInstantiation.OwedSideCollect

/-! Item 1023, the pricing step: the pieces of `KeySavedE` and `KeyStop` at a `plain` step, stated on the states of
the step and read at every step of `P930.steps`; a reader of one-line plain keys whose every reading is a grammar
derivation (`PlainPieceTie.lean`); the facts of the plain step inside flow.  Nothing is proved here. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1023R
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1021R (at_ sel structB lineB endB qSavedB)
open Tests.AdversarialInstantiation

/-! ## The statements, on the states of a step -/

/-- (b) no structural step at a `plain` step: what `step_arms` proves and `step_arm` drops -/
def NoStructPlain (s s' : ScannerState) : Prop := ∀ p c, scanNextToken s = .ok (some s') →
  scanNextToken_preprocess s = .ok (some (p, c)) → Arm.plain.At p c s' → scanNextToken_dispatchStructural p c = .ok none
/-- the `plain` step keeps the saved key: whether one is possible, and where -/
def KeptPlain (s s' : ScannerState) : Prop := ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
  Arm.plain.At p c s' → s'.simpleKey.possible = p.simpleKey.possible ∧ s'.simpleKey.pos = p.simpleKey.pos
/-- item 1026's `Across`, at the `plain` step alone -/
def AcrossPlain (s s' : ScannerState) : Prop := ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
  Arm.plain.At p c s' → p.simpleKeyAllowed = true → p.inFlow = false →
  s'.simpleKey.possible = true → s'.simpleKey.pos = p.simpleKey.pos
/-- the key saved at the preprocessed state is still possible behind the `plain` step -/
def PossiblePlain (s s' : ScannerState) : Prop := ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
  Arm.plain.At p c s' → p.simpleKeyAllowed = true → p.inFlow = false → s'.simpleKey.possible = true
/-- the preprocessed column is the content character's -/
def ColPlain (i : String) (s s' : ScannerState) : Prop := ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
  Arm.plain.At p c s' → p.col = (skipSep (surf i s)).col
/-- a key is allowed at the preprocessed state of the `plain` step (item 1026 takes it as a hypothesis) -/
def AllowedPlain (s s' : ScannerState) : Prop := ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
  Arm.plain.At p c s' → p.simpleKeyAllowed = true
/-- `e` is a suffix of `a` and the characters of `a` in front of it hold no flow indicator -/
def FlowStopL (a e : List Char) : Prop := e.length ≤ a.length ∧ a.drop (a.length - e.length) = e ∧
  ∀ ch ∈ a.take (a.length - e.length), isFlowIndicatorBool ch = false
instance (a e : List Char) : Decidable (FlowStopL a e) := by unfold FlowStopL; exact inferInstance
/-- inside flow: the `plain` step consumes no flow indicator -/
def FlowStop (i : String) (s s' : ScannerState) : Prop := FlowStopL (skipSep (surf i s)).chars (surf i s').chars
instance (i : String) (s s' : ScannerState) : Decidable (FlowStop i s s') := by unfold FlowStop; exact inferInstance

/-! ## The columns -/

def noneB (r : Except ScanError (Option ScannerState)) : Bool := match r with | .ok none => true | _ => false
/-- the step is the `plain` arm's: no dispatcher in front of the content one takes it, and the character is none of
the seven (`at_of_row`: with the step and the preprocessing this gives `Arm.plain.At p c s'`) -/
def plainAtB (p : ScannerState) (c : Char) : Bool :=
  decide (c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'') &&
  noneB (scanNextToken_dispatchStructural p c) && noneB (scanNextToken_dispatchFlowIndicators (adOf p) c) &&
  noneB (scanNextToken_dispatchBlockIndicators (adOf p) c)
def keptB (p s' : ScannerState) : Bool :=
  decide (s'.simpleKey.possible = p.simpleKey.possible ∧ s'.simpleKey.pos = p.simpleKey.pos)
def acrossB (p s' : ScannerState) : Bool := decide (s'.simpleKey.possible = true → s'.simpleKey.pos = p.simpleKey.pos)
def colB (i : String) (s p : ScannerState) : Bool := decide (p.col = (at_ i s).col)
/-- `KeySavedE`'s conclusion -/
def conclB (i : String) (s s' : ScannerState) : Bool :=
  decide (keyOk s' = true ∧ s'.simpleKey.pos.col = (at_ i s).col)
def flowStopB (i : String) (s s' : ScannerState) : Bool := decide (FlowStop i s s')
/-- a character `CP` excludes at the head of the text -/
def cpB (c : Char) : Bool := c != '\uFEFF' && c != '-' && c != '.' && c != '%' && c != '?' && c != ':'
def colonEndB (r : List Char) : Bool := r.head?.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'
/-- inside flow a `:` also ends a key in front of a flow indicator -/
def flowColonEndB (r : List Char) : Bool :=
  r.head?.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' || isFlowIndicatorBool c

/-! ## The reader of one-line plain keys -/

instance (k : YamlContext) (ch : Char) : Decidable (isNsPlainSafe k ch) := by
  cases k <;> unfold isNsPlainSafe <;> infer_instance
def blankB (c : Char) : Bool := c == ' ' || c == '\t'
/-- `ns-plain-first(k)`: the text behind it -/
def first (k : YamlContext) (cs : List Char) : Option (List Char) :=
  match cs with
  | [] => none
  | ch :: r => if isNsPlainSafe k ch ∧ ¬ isIndicatorProp ch then some r else
    match r with
    | [] => none
    | n :: _ => if (ch = '-' ∨ ch = ':' ∨ ch = '?') ∧ isNsPlainSafe k n then some r else none
/-- one in-line entry of a plain: the text behind it -/
def entry (k : YamlContext) (cs : List Char) : Option (List Char) :=
  match cs with
  | [] => none
  | ch :: r => if ch = '#' then some r else
    match cs.dropWhile blankB with
    | [] => none
    | x :: t => if isNsPlainSafe k x ∧ x ≠ ':' ∧ x ≠ '#' then some t else
      match t with
      | [] => none
      | n :: _ => if x = ':' ∧ isNsPlainSafe k n then some t else none
/-- every text a run of in-line entries from `cs` may stop at -/
def ends (k : YamlContext) : Nat → List Char → List (List Char)
  | 0, cs => [cs]
  | n + 1, cs => cs :: ((entry k cs).map (ends k n)).getD []
/-- the texts behind the `:` of every one-line plain key of context `k` read at `cs`, blanks allowed in front of
the `:`.  The search bound: one-line plain keys only (`yamlKey`); no quoted key, no flow collection, no alias, no
property in front, no key through `SSeparateInLine.startOfLine`. -/
def keyRests (k : YamlContext) (cs : List Char) : List (List Char) :=
  (((first k cs).map (ends k cs.length)).getD []).filterMap fun m =>
    match m.dropWhile blankB with
    | x :: r => if x = ':' then some r else none
    | [] => none
/-- a key ending at a `:` with a blank, a break or the end behind it -/
def keyE (cs : List Char) : Bool := (keyRests .blockKey cs).any colonEndB
/-- a key ending at any `:` -/
def keyAny (cs : List Char) : Bool := !(keyRests .blockKey cs).isEmpty
/-- inside flow: a key ending at a `:` with a blank, a break, the end or a flow indicator behind it -/
def keyF (cs : List Char) : Bool := (keyRests .flowKey cs).any flowColonEndB

/-- per column `(name, asked at this step, read true)` -/
def cols (i : String) (s s' p : ScannerState) (c : Char) : List (String × Bool × Bool) :=
  let bare := s.flowLevel == 0 && (propsOf s).isEmpty
  let prop := s.flowLevel == 0 && !(propsOf s).isEmpty
  let fl := s.flowLevel != 0
  let pa := plainAtB p c
  let save := pa && p.simpleKeyAllowed && !p.inFlow
  let cs := (at_ i s).chars
  [("0 plain steps by the twin `sel`: `plainAtB` true", sel .plain p c s', pa),
   ("1 NoStructPlain, at `sel` steps", sel .plain p c s', structB p c),
   ("2 bare: the content character is one `CP` admits", bare && pa, cpB c),
   ("3 KeptPlain", pa, keptB p s'),
   ("4 AcrossPlain", save, acrossB p s'),
   ("5 PossiblePlain", save, s'.simpleKey.possible),
   ("6 ColPlain", pa, colB i s p),
   ("7 bare: AllowedPlain", bare && pa, p.simpleKeyAllowed),
   ("8 bare: KeySavedE's conclusion", bare && pa, conclB i s s'),
   ("9 bare, the conclusion false: the line moved", bare && pa && !conclB i s s', !lineB p s'),
   ("10 bare, the conclusion false: no key built", bare && pa && !conclB i s s', !keyE cs),
   ("11 bare, a key built: KeySavedE's conclusion (REFUTER)", bare && pa && keyE cs, conclB i s s'),
   ("12 bare, a key built to any `:`: KeySaved's conclusion (control)", bare && pa && keyAny cs, conclB i s s'),
   ("13 bare, a key built: AllowedPlain", bare && pa && keyE cs, p.simpleKeyAllowed),
   ("14 prop, a key built to any `:`: PropKey's conclusion", prop && pa && keyAny cs, qSavedB i s s'),
   ("15 prop, a key built: PropKey's conclusion", prop && pa && keyE cs, qSavedB i s s'),
   ("16 flow: FlowStop", fl && pa, flowStopB i s s'),
   ("17 flow: the line kept", fl && pa, lineB p s'),
   ("18 flow: the stop behind the content, no break between", fl && pa, endB i s s'),
   ("19 flow, a key built: the line kept (FlowStaysOnLine)", fl && pa && keyF cs, lineB p s'),
   ("20 flow, a key built: keyOk (FlowKeySaved)", fl && pa && keyF cs, keyOk s'),
   ("21 flow, a key built to any `:`: keyOk", fl && pa && !(keyRests .flowKey cs).isEmpty, keyOk s'),
   ("22 prop: AllowedPlain", prop && pa, p.simpleKeyAllowed),
   ("23 flow: AllowedPlain", fl && pa, p.simpleKeyAllowed)]

def nCols : Nat := 24

/-- per column `[asked, false]` at members' steps, the same at non-members', and the shortest member and non-member
input with a false reading -/
def row (rows : List String) : List (List Nat) × List (String × String) := Id.run do
  let mut t : Array (List Nat) := Array.replicate nCols [0, 0, 0, 0]
  let mut w : Array (String × String) := Array.replicate nCols ("", "")
  let short (a b : String) := if a == "" || b.length < a.length then b else a
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if let .ok (some (p, c)) := scanNextToken_preprocess s then
        for ((_, ask, ok), k) in (cols i s s' p c).zip (List.range nCols) do
          if ask then
            let f := (!ok).toNat
            t := t.modify k fun x => List.zipWith (· + ·) x (if mem then [1, f, 0, 0] else [0, 0, 1, f])
            if !ok then w := w.modify k fun (a, b) => if mem then (short a i, b) else (a, short b i)
  return (t.toList, w.toList)

/-- states with no following step: the last state of each input.  `[last states, preprocessing lands on a
character, of those the column is not the content character's]` -/
def lastRow (rows : List String) : List Nat := rows.foldl (fun acc i =>
  let s := (steps i).2
  match scanNextToken_preprocess s with
  | .ok (some (p, _)) => List.zipWith (· + ·) acc [1, 1, (!colB i s p).toNat]
  | _ => List.zipWith (· + ·) acc [1, 0, 0]) [0, 0, 0]

def names : List String := (cols "" default default default ' ').map (·.1)

/-- `plainpiecesweep POP K POP K …`: one table per population, in one process -/
def main (args : List String) : IO Unit := do
  for j in List.range (args.length / 2) do
    let pop := P1015R.popOf (args.getD (2 * j + 1) "0").toNat! (args.getD (2 * j) "new")
    let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => row x).map (·.get)
    let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate nCols [0, 0, 0, 0])
    let pick (a c : String) := if c == "" then a else if a == "" || c.length < a.length then c else a
    let w := (rs.map (·.2)).foldl (List.zipWith fun (a, b) (c, d) => (pick a c, pick b d)) (List.replicate nCols ("", ""))
    IO.println s!"plainpieces {(args.drop (2 * j)).take 2} {pop.length} inputs, at {← IO.monoMsNow} ms; per column [asked, false] members, [asked, false] non-members, shortest false member, non-member; last states {lastRow pop}"
    for ((n, x), (a, b)) in (names.zip r).zip w do
      IO.println s!"  {n}: {x} {a.quote} {b.quote}"
end Tests.AdversarialInstantiation.P1023R
