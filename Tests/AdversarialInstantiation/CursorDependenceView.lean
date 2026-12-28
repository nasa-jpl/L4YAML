module
public import Lean
public meta import Lean
public import Tests.Guards.Proofs.OwedStepSplit
public meta import Tests.Guards.Proofs.OwedStepSplit

/-! Cursor dependence probe: the `view`, what `OwedStatement.Cursor` (with `Pending` and `rewind`) reads of a scanner
state, built from the statement's own constants; and a census, taken by the build, of the state projections those
constants read.  A search instrument; proves nothing. -/

@[expose] public section

namespace Tests.AdversarialInstantiation.CursorDep
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.OwedStatement

deriving instance Hashable for YamlToken
deriving instance Hashable for FrameLevel
deriving instance Hashable for Park

/-- The projections of the state the statement reads, as they stand. -/
structure Raw where
  offset : Nat
  line : Nat
  col : Nat
  flowLevel : Nat
  flowStack : List Bool
  indents : List (Int × Bool)
  vals : List YamlToken
  poss : List YamlPos
  keyPossible : Bool
  keyLine : Nat
  keyCol : Nat
deriving DecidableEq, Hashable, Repr

/-- What the statement's constants make of those projections and the input. -/
structure Readings where
  levels : List FrameLevel
  topWidth : Nat
  park : Park
  propsEmpty : Bool
  keyOk : Bool
  keyColOk : Option Nat
  blank : Bool
  next : Option Char
  explicitTop : Bool
  levelTails : List (Bool × Bool)
  flowStartCol : Nat
  jsonLast : Bool
  flowExplicitOpen : Bool
  lastReal : Option YamlToken
  pending : Bool
  surf : List Char × Nat
deriving DecidableEq, Hashable, Repr

def raw (s : ScannerState) : Raw where
  offset := s.offset
  line := s.line
  col := s.col
  flowLevel := s.flowLevel
  flowStack := s.flowStack.toList
  indents := s.indents.toList.map fun e => (e.column, e.isSequence)
  vals := s.tokens.toList.map (·.val)
  poss := s.tokens.toList.map (·.pos)
  keyPossible := s.simpleKey.possible
  keyLine := s.simpleKey.pos.line
  keyCol := s.simpleKey.pos.col

def readings (i : String) (s : ScannerState) : Readings where
  levels := levelsOf s
  topWidth := topWidth s
  park := parkOf s
  propsEmpty := (propsOf s).isEmpty
  keyOk := keyOk s
  keyColOk := if keyOk s then some s.simpleKey.pos.col else none
  blank := (charBefore i s.offset).any fun c => c == ' ' || c == '\t'
  next := ((surf i s).chars.dropWhile fun c => c == ' ' || c == '\t').head?
  explicitTop := explicitKey i s (topWidth s)
  levelTails := (levelsOf s).map fun e => (e.isSeq, !e.isSeq && explicitOpen i s e.width)
  flowStartCol := (flowStart s).col
  jsonLast := jsonLast i s
  flowExplicitOpen := flowExplicitOpen i s
  lastReal := (realToks s).head?.map (·.val)
  pending := decide (Pending s)
  surf := ((surf i s).chars, (surf i s).col)

/-- **The view**: the projections, the readings, and both again at the state `rewind` gives. -/
structure View where
  raw : Raw
  readings : Readings
  start : Option (Raw × Readings)
deriving DecidableEq, Hashable, Repr

def view (i : String) (s : ScannerState) : View where
  raw := raw s
  readings := readings i s
  start := (rewind i s).map fun s₀ => (raw s₀, readings i s₀)

/-! ## The census, by the build -/

open Lean Elab Command Meta

/-- The structures whose projections are counted. -/
meta def structs : List Name := [``ScannerState, ``SimpleKeyState, ``Positioned, ``YamlPos, ``IndentEntry, ``FrameLevel]

/-- Is the constant one of this repository's (not Lean's or a dependency's)? -/
meta def ours (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => let m := env.header.moduleNames[idx.toNat]!; m.getRoot == `L4YAML || m.getRoot == `Tests
  | none => true

/-- The field a term projects, when it is a projection of one of `structs`. -/
meta def projOf (env : Environment) (e : Expr) : Option (Name × Name × Expr) :=
  match e with
  | .proj st k x => if structs.contains st then some (st, (getStructureFields env st)[k]!, x) else none
  | _ => match e.getAppFn with
    | .const f _ => match env.getProjectionFnInfo? f with
      | some info =>
        let st := (env.find? info.ctorName).bind fun c => match c with | .ctorInfo v => some v.induct | _ => none
        match st with
        | some st => if structs.contains st && e.getAppNumArgs == info.numParams + 1 then
            some (st, (getStructureFields env st)[info.i]!, e.appArg!) else none
        | none => none
      | none => none
    | _ => none

/-- The projections of `structs` a term reads, the constants it mentions, and the fields a structure update copies.
An argument of a constructor that is the same field of another value is a copy, not a read. -/
meta partial def scan (env : Environment) (e : Expr) (acc : Array (Name × Name) × Array Name × Array (Name × Name)) :
    Array (Name × Name) × Array Name × Array (Name × Name) := Id.run do
  let mut rd := acc.1
  let mut cs := acc.2.1
  let mut cp := acc.2.2
  if let some (st, f, x) := projOf env e then
    let r := scan env x (rd.push (st, f), cs, cp)
    return r
  match e with
  | .const n _ => return (rd, cs.push n, cp)
  | .app .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    let ctor : Option (Name × Nat) := match fn with
      | .const c _ => match env.find? c with
        | some (.ctorInfo v) => if structs.contains v.induct then some (v.induct, v.numParams) else none
        | _ => none
      | _ => none
    (rd, cs, cp) := scan env fn (rd, cs, cp)
    for a in args, k in [0:args.size] do
      let copied := match ctor, projOf env a with
        | some (st, np), some (st', f, _) => st == st' && k ≥ np && (getStructureFields env st)[k - np]! == f
        | _, _ => false
      if copied then
        cp := cp.push ((ctor.map (·.1)).getD .anonymous, ((projOf env a).map (·.2.1)).getD .anonymous)
        if let some (_, _, x) := projOf env a then (rd, cs, cp) := scan env x (rd, cs, cp)
      else (rd, cs, cp) := scan env a (rd, cs, cp)
    return (rd, cs, cp)
  | .lam _ t b _ | .forallE _ t b _ => return scan env b (scan env t (rd, cs, cp))
  | .letE _ t v b _ => return scan env b (scan env v (scan env t (rd, cs, cp)))
  | .mdata _ b => return scan env b (rd, cs, cp)
  | .proj _ _ b => return scan env b (rd, cs, cp)
  | _ => return (rd, cs, cp)

/-- The closure of `roots` over this repository's constants: projections read, constants reached, fields copied, and
the reached constants whose body the build could not read. -/
meta def closure (env : Environment) (roots : List Name) :
    List (Name × Name) × List Name × List (Name × Name) × List Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots
  let mut rd : Array (Name × Name) := #[]
  let mut cp : Array (Name × Name) := #[]
  let mut unread : Array Name := #[]
  for _ in [0:100000] do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | some ci =>
        -- a structure's own projections, constructor and recursor are not read through
        if (structs.any fun st => st.isPrefixOf n) then continue
        match ci.value? (allowOpaque := true) with
        | some v =>
          let (r, c, p) := scan env v (#[], #[], #[])
          rd := rd ++ r; cp := cp ++ p
          for x in c do
            if structs.any (fun st => x == st ++ `casesOn || x == st ++ `rec) then unread := unread.push x
            if ours env x && !seen.contains x then todo := x :: todo
        | none => match ci with
          | .defnInfo _ | .opaqueInfo _ | .thmInfo _ => unread := unread.push n
          | .inductInfo v => todo := v.ctors ++ todo
          | .ctorInfo v =>
            let (r, c, p) := scan env v.type (#[], #[], #[])
            rd := rd ++ r; cp := cp ++ p
            for x in c do
              if ours env x && !seen.contains x then todo := x :: todo
          | _ => pure ()
      | none => unread := unread.push n
  let sortP := fun (l : Array (Name × Name)) => (l.toList.eraseDups.map fun (a, b) => (a.toString, b.toString)).mergeSort
    (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)) |>.map fun (a, b) => (a.toName, b.toName)
  let names := (seen.toList.map (·.toString)).mergeSort (· ≤ ·) |>.map (·.toName)
  return (sortP rd, names, sortP cp, unread.toList.eraseDups)

meta def showFields (l : List (Name × Name)) : String :=
  ", ".intercalate (structs.filterMap fun st =>
    let fs := l.filter (·.1 == st) |>.map (·.2.toString)
    if fs.isEmpty then none else some s!"{st.getString!}.\{{", ".intercalate fs}}")

meta def stmtRoots : List Name :=
  [``Cursor, ``Head, ``BlockHead, ``FlowHead, ``FlowEntry, ``Tails, ``LevelTail, ``levelsOf, ``explicitOpen, ``surf,
   ``Pending, ``rewind]

/-- The constants of the statement the view must be built from. -/
meta def stmtConstants : List Name :=
  [``levelsOf, ``topWidth, ``parkOf, ``propsOf, ``keyOk, ``charBefore, ``surf, ``explicitKey, ``explicitOpen,
   ``flowStart, ``jsonLast, ``flowExplicitOpen, ``realToks, ``Pending, ``rewind]

/-- `#cursor_reads` prints, per root, the projections its closure reads. -/
elab "#cursor_reads" : command => do
  let env ← getEnv
  for r in stmtRoots do
    let (rd, _, cp, op) := closure env [r]
    logInfo m!"{r.getString!}: reads {showFields rd}{if cp.isEmpty then "" else s!"; copies {showFields cp}"}{if op.isEmpty then "" else s!"; UNREAD {op}"}"
  let (rd, names, cp, op) := closure env stmtRoots
  logInfo m!"statement: {names.length} constants; reads {showFields rd}; copies {showFields cp}; unread bodies {op}"
  let (rv, nv, _, opv) := closure env [``view]
  logInfo m!"view: {nv.length} constants; reads {showFields rv}; unread bodies {opv}"

/-- The check the build makes: `view` mentions each of the statement's constants, both closures are fully read, and
`view` reads the same projections of the state as the statement. -/
elab "#cursor_view_check" : command => do
  let env ← getEnv
  let (rd, _, _, op) := closure env stmtRoots
  let (rv, nv, _, opv) := closure env [``view]
  let missing := stmtConstants.filter fun c => !nv.contains c
  unless missing.isEmpty do throwError "view does not mention {missing}"
  unless op.isEmpty && opv.isEmpty do throwError "bodies not read: {op} {opv}"
  let st := rd.filter (·.1 == ``ScannerState)
  let sv := rv.filter (·.1 == ``ScannerState)
  unless st == sv do throwError "view reads {showFields sv}, the statement {showFields st}"
  unless rd == rv do throwError "view reads {showFields rv}, the statement {showFields rd}"
  logInfo m!"view = statement on {showFields rd}"

/-- The names of the fields of `ScannerState`, in order. -/
elab "state_fields%" : term => do
  let fs := (getStructureFields (← getEnv) ``ScannerState).toList.map (·.toString)
  return toExpr fs

#cursor_reads
#cursor_view_check

end Tests.AdversarialInstantiation.CursorDep
