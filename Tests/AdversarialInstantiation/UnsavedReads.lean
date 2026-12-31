module

public import Tests.AdversarialInstantiation.RunFullMirror
import all Tests.AdversarialInstantiation.RunFullMirror
public meta import Tests.AdversarialInstantiation.RunFullMirror

/-!
# Item 1044 — the rows of `UnsavedReads`; its proof is in the library since item 1058

An open that saved no key while an older key is still possible on its line stands right behind a
property's step that is not clear, so `NoColon` holds there (`noColon_of_notClear`): the marker or the
tab (`ColonReads`, consumed by `colonRefused`) or a key at the top sequence level's column (`SeqKey`,
consumed by `seqKeyRefuses`).  The `SeqKey` rows are never at an accepted input.  The statement and its
proof moved to `L4YAML.Proofs.Serialization.TraceOf.CloseKeySide` (item 1058); this module keeps the
rows and the axiom guard, both on the library names.  The rows are Boolean mirrors
(`P281.propLastB` where the lemma reads `PropStep`), searches, not proofs.
-/

namespace Tests.AdversarialInstantiation.P1044
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.CloseKeySide
open Tests.AdversarialInstantiation Tests.AdversarialInstantiation.SavedOnLineRows
open Tests.AdversarialInstantiation.P957 Tests.AdversarialInstantiation.P960
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.Serialization.TraceOf.ContentTransports L4YAML.Proofs.Serialization.TraceOf.KeySide

/-! ### Rows -/

public def seqKeyB (p : ScannerState) : Bool :=
  match p.indents.back? with | some t => t.isSequence && ((p.simpleKey.pos.col : Int) == t.column) | none => false

/-- `UnsavedReads`' rows: per open with its premises true, which disjunct holds. -/
public def rRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      if s.flowLevel == 0 && t.flowLevel != 0 then
        if !p.simpleKeyAllowed && !(p.implicitValueLine == some p.line) && P287.nextFlag s b t &&
            p.simpleKey.possible && p.simpleKey.pos.line == p.line then
          out := out ++ [s!"marker={p.markerOnLine} seqKey={seqKeyB p} topSeq={(p.indents.back?.map (·.isSequence)).getD false} keyCol-top={(p.simpleKey.pos.col : Int) - p.currentIndent} propLast={P281.propLastB s}"]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out
public def rH (rs : List String) : List (String × Nat × Nat) :=
  rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (rRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e =>
        if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []

/-- Heads, property runs (three across a break), gaps (tab, comment, break, none), opens (unclosed, none). -/
public def aimed : List String :=
  ["", "a: ", "- ", "? ", "a:\n  ", "- a\n- ", "--- ", "a: &y\n", "- &y\n  ", "&y !u\n"].flatMap fun h =>
  ["&x", "!t", "!", "!!t", "!<t>", "&x !t", "&x\n!t", "&x !t\n&z", "&x\n&y !t", "&x\n\n!t &z"].flatMap fun p =>
  ["", " ", "\t", " \t ", "  ", " # c\n", "\n", "\n ", "\n  ", "\r\n", " \n\t", ":", ","].flatMap fun g =>
  ["[a]", "{a: b}", "[", "{", "[a]: b", "{a: b}: c", ""].map fun k => h ++ p ++ g ++ k

/-- L2's rows: per base open right behind a property, the facts `propOpen` concludes. -/
public def lRows (r : String) : List String := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      let p := P205.prepS s
      if s.flowLevel == 0 && t.flowLevel != 0 && P281.propLastB s then
        let same := p.line == s.line
        let ok := s.col != 0 && p.offset != s.offset && p.simpleKey.pos.offset == s.simpleKey.pos.offset &&
          p.simpleKey.possible == s.simpleKey.possible && p.simpleKey.pos.line == s.simpleKey.pos.line &&
          p.simpleKey.pos.col == s.simpleKey.pos.col &&
          p.indents.size == s.indents.size && p.implicitValueLine == s.implicitValueLine && p.docStartLine == s.docStartLine
        out := out ++ [s!"sameLine={same} holds={ok} col0={s.col == 0} offEq={p.offset == s.offset}"]
      s := t
    | _ => fuel := 0
  return out
public def lH (rs : List String) : List (String × Nat × Nat) :=
  rs.foldl (fun (m : List (String × Nat × Nat)) r =>
    let ok := P869.cls r == 0
    (lRows r).foldl (fun m l =>
      if m.any (·.1 == l) then m.map fun e => if e.1 == l then (if ok then (e.1, e.2.1 + 1, e.2.2) else (e.1, e.2.1, e.2.2 + 1)) else e
      else m ++ [(l, if ok then (1, 0) else (0, 1))]) m) []


public def pops : List String := P957.shapes ++ P957.named ++ P957.opens ++ P960.unsaved ++ P960.pop

-- `UnsavedReads`' asked rows: two classes, the `SeqKey` one never at an accepted input.
#guard rH P1043.aim ==
  [("marker=true seqKey=false topSeq=false keyCol-top=5 propLast=true", 18, 72),
   ("marker=false seqKey=true topSeq=true keyCol-top=0 propLast=true", 0, 810)]
#guard rH aimed ==
  [("marker=false seqKey=true topSeq=true keyCol-top=0 propLast=true", 0, 192),
   ("marker=true seqKey=false topSeq=false keyCol-top=5 propLast=true", 48, 96)]
#guard rH pops ==
  [("marker=false seqKey=true topSeq=true keyCol-top=0 propLast=true", 0, 1107),
   ("marker=true seqKey=false topSeq=false keyCol-top=5 propLast=true", 92, 461)]
-- `propOpen`'s facts at every base open behind a property.
#guard lH P1043.aim ==
  [("sameLine=true holds=true col0=false offEq=false", 2376, 1404),
   ("sameLine=false holds=false col0=false offEq=false", 786, 284)]
#guard (aimed.length, lH aimed) ==
  (9100, [("sameLine=true holds=true col0=false offEq=false", 928, 1184),
   ("sameLine=false holds=false col0=false offEq=false", 688, 836)])
#guard lH pops ==
  [("sameLine=true holds=true col0=false offEq=false", 352, 2426),
   ("sameLine=false holds=false col0=false offEq=false", 3, 0)]

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← [``unsavedReads, ``sideCloseKeyRest].mapM fun n => do
    return (n, (← Lean.collectAxioms n).toList)
  let other := fun (ax : List Lean.Name) => ax.filter fun a => !std.contains a && (a.toString.splitOn "_native").length == 1
  Lean.logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.length, other ax)}"
  unless l.all (fun (_, ax) => (other ax).isEmpty) do
    throwError "item 1044: an axiom outside the standard three and `native_decide`"

end Tests.AdversarialInstantiation.P1044
