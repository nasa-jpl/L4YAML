module

public import Tests.AdversarialInstantiation.PlainHeadAtCollect
public meta import Tests.AdversarialInstantiation.PlainHeadAtCollect
public import Tests.AdversarialInstantiation.StartBehindColonRows
public meta import Tests.AdversarialInstantiation.StartBehindColonRows

/-! Item 1050: the rows of `AllowedPlain`, `MarkerSide` and `KeyStop`, read before anything is stated or proved; the
`:` head first.  Each column is a constant of the statement or a twin of one; what ties each twin to its `Prop`, and
in which direction, is in `PlainGlueRows.lean`.  Membership is `Tests.TraceEnum.traces`, a search over the grammar's
mirror not proved against `TraceOf`.  Measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1050
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1021R (at_ sel surfBarB)
open Tests.AdversarialInstantiation.P1023R (plainAtB keyRests colonEndB blankB)
open Tests.AdversarialInstantiation

/-- the `:` head: alone, doubled, in front of a blank, a break, the end, a comment; as a key; behind `?`, `-`, a
value's `:`, a property; inside flow, with tabs -/
def colon : List String := [":a", "::", ":", ": a", ":a: b", "? :a", "- :a", "a: :b", "[:a]", "{:a: b}", "[\t:a]",
  "{\t:a: b}", "[:a\t]", "{:a:\tb}", ":\r", ":\r\n", ":\n", ": #", ":#", ":a\r", ":a\r\nb", ":a\n", ":a #", "::a",
  ":a:", ":a: ", ":a:\n", ":a:\r\n", ":a:\tb", "::: b", ":: b", ":a b: c", ":a :b: c", "- :a: b", "? :a: b",
  "k:\n  :a: b", "a:\n :b", "a:\n  :b: c", ":\ta", "!t :a", "&x :a", "!t :a: b", "[ :a ]", "{:a}", "[::]", "[:a, :b]",
  "{a: :b}", ":a\n:b", ":a: b\n:c: d", "- - :a", "a: :b: c", " :a", "  :a: b", "--- :a", "--- :a: b"]

/-- the standing families: the indicator heads, the markers, the pairs, `%`, the BOM, properties, an alias, nested
mappings, values at column 1 and deeper, keys whose scalar runs on -/
def standing : List String := ["-a", "...", "---", "- a", "?a", "a", "a ", "a\na", "a a", "? : a", "? ::", "%",
  "%a", "%YAML 1.2\n---\na", "%YAML 1.2\n---\na: b", "\uFEFFa", "\uFEFF", "\uFEFFa: b", "!t a", "&x a", "*a",
  ": [a\n\t#\n ]", "- &y\n  &x !t a: b", "- &y\n  &x !t a:b", "a:\n  b:\n    c: d", "a:\n  b: c\nd: e", "a: b",
  "a:\n b", "a:\n  b", "a:\n   b", "a: b\nc: d", "- a: b\n  c: d", "- - a", "a: b: c", "a #", "a: #", "a :b", "a : b",
  "a\t: b", "a:\tb", "a:b", "a:b: c", "-a: b", "?a: b", "- -a", "- ?a", "a: -b", "a: ?b", "? a\n: b", "? a: b\n: c",
  "--- a", "--- a: b", "a\n...\nb", "a: b\n---\nc: d", ".a", "..", "--", "-", "?", "a\n b", "a\n b: c", "a b: c\n",
  "a: b\r\nc: d", "a:\r\n  b: c", "[a]", "[a: b]", "{a: b}", "[a, b]", "[\na\n]", "[a\n b]", "{a\n: b}", "a: [b]",
  "a: {b: c}", "- [a: b]", "'a': b", "\"a\": b", "a: 'b'", "a: |\n b\nc: d", "- a\n- b: c", "a: !t b", "a: &x b",
  "!t a: b", "&x a: b", "&x a:b\nc"]

def inputs : List (List String) :=
  [colon, standing, P1029.bare, P1029.prop, P1029.cols, P1029.flows, P1029.rejected, P1015R.directed, P1051.colonRows]

/-- no `:` with a blank, a break or the end behind it stands on the line of `cs`, `cs` included -/
def noKey : List Char → Bool
  | [] => true
  | x :: t => !(x == ':' && colonEndB t) && (x == '\n' || x == '\r' || noKey t)

/-- every key the reader builds at the content character with a blank, a break or the end behind its `:` has the
scanner's stop in front of that `:`, blanks aside -/
def stopB (i : String) (s s' : ScannerState) : Bool :=
  (keyRests .blockKey (at_ i s).chars).all fun r => !colonEndB r || (surf i s').chars.dropWhile blankB == ':' :: r

def nCols : Nat := 14

/-- per column `(name, asked at this step, read true)` -/
def cols (i : String) (s s' p : ScannerState) (c : Char) : List (String × Bool × Bool) :=
  let out := s.flowLevel == 0
  let bare := out && (propsOf s).isEmpty
  let pa := plainAtB p c
  let cs := (at_ i s).chars
  let asked := (keyRests .blockKey cs).any colonEndB
  [("0 plain steps by the twin `sel`: `plainAtB` true", sel .plain p c s', pa),
   ("1 AllowedPlain as stated, at every plain step", pa, p.simpleKeyAllowed),
   ("2 AllowedPlain restated: bare", bare && pa, p.simpleKeyAllowed),
   ("3 AllowedPlain restated: bare, the head `:`", bare && pa && c == ':', p.simpleKeyAllowed),
   ("4 MarkerSide, at every plain step", pa, !P1023H.markB (at_ i s)),
   ("5 KeyStop, outside flow: no built key refutes it", out && pa, stopB i s s'),
   ("6 KeyStop, outside flow, a key built: the same", out && pa && asked, stopB i s s'),
   ("7 KeyStop, outside flow: no `:` on the line asks (holds, asking nothing)", out && pa, noKey cs),
   ("8 KeyStop, outside flow, the head `:`: no built key refutes it", out && pa && c == ':', stopB i s s'),
   ("9 supplier, bare: no directive pending", bare && pa, !p.directivesPresent),
   ("10 supplier, bare: the preprocessed state stands at the content character", bare && pa, surfBarB i s p),
   ("11 supplier, bare: the head is one `PlainP` admits", bare && pa, P1023H.hdB (at_ i s)),
   ("12 supplier, bare, the head `:`: its three premises", bare && pa && c == ':',
     !p.directivesPresent && surfBarB i s p && P1023H.hdB (at_ i s)),
   ("13 bare: the head `:`", bare && pa, c != ':')]

def names : List String := (cols "" default default default ' ').map (·.1)

/-- per column `[asked, false]` at members' steps, the same at non-members', and the shortest input with a false
reading, member then non-member -/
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

/-- the plain steps of one input: `(step, content character, [allowed, no marker, no key refutes, no `:` asks])` -/
def rd (i : String) : List (Nat × Char × List Bool) :=
  ((steps i).1.zip (List.range (steps i).1.length)).filterMap fun ((s, s'), n) =>
    match scanNextToken_preprocess s with
    | .ok (some (p, c)) => if plainAtB p c then
        some (n, c, [p.simpleKeyAllowed, !P1023H.markB (at_ i s), stopB i s s', noKey (at_ i s).chars]) else none
    | _ => none

/-- the restated `AllowedPlain` and the supplier `content_allowed_hd` at the plain steps of one input: `(step,
content character, [bare (the restatement and the supplier ask), a key allowed, no directive pending, the
preprocessed state at the content character, the head `PlainP`'s])`.  Where `bare` is false neither is asked. -/
def rs (i : String) : List (Nat × Char × List Bool) :=
  ((steps i).1.zip (List.range (steps i).1.length)).filterMap fun ((s, s'), n) =>
    match scanNextToken_preprocess s with
    | .ok (some (p, c)) => if plainAtB p c then
        some (n, c, [s.flowLevel == 0 && (propsOf s).isEmpty, p.simpleKeyAllowed, !p.directivesPresent,
          surfBarB i s p, P1023H.hdB (at_ i s)]) else none
    | _ => none

/-- what refutes `AllowedPlain` as stated at a state: the plain arm takes the preprocessed state, no key allowed -/
def refutes (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, c)) => P1023H.armB p c && !p.simpleKeyAllowed
  | _ => false

def all : List String := inputs.flatten.eraseDups

end Tests.AdversarialInstantiation.P1050
