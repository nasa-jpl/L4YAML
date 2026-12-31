module

public import Tests.AdversarialInstantiation.PlainHeadAtCollect
public meta import Tests.AdversarialInstantiation.PlainHeadAtCollect
public import Tests.AdversarialInstantiation.StartBehindColonRows
public meta import Tests.AdversarialInstantiation.StartBehindColonRows

/-! Item 1100: the twins of the determinism statement under `KeyStop` and of `KeyStop` itself, and their rows, read
before anything is proved.  Each twin is tied BOTH ways to its `Prop` in `KeyStopDetRows.lean`.  `colon` and
`standing` are COPIED from item 1050's unmerged `PlainGlueInputs.lean`; the other families are the base's.
Membership is `Tests.TraceEnum.traces`, a search not proved against `TraceOf`.  Measurements, not proofs. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1100
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1021R (at_)
open Tests.AdversarialInstantiation.P1023R (plainAtB first entry ends colonEndB blankB)
open Tests.AdversarialInstantiation

/-! ## The inputs -/

/-- the rows the item names: blanks, `#`, `:`, trailing blanks, flow indicators outside flow, indicator heads,
breaks, the end of input, CR, CRLF, entries, nested mappings, keys at columns 0, 1 and deeper, properties -/
def named : List String := ["a b", "a  b", "a\tb", "a #b", "a # b", "a: b", "a:b", "a :b", "a : b", "a:", "a ",
  "a\t", "a \t", "a: ", "a:\t", "a b  ", "a b: ", "a,b", "a]b", "a[b", "a{b", "a}b", "-a", "?a", ":a", "a\nb",
  "a\n b", "a", "", "a\r", "a\rb", "a\r\nb", "a:\r\n", "a:\r", "- a: b", "? a", "a:\n  b: c", "a:\n  b:\n    c: d",
  " a: b", "- - a: b", "- &y\n  &x !t a: b", "- &y\n  &x !t a:b"]
/-- inside flow: the statement does not ask -/
def inFlow : List String := ["[a b]", "{a b: c}", "[:a]", "[a,b]", "{a: b}", "[a: b]"]
/-- where the reading looked hardest for a second end -/
def hard : List String := ["a#b", "a #", "a\t b", "a \tb", "a:#", "a: #b", "a::b", "a:: b", "a ::", "a -b",
  "a:b: c", "a b: c", "a  : b", "a\t:\tb", "a \t : b", "é: b", "a\uFEFFb", "#a", "a\u0007b", "a:,b", "a,: b",
  "a: b: c", "a :: b", "a:\tb: c", "-", "?", ":", "- ", "-\ta", "a: -", "a-: b", "a?: b", "a : : b"]
/-- item 1050's `colon`, copied -/
def colon : List String := [":a", "::", ":", ": a", ":a: b", "? :a", "- :a", "a: :b", "[:a]", "{:a: b}", "[\t:a]",
  "{\t:a: b}", "[:a\t]", "{:a:\tb}", ":\r", ":\r\n", ":\n", ": #", ":#", ":a\r", ":a\r\nb", ":a\n", ":a #", "::a",
  ":a:", ":a: ", ":a:\n", ":a:\r\n", ":a:\tb", "::: b", ":: b", ":a b: c", ":a :b: c", "- :a: b", "? :a: b",
  "k:\n  :a: b", "a:\n :b", "a:\n  :b: c", ":\ta", "!t :a", "&x :a", "!t :a: b", "[ :a ]", "{:a}", "[::]", "[:a, :b]",
  "{a: :b}", ":a\n:b", ":a: b\n:c: d", "- - :a", "a: :b: c", " :a", "  :a: b", "--- :a", "--- :a: b"]
/-- item 1050's `standing`, copied -/
def standing : List String := ["-a", "...", "---", "- a", "?a", "a", "a ", "a\na", "a a", "? : a", "? ::", "%",
  "%a", "%YAML 1.2\n---\na", "%YAML 1.2\n---\na: b", "\uFEFFa", "\uFEFF", "\uFEFFa: b", "!t a", "&x a", "*a",
  ": [a\n\t#\n ]", "- &y\n  &x !t a: b", "- &y\n  &x !t a:b", "a:\n  b:\n    c: d", "a:\n  b: c\nd: e", "a: b",
  "a:\n b", "a:\n  b", "a:\n   b", "a: b\nc: d", "- a: b\n  c: d", "- - a", "a: b: c", "a #", "a: #", "a :b", "a : b",
  "a\t: b", "a:\tb", "a:b", "a:b: c", "-a: b", "?a: b", "- -a", "- ?a", "a: -b", "a: ?b", "? a\n: b", "? a: b\n: c",
  "--- a", "--- a: b", "a\n...\nb", "a: b\n---\nc: d", ".a", "..", "--", "-", "?", "a\n b", "a\n b: c", "a b: c\n",
  "a: b\r\nc: d", "a:\r\n  b: c", "[a]", "[a: b]", "{a: b}", "[a, b]", "[\na\n]", "[a\n b]", "{a\n: b}", "a: [b]",
  "a: {b: c}", "- [a: b]", "'a': b", "\"a\": b", "a: 'b'", "a: |\n b\nc: d", "- a\n- b: c", "a: !t b", "a: &x b",
  "!t a: b", "&x a: b", "&x a:b\nc"]

/-- item 1050's nine families, in its order: the 107 steps are read on these -/
def old : List (List String) :=
  [colon, standing, P1029.bare, P1029.prop, P1029.cols, P1029.flows, P1029.rejected, P1015R.directed, P1051.colonRows]
def oldAll : List String := old.flatten.eraseDups
def mine : List String := (named ++ inFlow ++ hard).eraseDups
def all : List String := (old.flatten ++ named ++ inFlow ++ hard).eraseDups

/-! ## The twin of the determinism statement -/

def ctxs : List YamlContext := [.blockOut, .blockIn, .blockKey, .flowOut, .flowIn, .flowKey]
/-- the context is none of the two inside flow -/
def outB (k : YamlContext) : Bool := k != .flowIn && k != .flowKey
/-- the texts every one-line plain of context `k` read at `cs` may end at -/
def lineEnds (k : YamlContext) (cs : List Char) : List (List Char) := ((first k cs).map (ends k cs.length)).getD []
/-- of them, those no in-line entry leaves -/
def maxEnds (k : YamlContext) (cs : List Char) : List (List Char) := (lineEnds k cs).filter fun m => (entry k m).isNone
/-- any two such ends, one per context, are one text -/
def coreB (k₁ k₂ : YamlContext) (cs : List Char) : Bool :=
  (maxEnds k₁ cs).all fun a => (maxEnds k₂ cs).all fun b => a == b
/-- the statement's instance at two contexts and a text -/
def detB (k₁ k₂ : YamlContext) (cs : List Char) : Bool := !(outB k₁ && outB k₂) || coreB k₁ k₂ cs
/-- both sides have an end: the instance is not vacuous -/
def askedB (k₁ k₂ : YamlContext) (cs : List Char) : Bool :=
  outB k₁ && outB k₂ && !(maxEnds k₁ cs).isEmpty && !(maxEnds k₂ cs).isEmpty

/-- over every position of every input and the 36 pairs of contexts: `[instances, not asked: a context inside flow,
not asked: no plain on one side, asked and true, asked and FALSE, not asked inside flow where the conclusion would
be false]` -/
def detRow (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 6 0
  for i in rows do
    for n in List.range (i.toList.length + 1) do
      let cs := i.toList.drop n
      for k₁ in ctxs do
        for k₂ in ctxs do
          t := t.modify 0 (· + 1)
          if !(outB k₁ && outB k₂) then
            t := t.modify 1 (· + 1)
            if !coreB k₁ k₂ cs then t := t.modify 5 (· + 1)
          else if !askedB k₁ k₂ cs then t := t.modify 2 (· + 1)
          else if detB k₁ k₂ cs then t := t.modify 3 (· + 1)
          else t := t.modify 4 (· + 1)
  return t.toList
/-- the shortest input and position with a false reading outside flow, and with a false conclusion across flow -/
def detWitness (rows : List String) : List (String × Nat) := Id.run do
  let mut w : Array (String × Nat) := #[("", 0), ("", 0)]
  let short (a : String × Nat) (b : String × Nat) := if a.1 == "" || b.1.length < a.1.length then b else a
  for i in rows do
    for n in List.range (i.toList.length + 1) do
      let cs := i.toList.drop n
      for k₁ in ctxs do
        for k₂ in ctxs do
          if outB k₁ && outB k₂ then
            if !coreB k₁ k₂ cs then w := w.modify 0 (short · (i, n))
          else if !coreB k₁ k₂ cs then w := w.modify 1 (short · (i, n))
  return w.toList
/-- one input: per position where some context reads a plain, `(position, the lengths of the texts left behind the
ends no entry leaves, per context of `ctxs`)`.  One length per context outside flow, the same: asked and true. -/
def detAt (i : String) : List (Nat × List (List Nat)) :=
  (List.range (i.toList.length + 1)).filterMap fun n =>
    let cs := i.toList.drop n
    let e := ctxs.map fun k => (maxEnds k cs).map (·.length)
    if e.all (·.isEmpty) then none else some (n, e)
/-- the same, short: `(position, length left)` where the four contexts outside flow agree on one end -/
def detOut (i : String) : List (Nat × Nat) :=
  (detAt i).filterMap fun (n, e) => match e.take 4 with
    | [[a], [b], [c], [d]] => if a == b && b == c && c == d then some (n, a) else none
    | _ => none
/-- every one-line plain end at a position, maximal or not: `lineEnds` in `blockKey`, as lengths left -/
def allEnds (i : String) (n : Nat) : List Nat := (lineEnds .blockKey (i.toList.drop n)).map (·.length)

/-! ## The twin of `KeyStop` -/

/-- an optional in-line separation from `a` ends at `u`: `u` is `a` behind some blanks, the column counted -/
def sepB (a u : SurfPos) : Bool :=
  let n := a.chars.length - u.chars.length
  decide (u.chars.length ≤ a.chars.length) && a.chars.drop n == u.chars && (a.chars.take n).all blankB &&
    u.col == a.col + n
/-- the column of a text `m` left on the line of `x` -/
def colAt (x : SurfPos) (m : List Char) : Nat := x.col + x.chars.length - m.length
/-- the `:` an implicit key through the one-line plain end `m` stops at, a blank, a break or the end behind it -/
def keyAt (x : SurfPos) (m : List Char) : Option SurfPos :=
  match m.dropWhile blankB with
  | ':' :: r => if colonEndB r then some ⟨':' :: r, colAt x m + (m.takeWhile blankB).length⟩ else none
  | _ => none
/-- the `:` every implicit key read at `x` through a one-line plain stops at -/
def keys (x : SurfPos) : List SurfPos := (lineEnds .blockKey x.chars).filterMap (keyAt x)
/-- `KeyStop` at a plain step outside flow: the scanner's stop reaches every such `:` by blanks -/
def keyStopB (i : String) (s s' : ScannerState) : Bool := (keys (at_ i s)).all (sepB (surf i s'))

def classNames : List String := ["bare, head `:`", "bare, other head", "behind a property, head `:`",
  "behind a property, other head"]
/-- per class of `classNames`, at members' plain steps outside flow then at non-members': `[steps, a key asks, yes
where a key asks, NO, yes asking nothing, the stop is the `:` itself, blanks between the stop and the `:`]` -/
def keyRow (rows : List String) : List (List Nat) × List (String × Nat) := Id.run do
  let mut t : Array (List Nat) := Array.replicate 8 [0, 0, 0, 0, 0, 0, 0]
  let mut w : Array (String × Nat) := #[]
  for i in rows do
    let mem := !(traces i).isEmpty
    let st := (steps i).1
    for ((s, s'), n) in st.zip (List.range st.length) do
      if let .ok (some (p, c)) := scanNextToken_preprocess s then
        if s.flowLevel == 0 && plainAtB p c then
          let k := (if (propsOf s).isEmpty then 0 else 2) + (if c == ':' then 0 else 1) + (if mem then 0 else 4)
          let ks := keys (at_ i s)
          let asked := !ks.isEmpty
          let ok := keyStopB i s s'
          let here := ks.any fun u => u.chars == (surf i s').chars
          t := t.modify k fun x => List.zipWith (· + ·) x
            [1, asked.toNat, (asked && ok).toNat, (!ok).toNat, (!asked).toNat, (asked && ok && here).toNat,
             (asked && ok && !here).toNat]
          if !ok then w := w.push (i, n)
  return (t.toList, w.toList)
/-- the plain steps of one input outside flow: `(step, content character, the `:` asked as lengths left, the
scanner's stop as length left, `KeyStop`)` -/
def keyAtStep (i : String) : List (Nat × Char × List Nat × Nat × Bool) :=
  let st := (steps i).1
  (st.zip (List.range st.length)).filterMap fun ((s, s'), n) =>
    match scanNextToken_preprocess s with
    | .ok (some (p, c)) => if s.flowLevel == 0 && plainAtB p c then
        some (n, c, (keys (at_ i s)).map (·.chars.length), (surf i s').chars.length, keyStopB i s s') else none
    | _ => none
/-- the plain steps of one input inside flow: `KeyStop`'s glue does not speak of them -/
def flowSteps (i : String) : Nat :=
  ((steps i).1.filter fun (s, _) => match scanNextToken_preprocess s with
    | .ok (some (p, c)) => s.flowLevel != 0 && plainAtB p c
    | _ => false).length

end Tests.AdversarialInstantiation.P1100
