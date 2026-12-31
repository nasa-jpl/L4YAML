module

/-! Item 1047: the directed inputs of the rows of `PlainSidesCorrected.ValStartR`, and their counts.  No grammar
here: the rows are compiled in `ValStartRows`, which reads this list; the runner reads the counts. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1047

/-- The directed inputs. -/
def inputs : List (List Char) := [
  ['a', ':', ' ', 'b'],  -- `a: b`
  ['a', ':', 'b'],  -- `a:b`
  ['a', ':'],  -- `a:`
  ['a', ':', '\n'],  -- `a:\n`
  ['a', ':', '\t', 'b'],  -- `a:\tb`
  ['a', ':', ' ', '#', ' ', 'c'],  -- `a: # c`
  ['a', ':', ':'],  -- `a::`
  ['a', ':', ':', ' ', 'b'],  -- `a:: b`
  [':', ' ', 'a'],  -- `: a`
  [':', ':'],  -- `::`
  [':'],  -- `:`
  ['?', ' ', 'a', '\n', ':', ' ', 'b'],  -- `? a\n: b`
  ['?', ' ', 'a', '\n', ':', 'b'],  -- `? a\n:b`
  ['-', ' ', 'a', ':', ' ', 'b'],  -- `- a: b`
  ['a', ':', '\n', ' ', ' ', 'b', ':', ' ', 'c'],  -- `a:\n  b: c`
  ['a', ':', '\n', ' ', ' ', 'b', ':', '\n', ' ', ' ', ' ', ' ', 'c', ':', ' ', 'd'],  -- `a:\n  b:\n    c: d`
  ['a', ':', '\n', ' ', 'b'],  -- `a:\n b`
  ['a', ':', '\n', ' ', ' ', ' ', 'b'],  -- `a:\n   b`
  ['a', ':', ' ', 'b', '\r', 'c', ':', ' ', 'd'],  -- `a: b\rc: d`
  ['a', ':', ' ', 'b', '\r', '\n', 'c', ':', ' ', 'd'],  -- `a: b\r\nc: d`
  ['a', ':', '\r', '\n', ' ', ' ', 'b', ':', ' ', 'c'],  -- `a:\r\n  b: c`
  ['a', ':', ' ', '!', 't', ' ', 'b'],  -- `a: !t b`
  ['a', ':', ' ', '&', 'x', ' ', 'b'],  -- `a: &x b`
  ['a', ':', '\n', ' ', ' ', 'b', ':', '\n', 'c', ':', ' ', 'd'],  -- `a:\n  b:\nc: d`
  ['a', '\n', 'a'],  -- `a\na`
  ['a', ' ', 'a'],  -- `a a`
  ['a'],  -- `a`
  ['a', ' '],  -- `a `
  ['?', ' ', ':', ' ', 'a'],  -- `? : a`
  ['?', ' ', ':', ':'],  -- `? ::`
  ['{', 'a', ':', 'b', '}'],  -- `{a:b}`
  ['{', '"', 'a', '"', ':', 'b', '}'],  -- `{"a":b}`
  ['[', 'a', ':', 'b', ']'],  -- `[a:b]`
  ['[', '"', 'a', '"', ':', 'b', ']'],  -- `["a":b]`
  ['{', 'a', ':', ' ', 'b', '}'],  -- `{a: b}`
  ['{', 'a', ':', '\t', 'b', '}'],  -- `{a:\tb}`
  ['[', 'a', '\t', ':', '\t', 'b', ']'],  -- `[a\t:\tb]`
  ['{', '\t', 'a', ':', ' ', 'b', '\t', '}'],  -- `{\ta: b\t}`
  ['[', '\t', '"', 'a', '"', ':', '\t', 'b', ']'],  -- `[\t"a":\tb]`
  ['-', ' ', '&', 'y', '\n', ' ', ' ', '&', 'x', ' ', '!', 't', ' ', 'a', ':', ' ', 'b'],  -- `- &y\n  &x !t a: b`
  ['-', ' ', '&', 'y', '\n', ' ', ' ', '&', 'x', ' ', '!', 't', ' ', 'a', ':', 'b']]  -- `- &y\n  &x !t a:b`

/-- whether a blank, a break or the end stands at the head: `PlainSides.colonEnd` (`ValStartRows.endB_eq`) -/
def endB (r : List Char) : Bool := r.head?.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- the suffixes of a text, the empty one included -/
def sufs : List Char → List (List Char)
  | [] => [[]]
  | c :: r => (c :: r) :: sufs r
/-- the suffixes that stand at column 0: the text, and what follows a break (`\r\n` is one break) -/
def lineStarts (l : List Char) : List (List Char) :=
  l :: (sufs l).filterMap fun
    | '\n' :: r => some r
    | '\r' :: '\n' :: _ => none
    | '\r' :: r => some r
    | _ => none

/-- the suffixes read, and those among them at which the conclusion is false (no blank, no break, not the end):
there a row holds only because no `Val` is read -/
def rowCount : Nat × Nat :=
  let s := inputs.flatMap sufs
  (s.length, (s.filter fun r => !endB r).length)
/-- the line starts of the inputs, and those among them at which the conclusion is false: there the unrestricted
`ValStart` is refuted (`ValStartRows.not_at0`) -/
def col0Count : Nat × Nat :=
  let s := inputs.flatMap lineStarts
  (s.length, (s.filter fun r => !endB r).length)

end Tests.AdversarialInstantiation.P1047
