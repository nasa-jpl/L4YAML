module

public import Tests.AdversarialInstantiation.KeyRunIndex
import all Tests.AdversarialInstantiation.KeyRunIndex
import all Tests.AdversarialInstantiation.KeyRunRows
public meta import Tests.AdversarialInstantiation.KeyRunIndex

/-!
# Item 983 — rows for the three facts B′'s proof lacks, and for the slot run off a later-line landing

Rows only; no proof, no library edit.  Predictions, committed before any row is read:
* T1: every token of every scan prefix stands at a surface position of the input (its `offset` is a prefix's
  byte size, its `line` that prefix's line breaks, its `col` the characters behind the last break): 0 off.
* T2: no library lemma gives a grammar (surface) position for a token index; `exact?` closes nothing.
* T3: at a filled slot (`tokenIndex + 2 < tokens.size`, key possible) the slot's token is never a placeholder,
  and the two tokens in front of it always are; no scan prefix can be constructed otherwise.
* T4: at depth-0 property steps behind a property with the key possible, `simpleKeyAllowed` is false at all.
* T5: the slot run holds without a later-line landing at non-members only (a third property on the key's
  line, which the scanner refuses); at members never.
* T6: at most 150 non-blank lines.
-/

namespace Tests.AdversarialInstantiation.P983

end Tests.AdversarialInstantiation.P983
