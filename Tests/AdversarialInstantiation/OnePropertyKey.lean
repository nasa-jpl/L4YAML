module

public import Tests.AdversarialInstantiation.SpKeyRows
import all Tests.AdversarialInstantiation.SpKeyRows
import all Tests.AdversarialInstantiation.KeyRunRows
public meta import Tests.AdversarialInstantiation.SpKeyRows

/-!
# Item 989 — one property behind the saved key: a scanner side (S) and a grammar side (G)

Tests only; no library edit.  Predictions, committed before anything is compiled or read:
* X1: (G) AS WORDED by the ruling ("a `[96]` reading ending at `sp_gram`, exactly one property's characters
  between `q` and `sp_gram`, a non-property character in front of `q`, forces `sp = q`") is REFUTED by the
  enumerator on `&a !t x`: `q` at `!t` has a space in front, and `[96]` also reads from `&a`.  The character in
  front of every such `q` is in-line white space; with "not white space in front of `q`" (start of input, a
  break, or another character) the row has no refuter.
* X2: so the skeleton (iii) is not spent on (G) as worded; the refuter is reported first.
* X3: (S) holds at every asked step outside B′'s rest (4,373 steps): the tokens from the slot on are one property.
* X4: at most 150 non-blank lines.
-/

namespace Tests.AdversarialInstantiation.P989

end Tests.AdversarialInstantiation.P989
