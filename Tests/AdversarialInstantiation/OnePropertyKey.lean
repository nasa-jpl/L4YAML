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

(G) as worded was refuted (rows below); restated by column as (G′): two surface positions of one input at the
same column, with no line break between either and a common end, are equal.  Predictions for (G′), committed
before its skeleton and rows:
* Y1: (a) `sp_key.col = k` is NOT given by a conjunct of `TKeyFramesOn`: `k` occurs only in `simpleKey.pos.col = k`
  and as the level of the entry premise `TBlockMapEntry k sp_key …`, which is the hypothesis of an implication;
  `exact?` closes nothing.  The item STOPS there; the skeleton and the rows below are not spent.
* Y2 (if Y1 is refuted): the skeleton compiles in at most 30 lines; (d) is read from the test tree.
* Y3 (if Y1 is refuted): (G′) has no refuter on constructed pairs, tab / BOM / CR LF / lone CR / multi-byte included.
-/

namespace Tests.AdversarialInstantiation.P989

open L4YAML L4YAML.Surface Tests.AdversarialInstantiation.P983 Tests.AdversarialInstantiation.P988

/-- (G) rows, by the enumerator (a search): on one input, every start `s`, every `q ≠ s` and every end `e` with
`[96]` (`tProperties 0 .blockKey`) reading `s → e` and exactly one property (`tAnchor` / `tTag`) reading
`q → e`; the row names what stands in front of `q`. -/
def gRows (input : String) : List String :=
  let n := input.utf8ByteSize
  let bs := bounds input (n + 1)
  let cs := input.toList
  let reads := fun (t : Tests.TraceEnum.T) (a b : Nat × Nat × Nat) =>
    (t (P944.posAt input a.1 a.2.2)).any fun (p, _) => p.chars.length == (P944.posAt input b.1 b.2.2).chars.length
  bs.zipIdx.flatMap fun (q, qi) => bs.flatMap fun e =>
    if reads Tests.TraceEnum.tAnchor q e || reads Tests.TraceEnum.tTag q e then
      (bs.filter fun s => s.1 != q.1 && reads (Tests.TraceEnum.tProperties 0 .blockKey) s e).map fun s =>
        let front := match (if qi == 0 then none else cs[qi - 1]?) with
          | none => "start" | some ' ' => "space" | some '\t' => "tab" | some '\n' => "break" | some _ => "other"
        s!"{if s.1 < q.1 then "s<q" else "q<s"} front={front}"
    else []

def gPop : List String :=
  ["&a !t x", "!t &a x", "&a  x", "&a\n!t x", "!<t> x", "!!t &a", "&a\t!t x", "\uFEFF&a !t x", "&a \u0001!t x",
   "&a  !t x", "&a !t &b x", "! &a x", "&a ! x", "&a!t x", "!t&a x", "&a\n  !t x", "- &a !t x", "&a !t", "&a &b x", "!t !u x"]
def expectedG : List (String × Nat) :=
  [("q<s front=start", 3), ("s<q front=other", 3), ("s<q front=space", 9), ("s<q front=tab", 1)]
#guard tallyOf gRows gPop == expectedG
#guard tallyOf gRows ["&a !t x"] == [("s<q front=space", 1)] && tallyOf gRows ["&a!t x"] == [("q<s front=start", 1), ("s<q front=other", 1)]

open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge in
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover in
/-- (a) searched by build: with every conjunct of `TKeyFramesOn true` in scope, `sp_key.col = k` is closed by
none of `exact?`, `subst_vars; simp_all`, `omega` (tried at the `trivial` below, then removed: a search). -/
example {ks : List FrameLevel} {sp_start : SurfPos} {sc : L4YAML.Scanner.ScannerState}
    (h : TKeyFramesOn true ks sp_start sc) : True := by
  obtain ⟨sp_block, sp_scan, sp_key, sp_gram, k, ev_c, ev_b, ev_k, hS, h_corr, h_head, h_run, h_gate, h_ent,
    h_free, h_poss, h_col, h_dir, h_base, h_mono, h_pr⟩ := h
  obtain ⟨h_props, h_eq, h_next, h_nic, h_ska, h_pl, h_shape⟩ := h_pr rfl
  trivial

end Tests.AdversarialInstantiation.P989
