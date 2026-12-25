module

public import Tests.AdversarialInstantiation.ContentRightPrice
public meta import Tests.AdversarialInstantiation.ContentRightPrice

/-!
# Item 928: the two goals of the left-of-level producer, by their exact texts

Rows for `prevProp_of_runLineCross` and `bodyLineCrossPos?_push_body_crossed`, taken before either was
proved: at depth 0 (items 918 and 926's populations), in a flow collection, and at every short array.
The same for the two lemmas between them and the producers (`loopProp`, `dangle`), read after the proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P928
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

abbrev Toks := Array (Positioned YamlToken)

/-- `prevProp_of_runLineCross` by its text at an array: (its hypotheses, its conclusion). -/
def prevProp (ts : Toks) : Bool × Bool :=
  match prevRealIdx? ts ts.size with
  | some k => (ts[k]!.val.isNodeProperty && (runLineCrossPos? ts).isSome,
      match prevRealIdx? ts k with | some j => ts[j]!.val.isNodeProperty | none => false)
  | none => (false, false)

/-- `bodyLineCrossPos?_push_body_crossed` by its text at an array and a pushed token: the same pair. -/
def bodyCross (ts : Toks) (p : Positioned YamlToken) : Bool × Bool :=
  (p.val.isNodeBody && match prevRealIdx? ts ts.size with
    | some i => ts[i]!.val.isNodeProperty && decide (ts[i]!.pos.line < p.pos.line)
    | none => false,
   bodyLineCrossPos? (ts.push p) == some p.pos)

/-- `runLineCrossDanglingPos?_push_body_crossed` by its text: `bodyCross`'s hypotheses and an open level at
the body's column, then the pushed array's reading. -/
def dangle (ts : Toks) (p : Positioned YamlToken) (ind : Array IndentEntry) : Bool × Bool :=
  ((bodyCross ts p).1 && ind.any (fun e => e.column == (p.pos.col : Int)),
   (runLineCrossDanglingPos? (ts.push p) ind).isSome)

/-- `prevProp_of_lineCrossLoop` by its text, at the array's size: the same pair. -/
def loopProp (ts : Toks) : Bool × Bool :=
  ((propsBlockLineCrossLoop ts ts.size).isSome,
   match prevRealIdx? ts ts.size with | some j => ts[j]!.val.isNodeProperty | none => false)

/-- One reading: (the lemma: 1, 2 or 3 (`dangle`), in a flow collection, the run crossed a line, hypotheses, conclusion). -/
abbrev Row := Nat × Bool × Bool × Bool × Bool

/-- Lemma 1 at every preprocessed array of the scan, the refusing step's too; lemma 2 at every content
step that pushes a body and lemma 3 there, on the token the scanner pushed. -/
def rows (r : String) : List Row := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken_preprocess s with
    | .ok (some (p, c)) =>
      let fl := p.flowLevel != 0
      let x := (runLineCrossPos? p.tokens).isSome
      out := out ++ [(1, fl, x, prevProp p.tokens)]
      match scanNextToken s with
      | .ok (some t) =>
        if P287.contentArmB s c && c != '&' && c != '!' && t.tokens.size == p.tokens.size + 1 then
          out := out ++ [(2, fl, x, bodyCross p.tokens t.tokens.back!), (3, fl, x, dangle p.tokens t.tokens.back! p.indents)]
        s := t
      | _ => fuel := 0
    | _ => fuel := 0
  return out

/-- ((the class of the input: 0 accepted, a reading), steps, one input) -/
def hist (rs : List String) : List ((Nat × Row) × Nat × String) :=
  rs.foldl (fun a r => let k := P869.cls r
    (rows r).foldl (fun a x => P926.bump a (k, x) r) a) []

/-- Steps (accepted, refused) of lemma `n` whose hypotheses hold, in or out of a flow, behind a crossing or none. -/
def reach (h : List ((Nat × Row) × Nat × String)) (n : Nat) (fl x : Bool) : Nat × Nat :=
  h.foldl (fun a e => if e.1.2.1 == n && e.1.2.2.1 == fl && e.1.2.2.2.1 == x && e.1.2.2.2.2.1 then
    (if e.1.1 == 0 then (a.1 + e.2.1, a.2) else (a.1, a.2 + e.2.1)) else a) (0, 0)

/-- (opener, the run's column, closer). -/
def flowOpeners : List (String × Nat × String) :=
  [("[", 1, "]"), ("{", 1, "}"), ("a: [", 4, "]"), ("- {", 3, "}"), ("a: [b, ", 7, "]"), ("[[", 2, "]]"),
   ("a:\n  - {b: ", 8, "}")]
/-- Item 918's runs inside a flow collection, item 926's landings and item 922's gaps, at three columns. -/
def flowPop : List String :=
  flowOpeners.flatMap fun (o, i, e) => (P918.runs i).flatMap fun r => [0, 2, i].flatMap fun d =>
    P926.landings.flatMap fun l => P922.gaps.map fun g => o ++ r ++ g ++ P918.sp d ++ l ++ e

def tok (v : YamlToken) (l : Nat) : Positioned YamlToken := { pos := ⟨0, l, 0⟩, val := v }
def bodies : List YamlToken := [.scalar "b" .plain, .alias "x"]
def alphabet : List (Positioned YamlToken) :=
  (([.placeholder, .anchor "x", .tag "!" "t", .value, .flowSequenceEnd] : List YamlToken) ++ bodies).flatMap fun v => [tok v 0, tok v 1]
/-- Every array of exactly `n` tokens of `alphabet`: reachable or not, the lemmas quantify over all. -/
def arrays : Nat → List Toks
  | 0 => [#[]]
  | n + 1 => (arrays n).flatMap fun a => alphabet.map a.push

/-- (hypotheses hold, hypotheses hold and the conclusion fails, the conclusion fails). -/
def scan (rs : List (Bool × Bool)) : Nat × Nat × Nat :=
  rs.foldl (fun a x => (a.1 + (if x.1 then 1 else 0), a.2.1 + (if x.1 && !x.2 then 1 else 0),
    a.2.2 + (if x.2 then 0 else 1))) (0, 0, 0)

-- Every array up to four tokens (three and a pushed body): the hypotheses hold at 1516 and 980, no refuter.
#guard scan ((List.range 5).flatMap fun n => (arrays n).map prevProp) == (1516, 0, 27787)
#guard scan ((List.range 5).flatMap fun n => (arrays n).map loopProp) == (1516, 0, 27591)
#guard scan ((List.range 4).flatMap fun n => (arrays n).flatMap fun a =>
    (bodies.flatMap fun v => [tok v 0, tok v 1]).map (bodyCross a)) == (980, 0, 10840)

/-- No step holds the hypotheses without the conclusion, and the steps (accepted, refused) that hold them:
lemma 1 at depth 0 and in a flow, lemma 2 behind a crossing and behind none, the same in a flow, lemma 3 likewise. -/
def verdict (rs : List String) : Bool × List (Nat × Nat) :=
  let h := hist rs
  (h.all fun e => !e.1.2.2.2.2.1 || e.1.2.2.2.2.2,
   [(1, false, true), (1, true, true), (2, false, true), (2, false, false), (2, true, true), (2, true, false),
    (3, false, true), (3, false, false), (3, true, true)].map
     fun (n, f, x) => reach h n f x)

#guard verdict P926.pop == (true, [(12600, 22335), (0, 0), (4200, 1225), (1200, 350), (0, 0), (0, 0), (1400, 1225), (400, 350), (0, 0)])
#guard verdict P918.pop2 == (true, [(1930, 6008), (0, 0), (903, 679), (258, 194), (0, 0), (0, 0), (266, 546), (76, 156), (0, 0)])
#guard flowPop.length == 17640
#guard (flowPop.filter (P869.cls · == 0)).length == 1725
#guard verdict flowPop == (true, [(0, 0), (1365, 10135), (0, 0), (0, 0), (1085, 1155), (310, 330), (0, 0), (0, 0), (0, 0)])
-- The hypotheses are needed: behind a run that crossed nothing the predecessor may be no property, and a
-- body on its property's line crosses nothing.
#guard (rows "a: &x\nb: c").any fun x => x == (1, false, false, false, false)
#guard (rows "a: &x b").any fun x => x == (2, false, false, false, false)

end Tests.AdversarialInstantiation.P928
