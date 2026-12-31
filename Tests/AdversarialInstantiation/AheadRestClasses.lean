module

public import Tests.AdversarialInstantiation.TraceSidePrice
public meta import Tests.AdversarialInstantiation.TraceSidePrice

@[expose] public section

/-!
# Item 1003 — `aheadRest`: the stops of item 957's walk by class, and the flip of `PropFull` to the key's own run

Predictions, written before any instrument ran and before the base build finished:

* P0: the base (`35b6acd3`) builds, exit 0, 118 lines beginning `warning:`.
* P1: item 957's counts repeat on this tree: 1170 stops on `P926.pop`, 688 on `P957.two`.
* P2: one class only.  Every stop stands behind a clear run (the walk's flag is set), and
  `PropRunOwed` holds there by its `PropFull` disjunct alone, with key reservations between the two
  properties (the first one is the previous node's).  Members 1170 and 688, non-members 0 and 0.
* P3: every stop is at an accepted input.
* P4: the flip (the `PropFull` disjunct of `PropRunOwed` and of `keyProps_of_props`' conclusion read
  on the key's own run: the last two tokens both properties, nothing between) breaks at most 6
  library declarations, restates 2 (`PropRunOwed`, `keyProps_of_props`), and gives no caller a premise.
* P5: on the flipped mirror the walk reads 0 stops on both populations.
* P6: the side does not close within 150 proof lines: at least 3 facts stay open behind the flip.
* P7: no pin moves but the test mirrors of `PropRunOwed`.

Item 1010 (the flip landed as its own item: `PropRunFull` in `TKeyFramesOn`'s shape, `keyProps_of_props`,
`PropRunOwed`).  Predictions, written before the flip is applied on c87cde64 (it was read to a fixpoint on
67e05874 under item 1003; those readings are the source of Q3 and Q5):

- Q1 the flipped library builds at its first compile on c87cde64: exit 0, 615 jobs.
- Q2 none of the four test sites is proved as it stands; all four are restated: `AheadRestCheck` 286 and 500
  to `¬ PropRunOwed` at `s5` (proved), `KeyRunRows` 64 and `KeyRunIndex` 149 with one hypothesis sending the
  candidate's run to `PropRunFull`.  At most 80 lines over the four (stop: 150).
- Q3 the full build moves `DispatchPrice` (`stepHolders`, `dispHolders`, `scanNextToken_dispatchContent decls`)
  and `ParkGapWidth` (`scanNextToken_dispatchContent holders`) by +1 each and no other pin.
- Q4 `TraceSidesCensus` reads 25 sides / 21 paid / 4 open, unmoved; `census-dashboard --diff` lists no
  directed pin.
- Q5 the flipped walk, twice: 0 stops on `P926.pop` and on `two`; "not asked: the run's `PropRunOwed` refuted"
  at (2555, 5605) and (6842, 4714).
- Q6 every touched library declaration: the standard three axioms and per-site `native_decide` only.
- Q7 at item 961's two inputs `PropKey s5 → PropKey s6` is proved off `TFrames0 s5` by `propKey_of_propKey`,
  inside Q2's 80 lines.
- Q8 the full build has 119 warning lines.
-/

namespace Tests.AdversarialInstantiation.P1003
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The reservations between the last token and the last real token before it; `none` where that
token is no property (or there is none). -/
def gap (sc : ScannerState) : Option Nat :=
  match sc.tokens.toList.reverse with
  | _ :: rest =>
    (match rest.dropWhile P287.isPh with
      | t₁ :: _ => if t₁.val.isNodeProperty then some (rest.takeWhile P287.isPh).length else none
      | [] => none)
  | [] => none

/-- The class of a stop of `aheadRest` in item 957's walk, at the property's step `s` (flag `b`):
whether the run before it was clear, and each disjunct of `PropRunOwed` the mirror reads there. -/
def stopClass (s : ScannerState) (b : Bool) : String :=
  match scanNextToken_preprocess s with
  | .ok (some (p, c)) =>
    let ds := (if decide (s.line < p.line) then ["a later line"] else []) ++
      (if s.col == 0 then ["the run at column 0"] else []) ++
      (if p.offset == s.offset then ["right behind the run"] else []) ++
      (match gap s with
        | some 0 => ["`PropFull`, the two properties adjacent"]
        | some n => [s!"`PropFull`, {n} reservations between the two properties"]
        | none => []) ++
      (if (c == '&' && P287.anchorLastB s) || (c == '!' && P287.tagLastB s) then ["the same kind"] else [])
    (if b then "behind a clear run" else "behind no clear run") ++ " | " ++
      (if !P278.propB s then "the step's state ends in no property"
       else if ds.isEmpty then "no disjunct of `PropRunOwed`" else ", ".intercalate ds)
  | _ => "no preprocess"

/-- `¬ PropRunOwed` decided with its `PropFull` disjunct read on the key's own run: the two properties
adjacent, no reservation between them (the flip this item prices). -/
def ownRunClearB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, c)) =>
    (c == '&' || c == '!') && P287.contentArmB s c && !decide (s.line < p.line) && s.col != 0 &&
      p.offset != s.offset && gap s != some 0 && !(c == '&' && P287.anchorLastB s) &&
      !(c == '!' && P287.tagLastB s)
  | _ => false

/-- The rows of item 957's walk per text: at accepted inputs, at refused ones, the first two inputs.
`flip`: the walk reads `ownRunClearB`; `cls`: each `aheadRest` row carries its class. -/
def hist (flip cls : Bool) (rs : List String) : List (String × Nat × Nat × List String) :=
  rs.foldl (fun acc r =>
    let ok := P869.cls r == 0
    (P957.arms r (if flip then ownRunClearB else P287.propRunClearB)
        (if cls then fun s b => " || " ++ stopClass s b else fun _ _ => "")).foldl (fun acc l =>
      if acc.any (·.1 == l) then
        acc.map fun (k, a, n, ex) =>
          if k == l then (k, if ok then a + 1 else a, if ok then n else n + 1,
            if ex.length < 2 && !ex.contains r then ex ++ [r] else ex)
          else (k, a, n, ex)
      else acc ++ [(l, if ok then 1 else 0, if ok then 0 else 1, [r])]) acc) []

/-- Inputs outside items 926 / 957's populations: a property behind a finished node on its line (the
scanner's key flag down at the property), the scalar behind it, then `:`. -/
def probe : List String :=
  (["a", "*a", "\"a\"", "'a'", "[a]", "{a: b}", "a: b", "- a", "? a", "a:\n  b", "- a: b", "&z a", "!s a",
    "a: *z", "? a\n: b", "- - a", "a: [b]", "--- a", "a: |\n  x\nb", "a: &z !s b"].flatMap fun pre =>
    ["&x", "!t", "&x !t", "!t &x"].flatMap fun pr =>
      [" b: c", " b : c", " b:", " \"b\": c", " *b : c", " [b]: c", " b"].map fun post => pre ++ " " ++ pr ++ post)

/-- The same finished nodes, the property on a later line (the scanner's key flag up at the property),
at three indentations. -/
def probeLine : List String :=
  (["a", "*a", "\"a\"", "'a'", "[a]", "{a: b}", "a: b", "- a", "? a", "a:\n  b", "- a: b", "&z a", "!s a",
    "a: *z", "? a\n: b", "- - a", "a: [b]", "--- a", "a: |\n  x\nb", "a: &z !s b", "a:\n  - b", "a:\n- b",
    "- a:\n    b", "a:\n  b: c", "? - a", "- ? a", "a: \"b\"", "---", "--- |\n x", "a:"].flatMap fun pre =>
    ["\n", "\n ", "\n  ", "\n   ", "\n\t"].flatMap fun br => ["&x", "!t", "&x !t", "!t &x"].flatMap fun pr =>
      [" b: c", " b : c", " b:", " \"b\": c", " *b : c", " b"].map fun post => pre ++ br ++ pr ++ post)

/-- The stops of a reading: per text, (accepted, refused). -/
def stopRows (flip : Bool) (rs : List String) : List (String × Nat × Nat) :=
  ((hist flip true rs).filter fun x => P957.isStop x.1).map fun (l, a, n, _) => (l, a, n)

/-! ## The pins.  A search on Boolean mirrors over a directed subset; not a proof

Pinned: `P957.shapes`, `named`, `opens` (108 inputs).  `P926.pop` (39,480) and `P957.two` (40,704) are
read by `lake exe aheadrestsweep` only, by hand, twice, the two readings byte-identical; not pinned.

Read there, per (accepted, refused):
* the stops of `aheadRest`: (1170, 0) and (688, 0), ONE class: behind a clear run, `PropRunOwed` by its
  `PropFull` disjunct alone, 2 reservations between the two properties;
* the same class text at rows that are no stops: "asked, no next step" (0, 2820) and (0, 52);
* the flipped walk: no stop of any side on either population; the class's rows move to "not asked"
  ((1385, 2785) → (2555, 5605) on `P926.pop`, (6154, 4662) → (6842, 4714) on `two`), and `key`'s
  "asked, no `:` next" loses them. -/

-- Item 1043: `P287.propRunClearB` reads `PropRunFull`; the class's 4 stops here are gone (they were (4, 0)).
#guard ((stopRows false (P957.shapes ++ P957.opens ++ P957.named)).filter fun x => P957.sideOf x.1 == "aheadRest") == []

#guard ((stopRows true (P957.shapes ++ P957.opens ++ P957.named)).filter fun x => P957.sideOf x.1 == "aheadRest") == []

#guard (stopRows true (P957.shapes ++ P957.opens ++ P957.named)).map (·.1) ==
  ((stopRows false (P957.shapes ++ P957.opens ++ P957.named)).map (·.1)).filter fun l => P957.sideOf l != "aheadRest"

end Tests.AdversarialInstantiation.P1003
