import Tests.Guards.Proofs.FlowWalkProof
import L4YAML.Proofs.GrammarEquivalence.IffGapCensus
import L4YAML.Proofs.GrammarEquivalence.OwedStepSplit
import L4YAML.Proofs.GrammarEquivalence.ScanSitesUnraised

/-!
# What the quoted sites read and owe, off the environment (item 938; priced, nothing proved)

`QuoteReadingAt` is proved (`quoteReadingAt`, item 936) and pays no leaf.  This module reads, off the environment:

* the declarations whose type or value names `QuoteReadingAt`, `QuoteReading`, `NoMarkerInQuote`, `SiteUnraised`,
  `Owed`, `OwedSeed` or `OwedStepFree`, and the entries of `leafPayers` whose closure reaches one (none);
* the raise sites of constructors 2, 3, 4, 5, 6, 14, 20 and 23 on `scan`'s path, by function;
* the axioms of `quoteReadingAt` and of the six sites proved behind `QuoteReading`.

It names one OPEN `Prop`, `QuoteSiteOf`, and states `Connect`; neither is proved, and nothing takes either.  The rows
read `QuoteSiteOf`'s conclusion by constructor index at 32 refused inputs: it holds at the 17 of constructors 3, 4, 5
and 6 and fails at a single-quoted or a plain site of 2, 14, 20 and 23.  No leaf, no payer and no pin is claimed.
-/

namespace L4YAML.Tests.Guards.QuoteSitesPrice
open Lean L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.ScanSiteCensus (occ reach)

/-- the statements and proofs the quoted sites stand behind -/
def targets : List Name :=
  [``L4YAML.Tests.Guards.DoubleQuotedWalk.QuoteReadingAt, ``L4YAML.Tests.Guards.QuoteReadingAt.quoteReadingAt,
   ``L4YAML.Tests.Guards.QuotedSites.QuoteReading, ``L4YAML.Tests.Guards.DoubleQuotedWalk.NoMarkerInQuote,
   ``L4YAML.Tests.Guards.DoubleQuotedWalk.SiteUnraised,
   ``L4YAML.Tests.Guards.OwedStatement.Owed, ``L4YAML.Tests.Guards.OwedStatement.OwedSeed,
   ``L4YAML.Tests.Guards.OwedStepSplit.OwedStepFree]

def short (n : Name) : String := (n.components.drop 3).foldl (fun a c => if a == "" then c.toString else a ++ "." ++ c.toString) ""

/-- the constants a constant's type and value name -/
def uses (ci : ConstantInfo) : NameSet × NameSet :=
  (ci.type.getUsedConstantsAsSet, ((ci.value? (allowOpaque := true)).map (·.getUsedConstantsAsSet)).getD {})

/-- the constants of `L4YAML` that `root` reaches through values and types -/
def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  for _ in [0 : 10000000] do
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let (t, v) := uses ci
    for c in t.toList ++ v.toList do
      if (`L4YAML).isPrefixOf c && !seen.contains c then todo := todo.push c
  return seen

/-- what the build read: the direct readers of each statement, the payers that reach one, the sites of the eight
constructors by function, the callers of the double-quoted scan on `scan`'s path, the axioms -/
def expectedQuoteSites : List String :=
  ["DoubleQuotedWalk.QuoteReadingAt: type[3]=#[DoubleQuotedWalk.QuoteReadingAt.reading, QuoteReadingAt.quoteReadingAt, QuoteReadingAt.quoteReadingAt_of_walks] value[1]=#[DoubleQuotedWalk.Site20]",
   "QuoteReadingAt.quoteReadingAt: type[0]=#[] value[6]=#[QuoteReadingAt.unraised_2, QuoteReadingAt.unraised_23, QuoteReadingAt.unraised_3, QuoteReadingAt.unraised_4, QuoteReadingAt.unraised_5, QuoteReadingAt.unraised_6]",
   "QuotedSites.QuoteReading: type[8]=#[DoubleQuotedWalk.QuoteReadingAt.reading, DoubleQuotedWalk.site_2, DoubleQuotedWalk.site_23, DoubleQuotedWalk.site_3, DoubleQuotedWalk.site_5, DoubleQuotedWalk.site_6, DoubleQuotedWalk.site_walk, QuotedSites.site_4] value[1]=#[DoubleQuotedWalk.Site14]",
   "DoubleQuotedWalk.NoMarkerInQuote: type[0]=#[] value[1]=#[DoubleQuotedWalk.Site14]",
   "DoubleQuotedWalk.SiteUnraised: type[6]=#[QuoteReadingAt.unraised_2, QuoteReadingAt.unraised_23, QuoteReadingAt.unraised_3, QuoteReadingAt.unraised_4, QuoteReadingAt.unraised_5, QuoteReadingAt.unraised_6] value[2]=#[DoubleQuotedWalk.Site14, DoubleQuotedWalk.Site20]",
   "OwedStatement.Owed: type[19]=#[DoubleQuotedWalk.site_2, DoubleQuotedWalk.site_23, DoubleQuotedWalk.site_3, DoubleQuotedWalk.site_5, DoubleQuotedWalk.site_6, DoubleQuotedWalk.site_walk, OwedHere.cursor_flowEntry, OwedStart.start_behind_indicator, OwedStart.start_behind_property, OwedStatement.Owed.casesOn, OwedStatement.Owed.flow, OwedStatement.Owed.here, OwedStatement.Owed.indents, OwedStatement.Owed.mk, OwedStatement.Owed.rec, OwedStatement.Owed.recOn, OwedStatement.Owed.start, OwedStepFacts.start_behind_indicator_of_prefix, QuotedSites.site_4] value[14]=#[DoubleQuotedWalk.NoMarkerInQuote, DoubleQuotedWalk.QuoteReadingAt, DoubleQuotedWalk.QuoteReadingAt.reading, DoubleQuotedWalk.SiteUnraised, FirstCharReading.FirstRead, OwedStatement.OwedSeed, OwedStatement.OwedStep, OwedStatement.OwedStop, OwedStepSplit.Leaf, OwedStepSplit.OwedStepFree, OwedStepSplit.owedStepFree_of_leaves, OwedStepSplit.start_directive, QuoteReadingAt.quoteReadingAt_of_walks, QuotedSites.QuoteReading]",  -- item 1018: value 15 → 14, less `leaf_of_paid`, moved downstream of this module (`OwedLeafPaid.lean`)
   "OwedStatement.OwedSeed: type[0]=#[] value[0]=#[]",
   "OwedStepSplit.OwedStepFree: type[2]=#[OwedStepSplit.owedStepFree_of_leaves, OwedStepSplit.owedStep_of_free] value[0]=#[]",  -- item 1018: `owedStepFree_of_open` moved downstream of this module (`OwedLeafPaid.lean`)
   "payers=59 reaching a target=0 #[]",
   "2 unterminatedScalar: #[L4YAML.Scanner.collectDoubleQuotedLoop._f:2, L4YAML.Scanner.collectSingleQuotedLoop._f:2]",
   "3 unterminatedEscape: #[L4YAML.Scanner.collectDoubleQuotedLoop._f:1, L4YAML.Scanner.processEscape:1]",
   "4 unknownEscape: #[L4YAML.Scanner.processEscape:1]",
   "5 invalidHexEscape: #[L4YAML.Scanner.parseHexEscape:1]",
   "6 unicodeOutOfRange: #[L4YAML.Scanner.parseHexEscape:1]",
   "14 documentMarkerInScalar: #[L4YAML.Scanner.collectDoubleQuotedLoop._f:2, L4YAML.Scanner.collectSingleQuotedLoop._f:1]",
   "20 underIndentedScalar: #[L4YAML.Scanner.collectDoubleQuotedLoop._f:2, L4YAML.Scanner.collectPlainScalarLoop._f:1, L4YAML.Scanner.collectSingleQuotedLoop._f:1]",
   "23 invalidControlChar: #[L4YAML.Scanner.collectDoubleQuotedLoop._f:1, L4YAML.Scanner.collectSingleQuotedLoop._f:1]",
   "callers of scanDoubleQuoted on the path: #[L4YAML.Scanner.scanNextToken_dispatchContent]",
   "QuoteReadingAt.quoteReadingAt: standard=3 native_decide=20 other=#[]",
   "DoubleQuotedWalk.QuoteReadingAt.reading: standard=3 native_decide=0 other=#[]",
   "QuotedSites.site_4: standard=3 native_decide=0 other=#[]",
   "DoubleQuotedWalk.site_2: standard=3 native_decide=0 other=#[]",
   "DoubleQuotedWalk.site_3: standard=3 native_decide=0 other=#[]",
   "DoubleQuotedWalk.site_5: standard=3 native_decide=0 other=#[]",
   "DoubleQuotedWalk.site_6: standard=3 native_decide=0 other=#[]",
   "DoubleQuotedWalk.site_23: standard=3 native_decide=0 other=#[]"]

run_cmd do
  let env ← getEnv
  let mut out : Array String := #[]
  let mut ty : Std.HashMap Name (Array String) := {}
  let mut va : Std.HashMap Name (Array String) := {}
  for (n, ci) in env.constants.toList do
    if !(`L4YAML).isPrefixOf n || n.isInternalDetail then continue
    let (t, v) := uses ci
    for tg in targets do
      if n == tg then continue
      if t.contains tg then ty := ty.insert tg ((ty.getD tg #[]).push (short n))
      else if v.contains tg then va := va.insert tg ((va.getD tg #[]).push (short n))
  let rows := targets.map fun t =>
    s!"{short t}: type[{(ty.getD t #[]).size}]={(ty.getD t #[]).qsort (· < ·)} value[{(va.getD t #[]).size}]={(va.getD t #[]).qsort (· < ·)}"
  out := out ++ rows.toArray
  let mut hits : Array String := #[]
  for (leaf, p) in L4YAML.Tests.Guards.IffGapCensus.leafPayers do
    let r := closure env p
    let got := targets.filter r.contains
    if !got.isEmpty then hits := hits.push s!"{leaf}:{got.map short}"
  out := out.push s!"payers={L4YAML.Tests.Guards.IffGapCensus.leafPayers.length} reaching a target={hits.size} {hits}"
  -- the sites of the eight constructors, by function
  let some (.inductInfo ii) := env.find? ``ScanError | throwError "no ScanError"
  let r := reach env ``L4YAML.Scanner.scan
  let mut sites : Array String := #[]
  for k in [2, 3, 4, 5, 6, 14, 20, 23] do
    let c := ii.ctors[k]!
    let fs := r.filterMap fun (n, m) => if m.getD c 0 > 0 then some s!"{n}:{m.getD c 0}" else none
    sites := sites.push s!"{k} {c.components.getLast!}: {fs.qsort (· < ·)}"
  out := out ++ sites
  let callers := r.filterMap fun (n, m) =>
    if m.contains ``L4YAML.Scanner.scanDoubleQuoted then some n.toString else none
  out := out.push s!"callers of scanDoubleQuoted on the path: {callers.qsort (· < ·)}"
  -- axioms
  let mut ax : Array String := #[]
  for n in [``L4YAML.Tests.Guards.QuoteReadingAt.quoteReadingAt, ``L4YAML.Tests.Guards.DoubleQuotedWalk.QuoteReadingAt.reading,
      ``L4YAML.Tests.Guards.QuotedSites.site_4, ``L4YAML.Tests.Guards.DoubleQuotedWalk.site_2,
      ``L4YAML.Tests.Guards.DoubleQuotedWalk.site_3, ``L4YAML.Tests.Guards.DoubleQuotedWalk.site_5,
      ``L4YAML.Tests.Guards.DoubleQuotedWalk.site_6, ``L4YAML.Tests.Guards.DoubleQuotedWalk.site_23] do
    let a ← Lean.collectAxioms n
    let std := [``propext, ``Classical.choice, ``Quot.sound]
    let nd := a.filter fun x => (x.toString.splitOn "native_decide").length > 1
    let other := a.filter fun x => !std.contains x && !nd.contains x
    ax := ax.push s!"{short n}: standard={(a.filter std.contains).size} native_decide={nd.size} other={other}"
  out := out ++ ax
  if out.toList != expectedQuoteSites then
    throwError "QuoteSitesPrice moved.\ngot:\n{repr out.toList}"

/-! ## The connection, stated and not proved -/

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf scanSeed)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.IffGapCensus
open L4YAML.Tests.Guards.DoubleQuotedWalk (SiteUnraised)

/-- OPEN: a scan refused with a constructor of `ks` stopped at the dispatch of a `"`.  STATED, not proved; the rows
below refute it at `ks` holding 2, 14, 20 or 23. -/
def QuoteSiteOf (ks : List Nat) : Prop := ∀ i e, scan i = .error e → e.ctorIdx ∈ ks →
  ∃ s p, ScanPrefix i s ∧ scanNextToken_preprocess s = .ok (some (p, '"')) ∧
    scanNextToken_dispatchContent (adOf p) '"' = .error e

/-- What a `scans` leaf of a double-quoted constructor asks of its sites.  STATED, not proved; nothing takes it. -/
def Connect (k : Nat) : Prop := OwedSeed → OwedStepFree → QuoteSiteOf [k] → SiteUnraised k → ScansAt k

/-- the state a scan is refused at, and the error -/
def stopAt : Nat → ScannerState → Option (ScannerState × ScanError)
  | 0, _ => none
  | n + 1, s => match scanNextToken s with
    | .error e => some (s, e)
    | .ok none => none
    | .ok (some t) => stopAt n t

/-- `QuoteSiteOf`'s conclusion at one input, by constructor index: 0 no refusal with `k`, 1 refused with `k` at the
dispatch of `c`, 2 refused with `k` elsewhere -/
def row (c : Char) (i : String) (k : Nat) : Nat :=
  match scan i, stopAt (4 * (i.utf8ByteSize + 1)) (scanSeed i) with
  | .error e, some (s, e') =>
    if e.ctorIdx != k || e'.ctorIdx != k then 0 else
    match scanNextToken_preprocess s with
    | .ok (some (p, c')) =>
      if c' == c && (match scanNextToken_dispatchContent (adOf p) c with | .error e'' => e''.ctorIdx == k | _ => false)
      then 1 else 2
    | _ => 2
  | _, _ => 0

def rows : List (Nat × String) :=
  [(4, "\"\\q\""), (4, "[ \"\\q\" ]"), (4, "a: \"\\q\""), (4, "&a \"\\q\""), (4, "- \"\\q\""), (4, "--- \"\\q\""),
   (4, "{\"\\q\": 1}"), (4, "? \"\\q\""), (4, "a:\n  - !t \"\\q\""),
   (5, "\"\\x1\""), (5, "\"\\u12\""), (5, "[\"\\U1234\"]"), (6, "\"\\UFFFFFFFF\""), (6, "\"\\uD800\""), (6, "a: \"\\U00110000\""),
   (3, "\"\\"), (3, "[\"a\\"), (2, "\"abc"), (2, "'abc"), (2, "a: 'b"), (2, "[\"a"),
   (23, "\"a\x01b\""), (23, "'a\x01b'"), (14, "\"a\n--- b\""), (14, "'a\n--- b'"), (14, "\"a\n... b\""),
   (20, "a:\n  \"b\n c\""), (20, "a:\n  'b\n c'"), (20, "- \"b\nc\""), (20, "- [a\nb]"), (20, "a: [b\nc]"), (20, "- - [a\n b]")]

/-- per row: at `"`, at `'`.  The 17 rows of 3, 4, 5 and 6 read `(1, 2)`; a `(2, _)` row refutes `QuoteSiteOf [k]`:
four at a `'` (2, 2, 23, 14) and three at a plain scalar in flow (20). -/
def expectedRows : List (Nat × Nat) :=
  [(1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2), (1, 2),
   (1, 2), (1, 2), (1, 2), (2, 1), (2, 1), (1, 2), (1, 2), (2, 1), (1, 2), (2, 1), (1, 2), (0, 0), (0, 0), (1, 2), (2, 2),
   (2, 2), (2, 2)]

#guard rows.map (fun (k, i) => (row '"' i k, row '\'' i k)) == expectedRows

end L4YAML.Tests.Guards.QuoteSitesPrice
