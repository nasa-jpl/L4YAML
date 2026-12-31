import Lean
import L4YAML.Proofs.Serialization.TraceOf.Converse
import L4YAML.Proofs.Parser.StreamShapeScan
import Tests.Guards.Proofs.ScanRaised
import Tests.Guards.Proofs.ScanSitesUnraised
import Tests.Guards.Proofs.ScanMarker
import Tests.Guards.Proofs.DirectiveWithoutDocument
import Tests.Guards.Proofs.DuplicateYamlDirective
import Tests.Guards.Proofs.DirectiveLine
import Tests.Guards.Proofs.QuotedSites
import Tests.Guards.Proofs.DoubleQuotedWalk
import Tests.Guards.Proofs.FirstCharReading
import Tests.Guards.Proofs.ParseRaised
import Tests.Guards.Proofs.NestingDepthUnraised
import Tests.Guards.Proofs.UndefinedAliasUnraised
import Tests.Guards.Proofs.DuplicateAnchorUnraised
import Tests.Guards.Proofs.DuplicateTagDirectiveRefused
import Tests.Guards.Proofs.UndeclaredTagHandleRefused
import Tests.Guards.Proofs.ContentOnDocStartLineUnraised
import Tests.Guards.Proofs.PositionalStepAssembly

/-!
# The open fields of 7.7's biconditional (item 569), and their leaves (item 787)

`parse_iff_grammar_of_gap` states `parse_iff_grammar` from `IffGap input`.  What the capstone still
owes is the fields of that structure.  This census reads the field list off the environment and
counts a field PAID when `payers` names a declaration for it; the guard checks that each payer
exists, is not itself stated under `IffGap` or `ConverseGap`, and has no `sorryAx`.  `open` is the
rest: the capstone is unconditional when it reads 0.  The guard does not check that a payer's
statement is the field; that is read at review.

`trace` is ONE leg.  It asks for a single pair `B`, `BF` serving all five fields of `ScanTraceGap`,
so five lemmas proved under different invariants do not pay it (review of PR #418); its payer
gives `∃ B BF, ScanTraceGap B BF input` on a successful scan given either premise of 7.7.
`traceFields` is the size of that structure, a reading without a target: a field added to it makes the one leg larger.

## The leaves (item 787)

A leg moves only when it is proved for every input, so the legs' count did not move while cases
were paid.  The leaves are the legs cut by the refusal that would break them, a closed list:

* `scans.k` (`ScansAt k`), one per constructor of `ScanError`: an input the scanner refuses with
  the `k`-th constructor is not a member whose traces are all well formed;
* `shape.props` (`ShapeProps`), `shape.blocks` (`ShapeBlocks`) and `shape.k` (`ShapeAt k`), one per
  constructor: the filtered tokens of such a member have the parser's shape, by what `parseStream`
  answers on them.  On refused tokens the leaf takes the scan's trace (`∃ B BF, ScanTraceGap B BF
  input`) as a premise since item 840: `iffGap_of_leaves` holds it there from `trace`, and with it
  the leaf is the refusal "such a member is not refused with `k`" (`shapeAt_iff_refusal`).
  `ShapeAtBare k` is the statement without the premise; a proof of it pays the leaf (`shapeAt_of_bare`).  On accepted tokens the shape is cut into two facts about the scanner's output
  (item 815, `shapeAccepted_of_leaves`): no two adjacent anchors or tags, and every block collection
  closed in front of a document boundary;
* `trace` (`TraceAll`): the one leg above, not cut (its five fields share `B`, `BF`).

`verdict` was a fourth leg and a leaf until item 813: one trace per input (`traceOf_det`) gives it
from `trace` (`verdict_of_trace`), so the field left `IffGap`.

`iffGap_of_leaves` proves the list closed: the leaves give `IffGap input` at every input.  A leaf is
PAID when `leafPayers` names a declaration whose type is the leaf's statement (checked here by
`isDefEq`, with no `sorryAx`), and REFUTED when `leafRefuters` names a proof of its negation.  A
refuted leaf stays open: its statement must change before it can be paid.  Item 787 refuted `verdict`
at `?- *x` (the parser's one plain scalar, read by the trace grammar as an explicit key holding the
alias `*x`); PR #649's blank after a block `?` removed that trace and the refuter with it.  Item 889
refuted `scans.9` and `scans.38` at a comment where `%TAG`'s prefix stands; item 890 made the rule's white
run and prefix run maximal, which removed both members and their refuters
(`Tests.AdversarialInstantiation.P890.not_member_38`).
-/

namespace L4YAML.Tests.Guards.IffGapCensus

open Lean Elab Command
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- `(field of `IffGap`, the declaration that proves it for every input)`. -/
def payers : List (String × Name) := []

def expectedFields : String :=
  "IffGap=[scans,trace,shape] ScanTraceGap=[seed,block,flowOpen,flowStep,flowClose]"

def expectedSummary : String := "legs=3 paid=0 open=3 traceFields=5"

run_cmd do
  let env ← getEnv
  let gaps : List Name := [``IffGap, ``ConverseGap]
  let legs := (getStructureFields env ``IffGap).toList.map toString
  let tr := (getStructureFields env ``ScanTraceGap).toList.map toString
  let leaves := legs
  for (f, n) in payers do
    unless leaves.contains f do throwError "IffGapCensus: `{f}` is not a field"
    let some ci := env.find? n | throwError "IffGapCensus: payer `{n}` of `{f}` is not declared"
    if gaps.any fun g => (ci.type.find? (·.isConstOf g)).isSome then
      throwError "IffGapCensus: payer `{n}` of `{f}` is stated under a gap"
    if (← liftCoreM (collectAxioms n)).contains ``sorryAx then
      throwError "IffGapCensus: payer `{n}` of `{f}` depends on `sorryAx`"
  let paid := (leaves.filter fun f => payers.any (·.1 == f)).length
  let gotF := s!"IffGap=[{",".intercalate legs}] ScanTraceGap=[{",".intercalate tr}]"
  let got := s!"legs={legs.length} paid={paid} open={legs.length - paid} traceFields={tr.length}"
  if gotF != expectedFields then
    throwError "IffGapCensus fields moved.\nexpected: {expectedFields}\ngot:      {gotF}"
  if got != expectedSummary then
    throwError "IffGapCensus moved.\nexpected: {expectedSummary}\ngot:      {got}"

/-! ## The leaves -/

open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TokenEvents L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf

/-- `scans` at the refusals of one constructor (by `ScanError.ctorIdx`). -/
def ScansAt (k : Nat) : Prop :=
  ∀ input e, scan input = .error e → e.ctorIdx = k →
    ¬ (ExactSurfaceLanguage input ∧ TraceWellFormed input)

/-- `shape` at the tokens the parser accepts. -/
def ShapeAccepted : Prop :=
  ∀ input tokens docs, scanFiltered input = .ok tokens → parseStream tokens = .ok docs →
    ExactSurfaceLanguage input → TraceWellFormed input → TokenGrammar tokens

/-- Accepted tokens of a member hold no two adjacent anchors and no two adjacent tags. -/
def ShapeProps : Prop :=
  ∀ input tokens docs, scanFiltered input = .ok tokens → parseStream tokens = .ok docs →
    ExactSurfaceLanguage input → TraceWellFormed input → L4YAML.Proofs.StreamShape.PropsShaped tokens

/-- Accepted tokens of a member close every block collection in front of a document boundary. -/
def ShapeBlocks : Prop :=
  ∀ input tokens docs, scanFiltered input = .ok tokens → parseStream tokens = .ok docs →
    ExactSurfaceLanguage input → TraceWellFormed input → L4YAML.Proofs.StreamShape.BlocksClosed tokens

/-- Item 815: the two scanner facts give `shape` at the tokens the parser accepts. -/
lemma shapeAccepted_of_leaves (hP : ShapeProps) (hB : ShapeBlocks) : ShapeAccepted :=
  fun input tokens docs hs hp hm hw =>
    L4YAML.Proofs.StreamShape.tokenGrammar_of_parseStream (hP input tokens docs hs hp hm hw)
      (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_DirectivesClosed input tokens hs)
      (hB input tokens docs hs hp hm hw)
      (L4YAML.Proofs.StreamShape.scanFiltered_StreamEndLast input tokens hs) hp

/-- `shape.props` paid: the scanner's pending-repeat invariant, for every input. -/
lemma shapeProps : ShapeProps :=
  fun input tokens _ hs _ _ _ => L4YAML.Proofs.StreamShape.scanFiltered_PropsShaped input tokens hs

/-- `shape.blocks` paid: the scanner's balance invariant, for every input. -/
lemma shapeBlocks : ShapeBlocks :=
  fun input tokens _ hs _ _ _ => L4YAML.Proofs.StreamShape.scanFiltered_BlocksClosed input tokens hs

/-- `shape` at the tokens the parser accepts holds for every input (items 815, 819, 821). -/
lemma shapeAccepted : ShapeAccepted :=
  fun _ _ _ hs hp _ _ => L4YAML.Proofs.StreamShape.tokenGrammar_of_scan_accepted hs hp

/-- `shape` at the tokens the parser refuses with one constructor, without the scan's trace: the
leaf's statement before item 840.  It is not a leaf; a proof of it pays the leaf (`shapeAt_of_bare`). -/
def ShapeAtBare (k : Nat) : Prop :=
  ∀ input tokens e, scanFiltered input = .ok tokens → parseStream tokens = .error e → e.ctorIdx = k →
    ExactSurfaceLanguage input → TraceWellFormed input → TokenGrammar tokens

/-- `shape` at the tokens the parser refuses with one constructor, the scan's trace in hand (item 840). -/
def ShapeAt (k : Nat) : Prop :=
  ∀ input tokens e, scanFiltered input = .ok tokens → parseStream tokens = .error e → e.ctorIdx = k →
    (∃ B BF, ScanTraceGap B BF input) → ExactSurfaceLanguage input → TraceWellFormed input → TokenGrammar tokens

/-- Item 840: a leaf proved without the trace pays the restated leaf; the premise is dropped. -/
lemma shapeAt_of_bare {k : Nat} (h : ShapeAtBare k) : ShapeAt k :=
  fun input tokens e hs hp he _ => h input tokens e hs hp he

/-- `trace` at every input. -/
def TraceAll : Prop :=
  ∀ input tokens, scan input = .ok tokens →
    ((∃ docs, parseYaml input = .ok docs) ∨ (ExactSurfaceLanguage input ∧ TraceWellFormed input)) →
    ∃ B BF, ScanTraceGap B BF input

/-- The number of constructors of `ScanError`; the guard below reads it off the environment. -/
def errorCtors : Nat := 47

lemma ctorIdx_lt (e : ScanError) : e.ctorIdx < errorCtors := by
  cases e <;> exact Nat.le_of_ble_eq_true rfl

/-- **The list is closed**: the leaves give the gap at every input. -/
lemma iffGap_of_leaves (hs : ∀ k, k < errorCtors → ScansAt k) (hpr : ShapeProps) (hbl : ShapeBlocks)
    (hp : ∀ k, k < errorCtors → ShapeAt k) (ht : TraceAll) (input : String) :
    IffGap input where
  scans hm hw := by
    cases h : scan input with
    | ok t => exact ⟨t, rfl⟩
    | error e => exact absurd ⟨hm, hw⟩ (hs _ (ctorIdx_lt e) input e h rfl)
  trace tokens h hd := ht input tokens h hd
  shape hm hw tokens h := by
    cases hq : parseStream tokens with
    | ok docs => exact shapeAccepted_of_leaves hpr hbl input tokens docs h hq hm hw
    | error e =>
      cases hsc : scan input with
      | error e' => simp [scanFiltered, hsc] at h
      | ok raw =>
        exact hp _ (ctorIdx_lt e) input tokens e h hq rfl (ht input raw hsc (.inr ⟨hm, hw⟩)) hm hw

/-- Item 788: a constructor `scan` does not return has no case, so its `scans` leaf holds. -/
lemma scansAt_of_unraised {k : Nat} (hk : ∀ e : ScanError, ScanRaised.Raised e → e.ctorIdx ≠ k) :
    ScansAt k :=
  fun _ e hs he => (hk e (ScanRaised.raised hs) he).elim

lemma scansAt_8 : ScansAt 8 := scansAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma scansAt_11 : ScansAt 11 := scansAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma scansAt_27 : ScansAt 27 := scansAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma scansAt_28 : ScansAt 28 := scansAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma scansAt_29 : ScansAt 29 := scansAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma scansAt_31 : ScansAt 31 := scansAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma scansAt_39 : ScansAt 39 := scansAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
/-- Item 836: `sameLineExplicitValue` has a raise site and no scan reaches it (`ScanKeyUp`). -/
lemma scansAt_43 : ScansAt 43 := scansAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)

/-- Item 899: `trailingContentAfterDocEnd` has one raise site, behind a `...` the grammar reads as a marker
    whose line then ends (`ScanMarker.member_15`, off `OwedHere.traceOf_marker`). -/
lemma scansAt_15 : ScansAt 15 := fun _ _ hs he hm => ScanMarker.member_15 hm.1 hs he
/-- `scans.13` paid (item 905): behind a directive a member's text holds a further directive or its `---`
(`DirectiveWithoutDocument.member_13`, off `PrologReading.reading_of_prefix`). -/
lemma scansAt_13 : ScansAt 13 := fun _ _ hs he hm => DirectiveWithoutDocument.member_13 hm.1 hs he
/-- `scans.10` paid (item 907): the raise stands at a `%YAML` with one read, and the reading's run behind a
`%YAML` holds no other (`DuplicateYamlDirective.member_10`, off `PrologReading.reading_of_prefix`). -/
lemma scansAt_10 : ScansAt 10 := fun _ _ hs he hm => DuplicateYamlDirective.member_10 hm.1 hs he
/-- Item 908: the handle run of a `%TAG` line the grammar reads is the scanner's and has one of `[89]`'s three shapes
(`DirectiveLine.member_37`, off `DirectiveLine.line_at`). -/
lemma scansAt_37 : ScansAt 37 := fun _ _ hs he hm => DirectiveLine.member_37 hm.1 hs he
/-- Item 908: the tail of a `%YAML` or `%TAG` line the grammar reads passes the scanner's check, and its version parts
are not empty (`DirectiveLine.member_9`). -/
lemma scansAt_9 : ScansAt 9 := fun _ _ hs he hm => DirectiveLine.member_9 hm.1 hs he

/-- Item 825: a constructor `parseStream` does not return has no case, so its `shape` leaf holds. -/
lemma shapeAt_of_unraised {k : Nat} (hk : ∀ e : ScanError, ParseRaised.Raised e → e.ctorIdx ≠ k) :
    ShapeAt k :=
  fun _ _ e _ hp he => (hk e (ParseRaised.raised hp) he).elim

lemma shapeAt_0 : ShapeAt 0 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_1 : ShapeAt 1 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_2 : ShapeAt 2 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_3 : ShapeAt 3 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_4 : ShapeAt 4 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_5 : ShapeAt 5 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_6 : ShapeAt 6 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_7 : ShapeAt 7 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_8 : ShapeAt 8 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_9 : ShapeAt 9 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_10 : ShapeAt 10 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_12 : ShapeAt 12 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_13 : ShapeAt 13 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_14 : ShapeAt 14 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_15 : ShapeAt 15 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_16 : ShapeAt 16 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_17 : ShapeAt 17 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_18 : ShapeAt 18 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_19 : ShapeAt 19 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_20 : ShapeAt 20 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_21 : ShapeAt 21 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_22 : ShapeAt 22 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_23 : ShapeAt 23 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_24 : ShapeAt 24 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_25 : ShapeAt 25 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_26 : ShapeAt 26 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
/-- `shape.28` paid (item 1038): `nestingDepthExceeded` is raised at fuel 0, and the fuel `parseDocument` hands
`parseNode` is three units a token and more (`NestingDepthUnraised.unraised`); no premise on the array is read. -/
lemma shapeAt_28 : ShapeAt 28 := fun _ _ _ _ hp he => (NestingDepthUnraised.unraised hp he).elim
lemma shapeAt_29 : ShapeAt 29 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
/-- `shape.31` paid (item 833): `duplicateAnchor` needs two adjacent anchors, which no scan has. -/
lemma shapeAt_31 : ShapeAt 31 :=
  shapeAt_of_bare fun input tokens _ hs hp he _ _ =>
    (DuplicateAnchorUnraised.unraised (L4YAML.Proofs.StreamShape.scanFiltered_PropsShaped input tokens hs) hp he).elim
/-- `shape.32` paid (item 861): `contentOnDocumentStartLine` needs a block start on its `---`'s line
(`ContentOnDocStartLineUnraised.raised`), which no scan has (`PositionalStepProofs.docStartFact`). -/
lemma shapeAt_32 : ShapeAt 32 :=
  shapeAt_of_bare fun input tokens _ hs hp he _ _ => by
    obtain ⟨d, hd, hn⟩ := ContentOnDocStartLineUnraised.raised
      (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_TagUsesShaped input tokens hs)
      (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_DirectivesClosed input tokens hs) hp he
    exact (hn (PositionalStepProofs.docStartFact input tokens hs d hd)).elim
lemma shapeAt_33 : ShapeAt 33 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_34 : ShapeAt 34 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_35 : ShapeAt 35 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_37 : ShapeAt 37 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_38 : ShapeAt 38 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_40 : ShapeAt 40 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_42 : ShapeAt 42 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_43 : ShapeAt 43 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_44 : ShapeAt 44 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_45 : ShapeAt 45 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)
lemma shapeAt_46 : ShapeAt 46 := shapeAt_of_unraised (by intro e h; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl)

/-- Item 832: with the scan's trace in hand, a refused token array of an input whose traces are well
formed never has the parser's shape (`parseStream_accepts`, read backwards).  So at such an input no
`ShapeAt k` of a raised constructor holds by its conclusion: each is the refusal "a member with
well-formed traces is not refused with `k`". -/
lemma refused_not_tokenGrammar {input : String} {tokens : Array (Positioned YamlToken)} {e : ScanError}
    (hs : scanFiltered input = .ok tokens) (hp : parseStream tokens = .error e)
    (ht : ∃ B BF, ScanTraceGap B BF input) (hw : TraceWellFormed input) : ¬ TokenGrammar tokens := by
  intro hg
  obtain ⟨B, BF, gt⟩ := ht
  cases h : scan input with
  | error e' => simp [scanFiltered, h] at hs
  | ok raw =>
    have hf : tokens = raw.filter fun t => t.val != .placeholder := by
      simpa [scanFiltered, h] using hs.symm
    subst hf
    have h_state : L4YAML.Proofs.TokenGrammar.TokenStateOk (raw.filter fun t => t.val != .placeholder) := by
      unfold L4YAML.Proofs.TokenGrammar.TokenStateOk
      rw [tokenEvents_filter_placeholder]
      exact hw _ (scan_trace_of_gap input raw gt h)
    obtain ⟨docs, hd⟩ := L4YAML.Proofs.TokenGrammar.parseStream_accepts _ hg h_state
    rw [hd] at hp
    exact nomatch hp

/-- Item 840: with `trace` paid the restated leaf gives the statement without the premise, so the
two agree where `iffGap_of_leaves` uses them. -/
lemma shapeAtBare_of_shapeAt {k : Nat} (ht : TraceAll) (h : ShapeAt k) : ShapeAtBare k := by
  intro input tokens e hs hp he hm hw
  cases hsc : scan input with
  | error e' => simp [scanFiltered, hsc] at hs
  | ok raw => exact h input tokens e hs hp he (ht input raw hsc (.inr ⟨hm, hw⟩)) hm hw

/-- Items 832, 840: the restated leaf is the refusal under the scan's trace, "a member with well-formed
traces is not refused with `k`" (`refused_not_tokenGrammar` for the converse). -/
lemma shapeAt_iff_refusal {k : Nat} :
    ShapeAt k ↔ ∀ input tokens e, scanFiltered input = .ok tokens → parseStream tokens = .error e →
      e.ctorIdx = k → (∃ B BF, ScanTraceGap B BF input) → ExactSurfaceLanguage input →
      TraceWellFormed input → False :=
  ⟨fun h input tokens e hs hp he ht hm hw =>
      refused_not_tokenGrammar hs hp ht hw (h input tokens e hs hp he ht hm hw),
    fun h input tokens e hs hp he ht hm hw => (h input tokens e hs hp he ht hm hw).elim⟩

/-- Item 832: the refusal under the scan's trace pays `ShapeAt k`. -/
lemma shapeAt_of_refusal {k : Nat}
    (h : ∀ input tokens e, scanFiltered input = .ok tokens → parseStream tokens = .error e → e.ctorIdx = k →
      (∃ B BF, ScanTraceGap B BF input) → ExactSurfaceLanguage input → TraceWellFormed input → False) :
    ShapeAt k := shapeAt_iff_refusal.2 h

/-- `shape.11` paid (item 841): a scan refused with `duplicateTagDirective` fails the state check
(`DuplicateTagDirectiveRefused.refused`), which the scan's trace, well formed, passes. -/
lemma shapeAt_11 : ShapeAt 11 :=
  shapeAt_of_refusal fun input tokens e hs hp he ht _ hw => by
    obtain ⟨B, BF, gt⟩ := ht
    cases h : scan input with
    | error e' => simp [scanFiltered, h] at hs
    | ok raw =>
      have hr := DuplicateTagDirectiveRefused.refused
        (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_TagUsesShaped input tokens hs)
        (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_DirectivesClosed input tokens hs) hp he
      have hf : tokens = raw.filter fun t => t.val != .placeholder := by
        simpa [scanFiltered, h] using hs.symm
      subst hf
      rw [tokenEvents_filter_placeholder] at hr
      have hc := (serializationWellFormed_iff_check _).1 (hw _ (scan_trace_of_gap input raw gt h))
      rw [hc] at hr
      exact nomatch hr

/-- `shape.39` paid (item 844): a scan refused with `undeclaredTagHandle` fails the state check
(`UndeclaredTagHandleRefused.refused`), which the scan's trace, well formed, passes. -/
lemma shapeAt_39 : ShapeAt 39 :=
  shapeAt_of_refusal fun input tokens e hs hp he ht _ hw => by
    obtain ⟨B, BF, gt⟩ := ht
    cases h : scan input with
    | error e' => simp [scanFiltered, h] at hs
    | ok raw =>
      have hr := UndeclaredTagHandleRefused.refused
        (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_TagUsesShaped input tokens hs)
        (L4YAML.Proofs.Serialization.ScannerShape.scanFiltered_DirectivesClosed input tokens hs) hp he
      have hf : tokens = raw.filter fun t => t.val != .placeholder := by
        simpa [scanFiltered, h] using hs.symm
      subst hf
      rw [tokenEvents_filter_placeholder] at hr
      have hc := (serializationWellFormed_iff_check _).1 (hw _ (scan_trace_of_gap input raw gt h))
      rw [hc] at hr
      exact nomatch hr

/-- `shape.41` paid (item 1046): the scan's trace, well formed, passes the state check, so each alias of the
scan stands behind an anchor of its name with no document marker between (`UndefinedAliasUnraised.marked_of_check`),
and such an array of the scanner's two shapes is not refused with `undefinedAlias` (`unraised`). -/
lemma shapeAt_41 : ShapeAt 41 :=
  shapeAt_of_refusal fun input tokens e hs hp he ht _ hw => by
    obtain ⟨B, BF, gt⟩ := ht
    cases h : scan input with
    | error e' => simp [scanFiltered, h] at hs
    | ok raw =>
      have hf : tokens = raw.filter fun t => t.val != .placeholder := by
        simpa [scanFiltered, h] using hs.symm
      have hc := (serializationWellFormed_iff_check _).1 (hw _ (scan_trace_of_gap input raw gt h))
      rw [← tokenEvents_filter_placeholder, ← hf] at hc
      exact UndefinedAliasUnraised.scan_unraised hs hc hp he

/-- Item 1046: the payers of `shape.39` and `shape.41` are stated as `ShapeAt 39` and `ShapeAt 41`, one
definition at two constructors, so the premises of the two are the same list; unfolded once, by `rfl`. -/
example : ShapeAt 41 = ∀ input tokens e, scanFiltered input = .ok tokens → parseStream tokens = .error e →
    e.ctorIdx = 41 → (∃ B BF, ScanTraceGap B BF input) → ExactSurfaceLanguage input → TraceWellFormed input →
    TokenGrammar tokens := rfl
open Lean in
run_cmd do
  let env ← getEnv
  for (n, k) in [(``shapeAt_39, 39), (``shapeAt_41, 41)] do
    let some ci := env.find? n | throwError "IffGapCensus: `{n}` is not declared"
    unless ci.type == mkApp (mkConst ``ShapeAt) (mkNatLit k) do
      throwError "IffGapCensus: `{n}` is not stated as `ShapeAt {k}`: {ci.type}"

/-- Item 840: on a paid leaf the two statements agree, by the same term. -/
example : ShapeAtBare 0 ∧ ShapeAt 0 :=
  ⟨fun _ _ e _ hp he => absurd he (by have h := ParseRaised.raised hp; cases e <;> first | exact h.elim | exact Nat.ne_of_beq_eq_false rfl),
    shapeAt_0⟩

/-- `(leaf, the declaration whose type is the leaf's statement)`. -/
def leafPayers : List (String × Name) :=
  [("scans.8", ``scansAt_8), ("scans.9", ``scansAt_9), ("scans.10", ``scansAt_10), ("scans.11", ``scansAt_11), ("scans.13", ``scansAt_13), ("scans.15", ``scansAt_15),
   ("scans.27", ``scansAt_27), ("scans.28", ``scansAt_28),
   ("scans.29", ``scansAt_29), ("scans.31", ``scansAt_31), ("scans.37", ``scansAt_37), ("scans.39", ``scansAt_39), ("scans.43", ``scansAt_43),
   ("shape.props", ``shapeProps), ("shape.blocks", ``shapeBlocks),
   ("shape.0", ``shapeAt_0), ("shape.1", ``shapeAt_1), ("shape.2", ``shapeAt_2), ("shape.3", ``shapeAt_3),
   ("shape.4", ``shapeAt_4), ("shape.5", ``shapeAt_5), ("shape.6", ``shapeAt_6), ("shape.7", ``shapeAt_7),
   ("shape.8", ``shapeAt_8), ("shape.9", ``shapeAt_9), ("shape.10", ``shapeAt_10), ("shape.11", ``shapeAt_11),
   ("shape.12", ``shapeAt_12),
   ("shape.13", ``shapeAt_13), ("shape.14", ``shapeAt_14), ("shape.15", ``shapeAt_15), ("shape.16", ``shapeAt_16),
   ("shape.17", ``shapeAt_17), ("shape.18", ``shapeAt_18), ("shape.19", ``shapeAt_19), ("shape.20", ``shapeAt_20),
   ("shape.21", ``shapeAt_21), ("shape.22", ``shapeAt_22), ("shape.23", ``shapeAt_23), ("shape.24", ``shapeAt_24),
   ("shape.25", ``shapeAt_25), ("shape.26", ``shapeAt_26), ("shape.28", ``shapeAt_28), ("shape.29", ``shapeAt_29), ("shape.31", ``shapeAt_31),
   ("shape.32", ``shapeAt_32),
   ("shape.33", ``shapeAt_33),
   ("shape.34", ``shapeAt_34), ("shape.35", ``shapeAt_35), ("shape.37", ``shapeAt_37), ("shape.38", ``shapeAt_38),
   ("shape.39", ``shapeAt_39),
   ("shape.40", ``shapeAt_40), ("shape.41", ``shapeAt_41), ("shape.42", ``shapeAt_42), ("shape.43", ``shapeAt_43), ("shape.44", ``shapeAt_44),
   ("shape.45", ``shapeAt_45), ("shape.46", ``shapeAt_46)]

/-- `(leaf, the declaration that proves its negation)`. -/
def leafRefuters : List (String × Name) := []

def expectedLeaves : String :=
  "leaves=97 paid=59 open=38 refuted=0 scans=13/47 shape=46/49 trace=0/1"

open Meta in
run_cmd do
  let env ← getEnv
  let some (.inductInfo ii) := env.find? ``ScanError | throwError "IffGapCensus: no `ScanError`"
  let n := ii.ctors.length
  if n != errorCtors then
    throwError "IffGapCensus: `errorCtors` is {errorCtors}, `ScanError` has {n} constructors"
  let ks := List.range n
  let leaves : List (String × String × Expr) :=
    ks.map (fun k => (s!"scans.{k}", "scans", mkApp (mkConst ``ScansAt) (mkNatLit k))) ++
    [("shape.props", "shape", mkConst ``ShapeProps), ("shape.blocks", "shape", mkConst ``ShapeBlocks)] ++
    ks.map (fun k => (s!"shape.{k}", "shape", mkApp (mkConst ``ShapeAt) (mkNatLit k))) ++
    [("trace", "trace", mkConst ``TraceAll)]
  let stated (tag : String) (l : String) (d : Name) (neg : Bool) : CommandElabM Unit := do
    let some (_, _, p) := leaves.find? (·.1 == l) | throwError "IffGapCensus: `{l}` is not a leaf"
    let some ci := env.find? d | throwError "IffGapCensus: {tag} `{d}` of `{l}` is not declared"
    let want := if neg then mkApp (mkConst ``Not) p else p
    unless ← liftTermElabM (isDefEq ci.type want) do
      throwError "IffGapCensus: {tag} `{d}` does not state `{l}`"
    if (← liftCoreM (collectAxioms d)).contains ``sorryAx then
      throwError "IffGapCensus: {tag} `{d}` of `{l}` depends on `sorryAx`"
  for (l, d) in leafPayers do stated "payer" l d false
  for (l, d) in leafRefuters do stated "refuter" l d true
  if let some (l, _) := leafPayers.find? fun (l, _) => leafRefuters.any (·.1 == l) then
    throwError "IffGapCensus: `{l}` is both paid and refuted"
  let paidOf (leg : String) := (leaves.filter fun (l, g, _) => g == leg && leafPayers.any (·.1 == l)).length
  let ofLeg (leg : String) := (leaves.filter (·.2.1 == leg)).length
  let paid := (leaves.filter fun (l, _, _) => leafPayers.any (·.1 == l)).length
  let refuted := (leaves.filter fun (l, _, _) => leafRefuters.any (·.1 == l)).length
  let per := " ".intercalate (["scans", "shape", "trace"].map fun g => s!"{g}={paidOf g}/{ofLeg g}")
  let got := s!"leaves={leaves.length} paid={paid} open={leaves.length - paid} refuted={refuted} {per}"
  if got != expectedLeaves then
    throwError "IffGapCensus leaves moved.\nexpected: {expectedLeaves}\ngot:      {got}"

end L4YAML.Tests.Guards.IffGapCensus
