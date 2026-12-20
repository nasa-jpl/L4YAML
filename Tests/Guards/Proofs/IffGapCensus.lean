import Lean
import L4YAML.Proofs.Serialization.TraceOf.Converse

/-!
# The open fields of 7.7's biconditional (item 569), and their leaves (item 787)

`parse_iff_grammar_of_gap` states `parse_iff_grammar` from `IffGap input`.  What the capstone still
owes is the fields of that structure.  This census reads the field list off the environment and
counts a field PAID when `payers` names a declaration for it; the guard checks that each payer
exists, is not itself stated under `IffGap` or `ConverseGap`, and has no `sorryAx`.  `open` is the
rest: the capstone is unconditional when it reads 0.  The guard does not check that a payer's
statement is the field; that is read at review.

`trace` is ONE leg.  It asks for a single pair `B`, `BF` serving all six fields of `ScanTraceGap`,
so six lemmas proved under different invariants do not pay it (review of PR #418); its payer
gives `∃ B BF, ScanTraceGap B BF input` on a successful scan given either premise of 7.7.
`traceFields` is the size of that structure, a reading without a target: a field added to it makes the one leg larger.

## The leaves (item 787)

A leg moves only when it is proved for every input, so the legs' count did not move while cases
were paid.  The leaves are the legs cut by the refusal that would break them, a closed list:

* `scans.k` (`ScansAt k`), one per constructor of `ScanError`: an input the scanner refuses with
  the `k`-th constructor is not a member whose traces are all well formed;
* `shape.accepted` (`ShapeAccepted`) and `shape.k` (`ShapeAt k`), one per constructor: the filtered
  tokens of such a member have the parser's shape, by what `parseStream` answers on them;
* `trace` (`TraceAll`): the one leg above, not cut (its six fields share `B`, `BF`);
* `verdict` (`VerdictAll`).

`iffGap_of_leaves` proves the list closed: the leaves give `IffGap input` at every input.  A leaf is
PAID when `leafPayers` names a declaration whose type is the leaf's statement (checked here by
`isDefEq`, with no `sorryAx`), and REFUTED when `leafRefuters` names a proof of its negation.  A
refuted leaf stays open: its statement must change before it can be paid.  `not_verdict` refutes
`verdict` at `?- *x`, which the parser accepts as one plain scalar and the trace grammar also reads
as an explicit key holding the alias `*x`; the capstone's biconditional is false there (`not_iff`).
-/

namespace L4YAML.Tests.Guards.IffGapCensus

open Lean Elab Command
open L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- `(field of `IffGap`, the declaration that proves it for every input)`. -/
def payers : List (String × Name) := []

def expectedFields : String :=
  "IffGap=[scans,trace,shape,verdict] ScanTraceGap=[seed,block,flowOpen,flowStep,flowClose,finish]"

def expectedSummary : String := "legs=4 paid=0 open=4 traceFields=6"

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

/-- `shape` at the tokens the parser refuses with one constructor. -/
def ShapeAt (k : Nat) : Prop :=
  ∀ input tokens e, scanFiltered input = .ok tokens → parseStream tokens = .error e → e.ctorIdx = k →
    ExactSurfaceLanguage input → TraceWellFormed input → TokenGrammar tokens

/-- `trace` at every input. -/
def TraceAll : Prop :=
  ∀ input tokens, scan input = .ok tokens →
    ((∃ docs, parseYaml input = .ok docs) ∨ (ExactSurfaceLanguage input ∧ TraceWellFormed input)) →
    ∃ B BF, ScanTraceGap B BF input

/-- `verdict` at every input. -/
def VerdictAll : Prop :=
  ∀ input tokens ev, scan input = .ok tokens → (∃ docs, parseYaml input = .ok docs) →
    SerializationWellFormed (tokenEvents tokens) → TraceOf input ev → SerializationWellFormed ev

/-- The number of constructors of `ScanError`; the guard below reads it off the environment. -/
def errorCtors : Nat := 47

lemma ctorIdx_lt (e : ScanError) : e.ctorIdx < errorCtors := by
  cases e <;> exact Nat.le_of_ble_eq_true rfl

/-- **The list is closed**: the leaves give the gap at every input. -/
lemma iffGap_of_leaves (hs : ∀ k, k < errorCtors → ScansAt k) (ha : ShapeAccepted)
    (hp : ∀ k, k < errorCtors → ShapeAt k) (ht : TraceAll) (hv : VerdictAll) (input : String) :
    IffGap input where
  scans hm hw := by
    cases h : scan input with
    | ok t => exact ⟨t, rfl⟩
    | error e => exact absurd ⟨hm, hw⟩ (hs _ (ctorIdx_lt e) input e h rfl)
  trace tokens h hd := ht input tokens h hd
  shape hm hw tokens h := by
    cases hq : parseStream tokens with
    | ok docs => exact ha input tokens docs h hq hm hw
    | error e => exact hp _ (ctorIdx_lt e) input tokens e h hq rfl hm hw
  verdict tokens ev h hd hw ht' := hv input tokens ev h hd hw ht'

/-! ### `verdict` refuted at `?- *x` -/

namespace Refuted

abbrev p0 : SurfPos := ⟨['?', '-', ' ', '*', 'x'], 0⟩
abbrev p1 : SurfPos := ⟨['-', ' ', '*', 'x'], 1⟩
abbrev p2 : SurfPos := ⟨[' ', '*', 'x'], 2⟩
abbrev p3 : SurfPos := ⟨['*', 'x'], 3⟩
abbrev p5 : SurfPos := ⟨[], 5⟩
abbrev ev : List Event := [Event.useAlias "x"]

lemma free : SForbiddenFree p0 p5 := by
  intro pre post hs _ _ hf
  have hc : post.count '-' ≤ 1 ∧ post.count '.' = 0 := by
    have h1 := congrArg (List.count '-') hs
    have h2 := congrArg (List.count '.') hs
    simp [List.count_append] at h1 h2
    omega
  cases hf <;> simp at hc

lemma alias : TFlowNode 2 .flowOut p3 p5 ev :=
  .alias 2 .flowOut p3 p5 _ ⟨SCNsAliasNode.mk _ 3 p5
    (GPlus.mk _ _ _ (GChar.mk 'x' _ 4 (by unfold isNsAnchorChar isNsChar; decide)) (.nil _))
    (fun _ hg => by cases hg), by decide⟩

/-- The explicit-key reading: `?`, then the compact sequence `- *x` as its key. -/
lemma trace : TraceOf "?- *x" ev :=
  ⟨5, .single p0 p0 p5 p5 ev [] (.comments _ _ (.nil _))
    (.some _ _ _ (.bare _ _ _ (.mk _ _ _
      (.blockMap 0 .blockIn 0 p0 p0 p0 p5 [] ev (.none _) (.startOfLine _ _ (.nil _))
        (.single 0 p0 p0 p5 ev (.zero _)
          (.explicitEmpty 0 p0 p1 p5 ev (GLit.mk _ 0) (by decide)
            (.compactSeq 0 .blockOut 0 p1 p1 p5 ev (.zero _)
              (.mk 1 p1 p2 p5 p5 ev [] (GLit.mk _ 1)
                (fun _ hg => by cases hg with | mk _ _ _ hp => exact absurd hp (by unfold isNsChar; decide))
                (.node 1 .blockIn p2 p5 ev
                  (.flowInBlock 2 .blockIn p2 p3 p5 p5 ev
                    (.inline 2 _ _ (.whites _ _ (GPlus.mk _ _ _ (SSWhite.space _ 2) (.nil _))))
                    (by decide) alias
                    (.withComment _ _ _ (.noSep _ _ (.eof 5)) (.nil _))))
                (.nil _ _))))))
      free)))
    (.nil _)⟩

lemma illFormed : ¬ SerializationWellFormed ev := fun h => by
  have := (checkFrom_correct _ _).2 h
  revert this; decide

/-- The scanner and the parser accept `?- *x`, and the scanner's events pass the state check. -/
def accepted : Bool :=
  match scan "?- *x", parseYaml "?- *x" with
  | .ok ts, .ok _ => checkFrom {} (tokenEvents ts)
  | _, _ => false

/-- The biconditional of 7.7 is false at `?- *x`: accepted, with an ill-formed trace. -/
lemma not_iff : ¬ ((∃ docs, parseYaml "?- *x" = .ok docs) ↔
    ExactSurfaceLanguage "?- *x" ∧ TraceWellFormed "?- *x") := fun hi => by
  have h : accepted = true := by native_decide
  unfold accepted at h
  split at h
  · rename_i ts docs hs hp
    exact illFormed ((hi.1 ⟨_, hp⟩).2 ev trace)
  · cases h

end Refuted

/-- `verdict` is false as stated. -/
lemma not_verdict : ¬ VerdictAll := fun hv => by
  have h : Refuted.accepted = true := by native_decide
  unfold Refuted.accepted at h
  split at h
  · rename_i ts docs hs hp
    exact Refuted.illFormed (hv _ ts _ hs ⟨_, hp⟩ ((checkFrom_correct _ _).1 h) Refuted.trace)
  · cases h

/-- `(leaf, the declaration whose type is the leaf's statement)`. -/
def leafPayers : List (String × Name) := []

/-- `(leaf, the declaration that proves its negation)`. -/
def leafRefuters : List (String × Name) := [("verdict", ``not_verdict)]

def expectedLeaves : String :=
  "leaves=97 paid=0 open=97 refuted=1 scans=0/47 shape=0/48 trace=0/1 verdict=0/1"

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
    [("shape.accepted", "shape", mkConst ``ShapeAccepted)] ++
    ks.map (fun k => (s!"shape.{k}", "shape", mkApp (mkConst ``ShapeAt) (mkNatLit k))) ++
    [("trace", "trace", mkConst ``TraceAll), ("verdict", "verdict", mkConst ``VerdictAll)]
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
  let per := " ".intercalate (["scans", "shape", "trace", "verdict"].map fun g => s!"{g}={paidOf g}/{ofLeg g}")
  let got := s!"leaves={leaves.length} paid={paid} open={leaves.length - paid} refuted={refuted} {per}"
  if got != expectedLeaves then
    throwError "IffGapCensus leaves moved.\nexpected: {expectedLeaves}\ngot:      {got}"

end L4YAML.Tests.Guards.IffGapCensus
