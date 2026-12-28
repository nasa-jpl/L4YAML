module

public import Tests.AdversarialInstantiation.AheadRestRefused
public meta import Tests.AdversarialInstantiation.AheadRestRefused

@[expose] public section

/-!
# Item 1012 — `NoColon`: the four facts on which a line takes no `:`, read at `aheadRest`'s asked rows

Predictions of the library step (the refusal, its two rides, `sideAheadValue` and `sideAheadSeq` over them), written before
any build or reading on the integration base 942e243f:

* L1: the rows repeat the readings of caf3f47c: asked (585, 1830), (3232, 2579), (541, 2306) on `P926.pop`, `two`, `directed`;
  the refused `:` at (0, 495), (0, 576), (0, 372), all at class 2 with one accepted step left; `NoColon` behind the property
  at every asked row and behind the scalar at every refused one.  Each population twice, byte-identical.
* L2: the proof lines written are at most 150 (97 for the pieces and 17 for the two sides in the draft); the library shrinks.
* L3: no statement changes, no caller gains a premise, no `native_decide` is written; `sideAheadSeq`'s axioms are unmoved and
  `sideAheadValue`'s become `sideAheadSeq`'s: 18 more sites, all existing ones.
* L4: no side is paid: `TraceSidesCensus` stays 25 / 21 / 4 and no directed pin moves.  The dead census moves by the added
  declarations; `noColon_prop` has no caller until the side's own proof, so it is counted an orphan.
-/

namespace Tests.AdversarialInstantiation.P1012S
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (NoColon scanSeed PropAheadFree ContentStep ScanPrefix prop_step noColon_prop aheadFree_of_noColon)

instance (s : ScannerState) : Decidable (NoColon s) := by
  unfold NoColon L4YAML.Proofs.StreamAccum.SeqTopKey; exact inferInstance

/-- The pieces composed: behind a second property on the line, a state with one of the four facts still gives the side. -/
lemma ahead_of_second {input : String} {sp : Surface.SurfPos} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (h0 : s.flowLevel = 0) (hn : s.needIndentCheck = false) (ha : s.simpleKeyAllowed = false)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c) (hcc : c = '&' ∨ c = '!')
    (h_ok : scanNextToken s = .ok (some t)) (hln : p.line = s.line) (h : NoColon s) : PropAheadFree sp t := by
  have hk := prop_step h0 hp hc hcc
  refine aheadFree_of_noColon (path.step h_ok) ?_ hk.2.2.1 hk.2.2.2 (noColon_prop path h0 hn ha hp hc hcc h_ok hln h)
  rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2, ← h0,
    ← L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp]; split <;> rfl

/-- The state behind `n` steps of the scan (behind the last, once no step is left). -/
def stateAt (i : String) : Nat → ScannerState
  | 0 => scanSeed i
  | n + 1 => match scanNextToken (stateAt i n) with | .ok (some s) => s | _ => stateAt i n

def nextErr (i : String) (n : Nat) : String :=
  match scanNextToken (stateAt i n) with
  | .error e => toString (repr e) | .ok _ => "ok"

#guard ["a: &x !t b: c", "- &x !t\n!u &y b: c", "--- &x b: c", "\t&x b: c"].zipWith nextErr [5, 6, 3, 2] ==
  ["L4YAML.ScanError.nestedMappingOnLine 0 10", "L4YAML.ScanError.trailingContent 1 0",
    "L4YAML.ScanError.contentOnDocumentStartLine 0 8", "L4YAML.ScanError.tabInIndentation 0 1"]

/-! What the rows evaluate.  `four` decides `StreamBridge.NoColon`, the constant the lemmas state, through the instance
above.  Which steps are asked (`P957.arms`) and the sides of `KeyOwed` are Boolean mirrors, linked to the
stated constants by no lemma as a whole. -/

example (s : ScannerState) : decide (NoColon s) = true ↔ NoColon s := decide_eq_true_iff

/-- The mirror the facts' tables read, at the constant. -/
lemma landingFacts_iff (p : ScannerState) : P1012.landingFacts p ≠ [] ↔ NoColon p := by
  unfold P1012.landingFacts NoColon L4YAML.Proofs.StreamAccum.SeqTopKey
  cases h : p.indents.back? <;> simp [h] <;> grind

#guard ([("a: &x !t b: c", 5), ("- &x !t\n!u &y b: c", 6), ("--- &x b: c", 3), ("\t&x b: c", 2)].map fun (i, n) =>
  decide (NoColon (stateAt i n))) == [true, true, true, true]
#guard ([("&x b: c", 2), ("a:\n  &x b: c", 4)].map fun (i, n) => decide (NoColon (stateAt i n))) == [false, false]

/-- Every asked row: whether `NoColon` holds behind the property and, at a refused `:`, behind the scalar; the outcome. -/
def four : List String → List P1012.Cell := P1012.hist fun r =>
  (P1012.rowsBy (fun s => match scanNextToken s with
    | .ok (some t) => s!"property {decide (NoColon t)}, scalar " ++
      match scanNextToken t with | .ok (some u) => s!"{decide (NoColon u)}" | _ => "none"
    | _ => "no step") r).map fun x =>
    let ps := x.2.splitOn ", "
    if P1012.isRefused x.1 then s!"{x.2} | the `:` refused" else s!"{ps.headD ""} | other"

/-- The cases of what is left: at every asked row the sides of `KeyOwed`, the run's premise, the park, the key. -/
def cases : List String → List P1012.Cell := P1012.hist fun r =>
  (P1012.rows false r).map fun x => " | ".intercalate ((x.2.splitOn " | ").take 3)

#guard (four P1012.pinned).all fun c => c.key == "property true, scalar true | the `:` refused" || c.key == "property true | other"

#guard (cases P1012.pinned).all fun c => (c.key.splitOn " | no clear run | ").length == 2
end Tests.AdversarialInstantiation.P1012S
