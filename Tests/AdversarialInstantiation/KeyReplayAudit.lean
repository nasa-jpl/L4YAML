import Lean
import Tests.AdversarialInstantiation.KeyReplay
import Tests.AdversarialInstantiation.KeyLine
import Tests.Guards.Proofs.PlainSidesCorrected

/-! Item 1026: what the candidate is read against, by build.  (b) `KeySlot` and the delta; (c) the three consumers
with the candidate as a hypothesis; (d) the analogues' lines; the axioms of the item's lemmas.  Nothing here proves
`P1026.Along` or `P1026.AtLanding`. -/

namespace Tests.AdversarialInstantiation.P1026A
open Lean L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed)
open L4YAML.Proofs.KeySlot (KeySlot SlotOf kept_along)
open Tests.AdversarialInstantiation.P1026R (keyOf KeyReplay reached)
open Tests.AdversarialInstantiation.P1026

/-! ## (b) `KeySlot` -/

/-- what is landed: `KeySlot` at every state of a scan, with no hypothesis -/
example {i : String} {s : ScannerState} (path : ScanPrefix i s) : KeySlot s := (kept_along path).keySlot

/-- `KeySlot` is kept by forgetting the saved key, the tokens unchanged: it is not a function of the tokens. -/
lemma keySlot_clear {s : ScannerState} (h : KeySlot s) : KeySlot { s with simpleKey := { possible := false } } :=
  ⟨fun hp => by simp at hp, h.2⟩

/-- the state behind `a` with its key forgotten -/
def cleared : ScannerState := { (P930.steps "a").2 with simpleKey := { possible := false } }

/-- the delta, on a state: after `a` a key is possible and the candidate holds; with the key forgotten `KeySlot`
still holds (`keySlot_clear`), the tokens are the same, and the candidate's conclusion is false -/
example : KeySlot cleared := keySlot_clear (kept_along (P1020.steps_prefix "a").2).keySlot
#guard (P930.steps "a").2.simpleKey.possible && decide (KeyReplay (P930.steps "a").2) &&
  cleared.tokens == (P930.steps "a").2.tokens && !decide (KeyReplay cleared)

/-! ## (c) the consumers, the candidate a hypothesis -/

/-- the skeleton's `example`, over a scan and the fact of the tokens, from the candidate -/
example (h : AtLanding) {input : String} {s p : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ht : keyOf p.tokens = some p.currentPos) :
    p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.offset = p.offset :=
  let h' := saved_of_candidate h path hpre ht
  ⟨h'.2.1, h'.2.2.2⟩

/-- what item 1017's piece 4 (`noColon_saved`) reads of the key: the conclusions of `preprocess_saved_key_post` and
`preprocess_saved_key_offset_post`, from the candidate over the same two hypotheses added -/
example (h : AtLanding) {input : String} {s p : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ht : keyOf p.tokens = some p.currentPos) :
    (p.simpleKey.possible = true ∧ p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.col = p.col) ∧
      p.simpleKey.pos.offset = p.offset :=
  let h' := saved_of_candidate h path hpre ht
  ⟨⟨h'.1, h'.2.1, h'.2.2.1⟩, h'.2.2.2⟩

/-- the same four facts with NO candidate, no scan and no fact of the tokens: the landed lemmas, as the skeleton and
piece 4 use them -/
example {s p : ScannerState} {c : Char} (ha : p.simpleKeyAllowed = true) (hfl : p.inFlow = false)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) :
    (p.simpleKey.possible = true ∧ p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.col = p.col) ∧
      p.simpleKey.pos.offset = p.offset :=
  ⟨L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_post ha hfl hpre,
    L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_offset_post ha hfl hpre⟩

open L4YAML.Surface L4YAML.CharPredicates L4YAML.Proofs.Serialization.TraceOf L4YAML.Tests.Guards.OwedStatement
  L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedAliasRest
  L4YAML.Tests.Guards.OwedStepFacts L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.NodeWalkPrice
  L4YAML.Tests.Guards.PlainTail L4YAML.Tests.Guards.PlainSidesCorrected in
/-- `KeySavedE`, its scanner half rewritten by the candidate: the fold of `s'`'s tokens and the cursor's line -/
example {i : String} {s s' : ScannerState} (h : KeyReplay s') :
    KeySavedE i s s' ↔ ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ → colonEnd r = true →
      ((keyOf s'.tokens).isSome && ((keyOf s'.tokens).getD default).line == s'.line) = true ∧
        ((keyOf s'.tokens).getD default).col = (skipSep (surf i s)).col := by
  unfold KeySavedE keyOk
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => keySaved_iff h _

/-! ## The addition: wording (A), the saved key over the scanner state, against the three callers -/

section WordingA
open Tests.AdversarialInstantiation.P1026L
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (preprocess_saved_key_post preprocess_saved_key_offset_post
  ColonKey)

/-- (1) what item 1017's `noColon_saved` reads of the key (its `hko` and `hkc`), over its own hypotheses, from
`AtSave` -/
example (h : AtSave) {input : String} {s p : ScannerState} {c : Char} (path : ScanPrefix input s)
    (h0 : s.flowLevel = 0) (hp : scanNextToken_preprocess s = .ok (some (p, c))) (ha : p.simpleKeyAllowed = true) :
    p.simpleKey.pos.offset = p.offset ∧ p.simpleKey.pos.col = p.col :=
  have hf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  let h' := h input s p c path hp ha hf
  ⟨h'.2.2.2, h'.2.2.1⟩

/-- (1) the same with NO candidate and no scan: the two landed lemmas, as `noColon_saved` cites them -/
example {s p : ScannerState} {c : Char} (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (ha : p.simpleKeyAllowed = true) :
    p.simpleKey.pos.offset = p.offset ∧ p.simpleKey.pos.col = p.col :=
  have hf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  ⟨preprocess_saved_key_offset_post ha hf hp, (preprocess_saved_key_post ha hf hp).2.2⟩

/-- (2) the skeleton's `example` from `AtSave`: it needs a scan prefix the skeleton does not have; the landed
lemmas ask for none -/
example (h : AtSave) {input : String} {s p : ScannerState} {c : Char} (path : ScanPrefix input s)
    (ha : s.simpleKeyAllowed = true) (hfl : p.inFlow = false) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) :
    p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.offset = p.offset :=
  let h' := h input s p c path hpre (L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono ha hpre) hfl
  ⟨h'.2.1, h'.2.2.2⟩

open L4YAML.Surface L4YAML.CharPredicates L4YAML.Proofs.Serialization.TraceOf L4YAML.Tests.Guards.OwedStatement
  L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedAliasRest
  L4YAML.Tests.Guards.OwedStepFacts L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.NodeWalkPrice
  L4YAML.Tests.Guards.PlainTail L4YAML.Tests.Guards.PlainSidesCorrected in
/-- (2) `KeySavedE` from `Across` and THREE more facts: a key is still possible behind the step, `StaysOnLine`
(item 1022), and the preprocessed column is the surface column the statement names -/
example {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hstep : scanNextToken s = .ok (some s'))
    (ha : p.simpleKeyAllowed = true) (hf : p.inFlow = false) (hk : s'.simpleKey.possible = true)
    (hl : StaysOnLine i s s') (hcol : p.col = (skipSep (surf i s)).col) : KeySavedE i s s' :=
  fun u e r col hu he hc =>
    let h' := keyOk_of_across across path hpre hstep ha hf hk (hl p c u e r col hpre hu he hc)
    ⟨h'.1, h'.2.trans hcol⟩

/-- (3) the `key` side: `ColonKey`, its conclusion, reads the saved key at the preprocessed state in front of the
`:`; where that state has a key allowed outside flow, `AtSave` gives its third disjunct.  Nothing else of the side
is reached: no statement of a preservation exists to compile against. -/
example (h : AtSave) {input : String} {sp : L4YAML.Surface.SurfPos} {sc : ScannerState} (path : ScanPrefix input sc)
    (ha : ∀ p, scanNextToken_preprocess sc = .ok (some (p, ':')) → p.simpleKeyAllowed = true ∧ p.inFlow = false) :
    ColonKey sp sc :=
  fun p _ hp _ => .inr (.inr (.inl (h input sc p ':' path hp (ha p hp).1 (ha p hp).2).2.2.2))

end WordingA

/-! ## (d) the analogues' lines -/

def modOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun ix => env.header.moduleNames[ix.toNat]!).getD .anonymous

/-- per module: its lemmas, and the source lines their declarations span -/
def lemmaLines (ms : List Name) : CoreM (List (Name × Nat × Nat)) := do
  let env ← getEnv
  ms.mapM fun m => do
    let ns := (env.constants.toList.filter fun (n, ci) => ci matches .thmInfo _ && !n.isInternalDetail && modOf env n == m).map (·.1)
    let mut k := 0
    for n in ns do
      if let some r ← findDeclarationRanges? n then k := k + (r.range.endPos.line - r.range.pos.line + 1)
    return (m, ns.length, k)

run_cmd Lean.Elab.Command.liftCoreM do
  let l ← lemmaLines [`L4YAML.Proofs.Scanner.IndentReplay, `L4YAML.Proofs.Scanner.FlowReplay,
    `L4YAML.Proofs.Scanner.KeySlot, `L4YAML.Proofs.Scanner.CursorReplay]
  logInfo m!"LEMMA-LINES {l}"
  unless l.map (·.2) == [(64, 785), (72, 611), (41, 760), (91, 338)] do throwError "item 1026: the analogues' lines moved"

/-! ## the axioms -/

def itemAxioms : CoreM (List (Name × List Name)) := do
  let ns := [``Tests.AdversarialInstantiation.P1026.same_of_tokens, ``Tests.AdversarialInstantiation.P1026.along_steps,
    ``Tests.AdversarialInstantiation.P1026.saved_of_replay, ``Tests.AdversarialInstantiation.P1026.saved_of_candidate,
    ``Tests.AdversarialInstantiation.P1026.keySaved_iff, ``Tests.AdversarialInstantiation.P1026A.keySlot_clear,
    ``Tests.AdversarialInstantiation.P1026L.atSave, ``Tests.AdversarialInstantiation.P1026L.keyOk_of_across,
    ``Tests.AdversarialInstantiation.P1026L.across]
  ns.mapM fun n => do return (n, (← collectAxioms n).toList.toArray.qsort (·.toString < ·.toString) |>.toList)

run_cmd Lean.Elab.Command.liftCoreM do
  let l ← itemAxioms
  let env ← getEnv
  logInfo m!"ITEM-AXIOMS {l}"
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  unless l.all (fun (n, ax) => env.find? n matches some (.thmInfo _) && ax.all std.contains) do
    throwError "item 1026: a lemma is not a lemma or depends on an axiom outside the standard three"
  let here := env.constants.toList.filter fun (n, ci) => ci matches .thmInfo _ && !n.isInternalDetail &&
    ((`Tests.AdversarialInstantiation.P1026).isPrefixOf n || (`Tests.AdversarialInstantiation.P1026A).isPrefixOf n ||
      (`Tests.AdversarialInstantiation.P1026R).isPrefixOf n || (`Tests.AdversarialInstantiation.P1026L).isPrefixOf n)
  unless here.length == 9 do throwError "item 1026: the item holds {here.map (·.1)}, 9 are checked"

end Tests.AdversarialInstantiation.P1026A
