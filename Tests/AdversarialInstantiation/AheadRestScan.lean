module

public import Tests.AdversarialInstantiation.AheadRestRefused
public meta import Tests.AdversarialInstantiation.AheadRestRefused

@[expose] public section

/-!
# Item 1012 — `aheadRest` under a successful scan: what the premise adds, and the refusal of the `:`

Predictions, written before any build of this file.  `scan input = .ok tokens` gives that no state of the scan steps to an
error (the coordinator's `step_ok_of_scan`).

* C1: the premise adds nothing at the refused rows: `ColonKey` reads the `:`'s dispatch as a hypothesis, so a dispatch that
  errors gives `ColonKey` with no fact of the scan, and the proof that it errors is owed with the premise or without it.
* C2: the refusal is one lemma at the state behind the scalar, over four facts of it (the value's line, the `---`'s line, the
  sequence's column, a tab before the key), with no premise on where the key was saved; at most 45 lines.
* C3: `PropAheadFree` holds at `Prop` level at the first witness of each refusal, by evaluation and C1, no scan premise.
* C4 (written after C2 was built, before its rows were read): the four facts hold of the state behind the scalar at every
  refused row, 495, 576 and 372.  They hold of the state behind the property at every asked row no premise of `PropAheadFree`
  clears; not at every asked row (a run that ends its line is cleared by `PropOwed`), so the induction along the run carries
  them only on the property's own line.

Read (`aheadrestrefused four|cases POP`, each population twice, byte-identical; provisional until repeated on the integration
base; (accepted, refused) inputs):

* `NoColon` holds behind the property at every asked row, whatever follows: (585, 1830) on `P926.pop`, (3232, 2579) on `two`,
  (541, 2306) on `directed`; and behind the scalar at every refused row, 495, 576 and 372.
* `cases`: no asked row has a clear run.  On `P926.pop` and `two` every one is a second property behind a first on its line.
  On `directed` the property that saved its key stands behind a tab, or on the `---`'s line; no other side of `KeyOwed` holds.

So what the side is short of is one statement of the scanner, the same at accepted and refused inputs: its premises give
`NoColon` behind the property.  Boolean rows, not a proof of it.

Scored: C1 HELD (`colonKey_of_error`).  C2 HELD (`colonKey_of_noColon`, 43 lines).  C3 HELD for `ColonKey` behind the scalar at
the four witnesses (`at_witness`); `PropAheadFree` itself was not built there.  C4 HELD at the refused rows, REFUTED in its
second half: the facts hold at every asked row, those cleared by `PropOwed` too.
-/

namespace Tests.AdversarialInstantiation.P1012S
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface L4YAML.Proofs
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- A `:` whose dispatch errors leaves `ColonKey`: no premise of the scan. -/
lemma colonKey_of_error {sp : SurfPos} {s : ScannerState}
    (h : ∀ q, scanNextToken_preprocess s = .ok (some (q, ':')) →
      ∃ e, scanNextToken_dispatchBlockIndicators (adOf q) ':' = .error e) : ColonKey sp s := by
  intro q s3 hq hi
  obtain ⟨e, he⟩ := h q hq
  have := he.symm.trans hi.2
  cases this

/-- The four facts of the state behind the scalar on which its line takes no `:`. -/
def NoColon (s : ScannerState) : Prop :=
  s.implicitValueLine = some s.line ∨ s.docStartLine = some s.line ∨ StreamAccum.SeqTopKey s ∨
    ScannerState.hasTabInPrecedingWhitespaceLoop s.input s.simpleKey.pos.offset s.simpleKey.pos.offset = true

/-- The refusal: behind a state with one of the four facts no `:` confirms an earlier key. -/
lemma colonKey_of_noColon {sp : SurfPos} {s : ScannerState} (b : ScanBundle s) (h0 : s.flowLevel = 0)
    (h : NoColon s) : ColonKey sp s := by
  intro q s3 hq hi
  have hf : (adOf q).inFlow = false := by
    unfold ScannerState.inFlow
    rw [adOf_flowLevel, StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, h0]; rfl
  have hfq : q.inFlow = false := by unfold ScannerState.inFlow at hf ⊢; rwa [adOf_flowLevel] at hf
  rcases StreamAccum.preprocess_some_savedKey_shape hq with hk | hk
  · exact .inr (.inr (.inl (by rw [hk.2]; rfl)))
  by_cases hp : q.simpleKey.possible = false
  · exact .inr (.inr (.inr (.inl hp)))
  replace hp : q.simpleKey.possible = true := by simpa using hp
  by_cases ho : q.simpleKey.pos.offset = q.offset
  · exact .inr (.inr (.inl ho))
  by_cases he : ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l
  · exact .inr (.inr (.inr (.inr he)))
  exfalso
  have hl := colon_key_line hi hfq hp fun l hl => Classical.byContradiction fun hn =>
    he ⟨l, hl, fun h => hn (.inl h), Classical.byContradiction fun h => hn (.inr ⟨ho, h⟩)⟩
  have hb := b.cf.key (by rw [← hk]; exact hp)
  unfold ColFloor.Behind at hb
  have hln : q.line = s.line := by have := preprocess_line_ge hq; rw [hk] at hl; omega
  have e : (adOf q).simpleKey = q.simpleKey ∧ (adOf q).line = q.line ∧ (adOf q).offset = q.offset ∧
      (adOf q).indents = q.indents ∧ (adOf q).input = q.input ∧ (adOf q).implicitValueLine = q.implicitValueLine ∧
      (adOf q).docStartLine = q.docStartLine := by unfold adOf; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := e
  have hv := StreamAccum.dispatchBlock_colon_scanValue hi.2
  have hs := StreamAccum.scanValue_ok_sameLine_false hv hf
  unfold ScannerState.markerOnLine at hs
  rw [e2, e6, e7, hln, StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hq,
    StreamAccum.preprocess_preserves_docStartLine _ _ _ hq] at hs
  rcases h with h | h | h | h
  · simp [h] at hs
  · simp [h] at hs
  · have hc : s.currentIndent ≤ (s.col : Int) := by
      unfold StreamAccum.SeqTopKey at h
      unfold ScannerState.currentIndent
      cases ht : s.indents.back? <;> simp [ht] at h ⊢
      rw [hk] at hl; omega
    exact StreamAccum.seqTopKey_refuted_at_colon hi.2 hf (by rw [e1]; exact hp) (by rw [e1, e3]; exact ho)
      (by rw [e1, e2]; exact hl) (h.of_eq (e4.trans ((preprocess_of_line_eq hq hln).1 hc)) (by rw [e1, hk]))
  · exact StreamAccum.scanValue_tab_keyrun_ne hf (by rw [e1]; exact hp) (by rw [e1, e2]; exact hl)
      (by rw [e1, e5, TabIndentBridge.preprocess_input hq, hk]; exact h) hv

instance (s : ScannerState) : Decidable (NoColon s) := by
  unfold NoColon StreamAccum.SeqTopKey; exact inferInstance

/-- The state behind `n` steps of the scan (behind the last, once no step is left). -/
def stateAt (i : String) : Nat → ScannerState
  | 0 => scanSeed i
  | n + 1 => match scanNextToken (stateAt i n) with | .ok (some s) => s | _ => stateAt i n

lemma prefix_at (i : String) : ∀ n, ScanPrefix i (stateAt i n)
  | 0 => .seed
  | n + 1 => by
    unfold stateAt; split
    · rename_i h; exact .step (prefix_at i n) h
    · exact prefix_at i n

/-- The refusal at a scan's own state, every premise decided. -/
lemma at_witness (i : String) (n : Nat) (h : (stateAt i n).flowLevel = 0 ∧ NoColon (stateAt i n)) :
    ColonKey ⟨i.toList, 0⟩ (stateAt i n) :=
  colonKey_of_noColon (bundle_of_prefix (prefix_at i n)) h.1 h.2

/-- The first witness of each refusal: the steps behind which the scalar stands, and the next step's error. -/
example : ColonKey ⟨"a: &x !t b: c".toList, 0⟩ (stateAt "a: &x !t b: c" 5) := at_witness _ _ (by native_decide)
example : ColonKey ⟨"- &x !t\n!u &y b: c".toList, 0⟩ (stateAt "- &x !t\n!u &y b: c" 6) := at_witness _ _ (by native_decide)
example : ColonKey ⟨"--- &x b: c".toList, 0⟩ (stateAt "--- &x b: c" 3) := at_witness _ _ (by native_decide)
example : ColonKey ⟨"\t&x b: c".toList, 0⟩ (stateAt "\t&x b: c" 2) := at_witness _ _ (by native_decide)

def nextErr (i : String) (n : Nat) : String :=
  match scanNextToken (stateAt i n) with
  | .error e => toString (repr e) | .ok _ => "ok"

#guard ["a: &x !t b: c", "- &x !t\n!u &y b: c", "--- &x b: c", "\t&x b: c"].zipWith nextErr [5, 6, 3, 2] ==
  ["L4YAML.ScanError.nestedMappingOnLine 0 10", "L4YAML.ScanError.trailingContent 1 0",
    "L4YAML.ScanError.contentOnDocumentStartLine 0 8", "L4YAML.ScanError.tabInIndentation 0 1"]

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
