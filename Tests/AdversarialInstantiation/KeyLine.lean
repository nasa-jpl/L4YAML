module

public import Tests.AdversarialInstantiation.KeyReplayRows
public meta import Tests.AdversarialInstantiation.KeyReplayRows
import L4YAML.Proofs.Production.StreamAccum
import L4YAML.Proofs.Scanner.ScannerCorrectness
import L4YAML.Proofs.Scanner.PropsAdjacent

/-!
# Item 1026, addition — the saved key against the cursor's line, over the scanner state: PRICING ONLY

Wording (B), the fold of the tokens (`KeyReplay`), is shelved at its recorded price (700, stop 1050), not bought.
This file holds wording (A): the saved key over the scanner state along `ScanPrefix`, from the two landed lemmas
`preprocess_saved_key_post` and `preprocess_saved_key_offset_post`, stated against the cursor's line (what `keyOk`
reads).  Two statements: `AtSave`, at the preprocessed state behind a scan prefix with a key allowed outside flow
(possible, and `pos` is the cursor: line, col, offset); `Across`, at the state behind the step from it (if a key is
still possible there, its `pos` is the one saved).

Predictions for the addition, written after reading `noColon_saved` on the integration branch (not merged here),
`KeySavedE`, `StaysOnLine`, `SideKey` and the skeleton's `example`, and before any instrument line of the addition
was written, compiled or run.

* Q1.  `AtSave` is false at 0 preprocessed states with a key allowed outside flow (989,795 summed over the six
  populations), and it is PROVED by the two landed lemmas in 6 lines or fewer: 0 new library lines.
* Q2.  `Across` is false at 0 steps.
* Q3.  Behind a step from such a state a key is still possible at 55% of the steps, within 15 points.
* Q4.  Of those, the cursor's line is no longer the saved line at more than 0 and at most 5%; `keyOk` is false at
  exactly those.
* Q5.  The four pairs, per input: steps from a save; `AtSave` false; key possible behind; `Across` false; line
  moved; `keyOk` false.  `:` 1,0,0,0,0,0; `::` 1,0,1,0,0,0; `a⏎a` 1,0,1,0,1,1; `a a` 1,0,1,0,0,0; `a` and `a `
  1,0,1,0,0,0 each; `? : a` 3,0,1,0,0,0; `? ::` 2,0,1,0,0,0.
* Q6.  Callers.  (1) What `noColon_saved` reads of the key (`pos.offset` and `pos.col` at the preprocessed state)
  compiles from `AtSave`, and from the two landed lemmas with no candidate.  (2) The skeleton's `example` is
  already the landed lemmas; `KeySavedE` compiles from `Across` and THREE more hypotheses: a key is still possible
  behind the step, the cursor's line is the preprocessed one (`StaysOnLine`, item 1022), and the preprocessed
  column is the surface column the statement names.  (3) The `key` side: no statement of a preservation exists to
  compile against; `SideKey` is the open side itself.
* Q7.  Price of `Across`: 120 proof lines against `CursorReplay` (91 lemmas, 338 lines), stop 180; narrowed to a
  plain scalar's step, which is all `KeySavedE` asks: 25, stop 40.
* Q8.  `lake -d suite build`: 3374 jobs within 4; 119 warning lines.
* Q9.  `adversarialinstantiation` 66108 / 66108 (+4).
* Q10.  No pin moves; suiterunner 869 / 0 / 151; eventscore 347 / 358.
* Q11.  Axioms of every new lemma: the standard three or fewer; no `native_decide` site.
* Q12.  Recommendation: no library item is bought; two of the three callers follow from the two landed lemmas in a
  few lines each.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1026L
open L4YAML L4YAML.Scanner Tests.TraceEnum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation

/-- What a save leaves at a preprocessed state: a key is possible and its position is the cursor. -/
def SavedAt (p : ScannerState) : Prop :=
  p.simpleKey.possible = true ∧ p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.col = p.col ∧
    p.simpleKey.pos.offset = p.offset

/-- Behind the step from a preprocessed state: a key that is still possible is the one that state held. -/
def KeptAt (p t : ScannerState) : Prop := t.simpleKey.possible = true → t.simpleKey.pos = p.simpleKey.pos

instance (p : ScannerState) : Decidable (SavedAt p) := by unfold SavedAt; infer_instance
instance (p t : ScannerState) : Decidable (KeptAt p t) := by unfold KeptAt; infer_instance

/-- **Wording (A), first statement**: behind a scan prefix, a preprocessed state with a key allowed outside flow
holds a possible key at the cursor. -/
def AtSave : Prop := ∀ (input : String) (s p : ScannerState) (c : Char), ScanPrefix input s →
  scanNextToken_preprocess s = .ok (some (p, c)) → p.simpleKeyAllowed = true → p.inFlow = false → SavedAt p

/-- **Wording (A), second statement**: the step from such a state leaves no other key. -/
def Across : Prop := ∀ (input : String) (s p t : ScannerState) (c : Char), ScanPrefix input s →
  scanNextToken_preprocess s = .ok (some (p, c)) → scanNextToken s = .ok (some t) →
  p.simpleKeyAllowed = true → p.inFlow = false → KeptAt p t

/-- `AtSave` is the two landed lemmas; the scan prefix is not used. -/
lemma atSave : AtSave := fun _ _ _ _ _ hpre ha hf =>
  have h := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_post ha hf hpre
  ⟨h.1, h.2.1, h.2.2, L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_offset_post ha hf hpre⟩

/-- What `keyOk` reads behind the step, from `Across` and TWO more facts: a key is still possible, and the cursor
is still on the preprocessed line. -/
lemma keyOk_of_across (h : Across) {input : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hstep : scanNextToken s = .ok (some t))
    (ha : p.simpleKeyAllowed = true) (hf : p.inFlow = false) (hk : t.simpleKey.possible = true)
    (hl : t.line = p.line) :
    (t.simpleKey.possible && t.simpleKey.pos.line == t.line) = true ∧ t.simpleKey.pos.col = p.col := by
  have e := h input s p t c path hpre hstep ha hf hk
  obtain ⟨-, h1, h2, -⟩ := atSave input s p c path hpre ha hf
  rw [e, hk, h1, hl, h2]
  simp

section AcrossProof

open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.StreamAccum L4YAML.Proofs.PropsAdjacent

/-- A live key behind a block-context step keeps its saved position. Item 1026's
four pairs and its step rows exercise this exact statement. -/
lemma across : Across := by
  intro _ s p t c _ hp hs _ hf hk'
  obtain ⟨q,d,hq,hk⟩ := step_kind hs
  obtain ⟨rfl,rfl⟩ : q = p ∧ d = c := by simpa using hq.symm.trans hp
  rcases hk with ⟨_,_,_,hd⟩ | hm | ⟨_,hflow⟩ | ⟨_,hi⟩ | ⟨_,_,hc⟩
  · rw [scanDirective_preserves_simpleKey _ _ hd]
  · rcases hm with ⟨_,rfl⟩ | ⟨_,he⟩
    · rw [scanDocumentStart_clears_simpleKey] at hk'; cases hk'
    · rw [scanDocumentEnd_clears_simpleKey _ _ he] at hk'; cases hk'
  · have h0 : (adOf q).flowLevel = 0 := by
      rw [adOf_flowLevel]; simpa [ScannerState.inFlow] using hf
    rcases flow_dispatch_bracket hflow h0 with rfl | rfl
    · unfold scanNextToken_dispatchFlowIndicators at hflow
      replace hflow := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hflow
      simp [pure,Except.pure] at hflow
      subst t
      rw [scanFlowSequenceStart_simpleKey_cleared] at hk'; cases hk'
    · unfold scanNextToken_dispatchFlowIndicators at hflow
      replace hflow := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hflow
      simp [pure,Except.pure] at hflow
      subst t
      rw [scanFlowMappingStart_simpleKey_cleared] at hk'; cases hk'
  · have h := hi.2
    rcases dispatchBlockIndicators_indicator_of_some h with rfl | rfl | rfl
    · rw [scanBlockEntry_preserves_simpleKey _ _ (dispatchBlock_dash_scanBlockEntry h), adOf_simpleKey]
    · rw [scanKey_clears_simpleKey _ _ (dispatchBlock_question_scanKey h)] at hk'; cases hk'
    · rw [scanValue_clears_simpleKey _ _ (dispatchBlock_colon_scanValue h)] at hk'; cases hk'
  · have h := hc.2.2
    rw [← adOf_simpleKey q]
    by_cases ha : d = '&'
    · subst d; rw [(dispatchContent_anchor_simpleKey h).1]
    by_cases ht : d = '!'
    · subst d; rw [(dispatchContent_tag_simpleKey h).1]
    by_cases hl : d = '*'
    · subst d; rw [(dispatchContent_alias_simpleKey h).1]
    exact dispatchContent_key_pos h ha hl ht hk'

end AcrossProof

def cols : Nat := 14

/-- rows members then non-members, over the pairs of `P930.steps` and the last state.  Columns: 0 inputs; 1 steps;
2 steps whose preprocessed state has a key allowed outside flow; 3 of them, `SavedAt` false; 4 a key possible behind
the step; 5 `KeptAt` false; 6 of column 4, the cursor's line is not the preprocessed one; 7 of column 4,
`possible && pos.line == line` false behind the step; 8 no key possible behind the step; 9 last states (no step
follows) whose preprocessed state has a key allowed outside flow; 10 of them, `SavedAt` false; 11 the other steps
(no key allowed, or in flow); 12 of them, `SavedAt` false; 13 of them, `KeptAt` false. -/
def row (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate cols 0)
  let mut w : Array String := Array.replicate cols ""
  for i in rows do
    let mem := !(traces i).isEmpty
    let (ps, last) := steps i
    let pre (s : ScannerState) : Option ScannerState :=
      match scanNextToken_preprocess s with | .ok (some (p, _)) => some p | _ => none
    let ok (p : ScannerState) : Bool := p.simpleKeyAllowed && !p.inFlow
    let qs := ps.filterMap fun (s, u) => (pre s).map fun p => (p, u)
    let as := qs.filter fun (p, _) => ok p
    let os := qs.filter fun (p, _) => !ok p
    let ks := as.filter fun (_, u) => u.simpleKey.possible
    let ls := ((pre last).toList).filter ok
    let cnt {α} (xs : List α) (f : α → Bool) : Nat := (xs.filter f).length
    let fs := [1, ps.length, as.length, cnt as fun (p, _) => !decide (SavedAt p), ks.length,
      cnt as fun (p, u) => !decide (KeptAt p u), cnt ks fun (p, u) => u.line != p.line,
      cnt ks fun (_, u) => !(u.simpleKey.possible && u.simpleKey.pos.line == u.line),
      cnt as fun (_, u) => !u.simpleKey.possible, ls.length, cnt ls fun p => !decide (SavedAt p),
      os.length, cnt os fun (p, _) => !decide (SavedAt p), cnt os fun (p, u) => !decide (KeptAt p u)]
    t := t.modify (if mem then 0 else 1) fun c => c.zipWith (· + ·) fs.toArray
    for (b, k) in fs.zip (List.range cols) do
      if b != 0 && k ≥ 2 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

/-- one input: columns 2 to 7 of `row` -/
def one (i : String) : List Nat :=
  let r := (row [i]).1
  ((r.getD 0 []).zipWith (· + ·) (r.getD 1 [])).drop 2 |>.take 6

def main (args : List String) : IO Unit := do
  if args.head? == some "pairs" then
    for (i, j) in P1026R.pairs do IO.println s!"  {i.quote} {one i}   {j.quote} {one j}"
    return
  let pop := if args.head? == some "flow" then P930.flowSweep else P1015R.popOf (args.getD 1 "0").toNat! (args.getD 0 "new")
  let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => row x).map (·.get)
  let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate 2 (List.replicate cols 0))
  let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
    (List.replicate cols "")
  IO.println s!"keyline {args} {pop.length}"
  IO.println s!"  member: {r.getD 0 []}"
  IO.println s!"  non-member: {r.getD 1 []}"
  IO.println s!"  witnesses {w.map String.quote}"
end Tests.AdversarialInstantiation.P1026L
