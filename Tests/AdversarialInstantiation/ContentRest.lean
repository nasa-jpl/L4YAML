module

public import Tests.AdversarialInstantiation.FoldStep
public meta import Tests.AdversarialInstantiation.FoldStep

/-!
# Item 874: `SideContentRest` refuted at accepted inputs

A content step of a scan prefix that satisfies `ContentOwed` behind no node refutes `TraceSides` at
its input (through `P869.foldPrefix`).  Two parsed inputs have such a step.  The sweep is a search.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P874
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- A content step of a scan prefix that owes `ContentOwed` behind no node refutes the sides. -/
lemma not_sides_of_owed {r : String} {sc s' p : ScannerState} {c : Char} (path : ScanPrefix r sc)
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h0' : s'.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hg : BlockGate p c)
    (hn : scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none) (hcs : ContentStep p s' c)
    (hnl : ¬ NodeLast sc) (hO : ContentOwed ⟨r.toList, 0⟩ sc p c) : ¬ TraceSides r := fun S => by
  have g := (framesColonGap_of_sides S).framesKeyGap.framesFlowGap.framesGap.gap
  obtain ⟨-, -, hb, -⟩ := P869.foldPrefix _ _ r g sc path
  obtain ⟨hD, hT, hK, -⟩ := hb h0
  exact S.contentRest sc s' p c ⟨h_ok, h0, path, hD, hT, hK⟩ h0' hp hg hn hcs hnl hO

/-- The state behind `k` steps of the scan of `r` (the last state, if the scan stops before). -/
def st (r : String) : Nat → ScannerState
  | 0 => StreamBridge.scanSeed r
  | k + 1 => match scanNextToken (st r k) with | .ok (some t) => t | _ => st r k
def stepB (r : String) (k : Nat) : Bool := match scanNextToken (st r k) with | .ok (some _) => true | _ => false
lemma step_of {r : String} {k : Nat} (h : stepB r k = true) :
    scanNextToken (st r k) = .ok (some (st r (k + 1))) := by
  unfold stepB at h
  rw [st]
  split at h
  · rename_i t ht; rw [ht]
  · cases h
lemma prefix_of {r : String} : ∀ k, (∀ j, j < k → stepB r j = true) → ScanPrefix r (st r k)
  | 0, _ => .seed
  | k + 1, h => (prefix_of k fun j hj => h j (by omega)).step (step_of (h k (by omega)))

/-- The content step behind `k` steps, with the gates the side reads, decided. -/
def armB (r : String) (k : Nat) (c : Char) : Bool :=
  let sc := st r k
  let p := P205.prepS sc
  (List.range (k + 1)).all (stepB r) && sc.flowLevel == 0 && (st r (k + 1)).flowLevel == 0 &&
    P287.contentArmB sc c && P287.okN (scanNextToken_dispatchStructural p c) &&
    P287.okN (scanNextToken_dispatchFlowIndicators (adOf p) c) &&
    P287.okN (scanNextToken_dispatchBlockIndicators (adOf p) c) && !P269.nodeLastB sc

lemma not_sides_of_arm {r : String} {k : Nat} {c : Char} (h : armB r k c = true)
    (hO : ContentOwed ⟨r.toList, 0⟩ (st r k) (P205.prepS (st r k)) c) : ¬ TraceSides r := by
  simp only [armB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, h0⟩, h0'⟩, ha⟩, h1⟩, h2⟩, h3⟩, hnl⟩ := h
  have h_ok := step_of (hs k (by omega))
  obtain ⟨hp, hcs, -⟩ := P287.contentStep_of ha h_ok
  exact not_sides_of_owed (prefix_of k fun j hj => hs j (by omega)) h_ok h0 h0' hp
    ⟨P287.okN_eq h1, P287.okN_eq h2⟩ (P287.okN_eq h3) hcs (P269.not_nodeLast_of hnl) hO

/-- `a: !⏎! :` parses, and the sides do not hold at it: the second `!` stands at the mapping's column
behind a property (`ContentStayResidue`'s third side). -/
lemma not_sides_tagKey : ¬ TraceSides "a: !\n! :" := by
  refine not_sides_of_arm (k := 3) (c := '!') (by native_decide) (.inr ⟨by native_decide, .inr (.inr (.inl ⟨.inr rfl, ?_⟩))⟩)
  rintro ⟨t, hb, -, hpr⟩
  have h : ((st "a: !\n! :" 3).tokens.back?.map fun t => t.val.isNodeProperty) = some true := by native_decide
  rw [hb] at h
  simp [hpr] at h
#guard P737.parses "a: !\n! :"

/-- `a: b⏎&x !t c: d` parses, and the sides do not hold at it: the tag stands behind an anchor the
scanner reads as dangling (`OpenFinished`), and no `[96]` case takes a property of another kind. -/
lemma not_sides_propRun : ¬ TraceSides "a: b\n&x !t c: d" := by
  obtain ⟨sp, hc⟩ := corr_of_prefix (prefix_of (r := "a: b\n&x !t c: d") 4 (by decide +kernel))
  refine not_sides_of_arm (k := 4) (c := '!') (by native_decide)
    (.inl ⟨by native_decide, .inl ⟨sp, sp, hc, fun hpc => absurd hpc.1 (by native_decide), .nil _, by native_decide,
      .inr ⟨P287.propLast_of_B (by native_decide), by native_decide, by native_decide, by native_decide⟩⟩,
      fun h => h.2.2.1 rfl, ?_⟩)
  rintro ⟨-, k, hk, ⟨h, -⟩ | ⟨-, h⟩⟩
  · cases h
  · have hk' : (prevRealIdx? (P205.prepS (st "a: b\n&x !t c: d" 4)).tokens
        (P205.prepS (st "a: b\n&x !t c: d" 4)).tokens.size).map (fun k =>
          (P205.prepS (st "a: b\n&x !t c: d" 4)).tokens[k]!.val.isTagProperty) = some false := by native_decide
    rw [hk] at hk'
    simp [h] at hk'
#guard P737.parses "a: b\n&x !t c: d"

/-- The content steps behind no node that the walk's decider does not clear (`P287.contentClearB`). -/
def owed (r : String) : Nat := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut n := 0
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      match scanNextToken_preprocess s with
      | .ok (some (_, c)) =>
        if s.flowLevel == 0 && P287.contentArmB s c && !P287.contentClearB s (P205.prepS s) c &&
            !P269.nodeLastB s then n := n + 1
      | _ => pure ()
      s := t
    | _ => fuel := 0
  return n
/-- Behind `pre`, the strings up to `n` characters with such a step, by class (parsed, scanned and
unparsed, refused), and the first parsed ones. -/
def sweep (pre : String) (al : List Char) (n : Nat) : List Nat × List String := Id.run do
  let mut m := [0, 0, 0]
  let mut ex : List String := []
  for w in (List.range (n + 1)).flatMap (P739.gen al) do
    let r := pre ++ w
    if owed r != 0 then
      let k := P869.cls r
      m := m.mapIdx fun i x => if i == k then x + 1 else x
      if k == 0 && ex.length < 3 then ex := ex ++ [r]
  return (m, ex)

-- the two refuted inputs and item 769's third are parsed; the refused four of items 867 and 869
#guard ["a: !\n! :", "a: b\n&x !t c: d", "a: &x\n&y b: c", ": !\n!", "- !\n!", "? !\n!", "!\n! a"].map
  (fun r => (P869.cls r, owed r)) == [(0, 1), (0, 1), (0, 2), (2, 1), (2, 1), (2, 1), (2, 1)]
#guard ["", "a: ", "- ", "a: b\n"].map (fun pre => sweep pre ['a', ':', ' ', '\n', '!', '&', '*'] 5) ==
  [([0, 0, 2], []), ([1, 0, 355], ["a: !\n! :"]), ([0, 0, 358], []), ([0, 0, 151], [])]

end Tests.AdversarialInstantiation.P874
