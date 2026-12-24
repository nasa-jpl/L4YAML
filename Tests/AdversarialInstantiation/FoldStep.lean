module

public import Tests.AdversarialInstantiation
public meta import Tests.AdversarialInstantiation

/-!
# Item 869: the fold's step and the trace sides along a scan prefix

What the forward `scans` invariant (`P828.Fwd.tied`) asks of the trace side, stated at every state
of a `ScanPrefix`, whether or not the scan is later refused.  The sweeps below are searches.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P869
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.Converse
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness (AllKeysValid)
open L4YAML.Proofs.DirectiveRuns (DirInv)

/-- The state `scanLoop_trace_of_gap` rides, as one predicate of the scanner state. -/
def FoldInv (B BF : ScannerState → Prop) (input : String) (sc : ScannerState) : Prop :=
  AllKeysValid sc ∧ DirInv sc ∧
  (sc.flowLevel = 0 → Depth0 ⟨input.toList, 0⟩ sc ∧ B sc) ∧
  (1 ≤ sc.flowLevel → (FlowInv ⟨input.toList, 0⟩ sc ∨ FlowKeyOnly ⟨input.toList, 0⟩ sc) ∧ BF sc)

/-- (i) One `scanNextToken` step keeps the fold's state, given the gap. -/
def FoldStep : Prop :=
  ∀ (B BF : ScannerState → Prop) (input : String), ScanTraceGap B BF input →
    ∀ sc s', FoldInv B BF input sc → scanNextToken sc = .ok (some s') → FoldInv B BF input s'

/-- (i) along a prefix: every state of a scan prefix carries the fold's state, given the gap. -/
def FoldPrefix : Prop :=
  ∀ (B BF : ScannerState → Prop) (input : String), ScanTraceGap B BF input →
    ∀ sc, ScanPrefix input sc → FoldInv B BF input sc

/-- (ii) A side with no premise, at members only, and under `TraceSidesCensus.SideAll`'s premise. -/
def SideEvery (S : String → Prop) : Prop := ∀ input, S input
def SideMember (S : String → Prop) : Prop := ∀ input, P828.Member input → S input

/-- What `P828.Fwd.tied` reads off the fold's state. -/
def Tied (input : String) (sc : ScannerState) : Prop :=
  (sc.flowLevel = 0 → Depth0 ⟨input.toList, 0⟩ sc) ∧
  (1 ≤ sc.flowLevel → FlowInv ⟨input.toList, 0⟩ sc ∨ FlowKeyOnly ⟨input.toList, 0⟩ sc)

/-- The cursor agreement item 868 would read: the fold's state names the scanner's surface position. -/
def Cursor (sc : ScannerState) : Prop := ∃ sp, ScannerSurfCorr sc sp

lemma foldInv_seed {B BF : ScannerState → Prop} {input : String} (g : ScanTraceGap B BF input) :
    FoldInv B BF input (StreamBridge.scanSeed input) := by
  obtain ⟨h_fl, h_d0⟩ := scanSeed_depth0 input
  exact ⟨(scanSeed_dirInv input).1, (scanSeed_dirInv input).2, fun _ => ⟨h_d0, g.seed⟩,
    fun h1 => by
      have h' : 1 ≤ (StreamBridge.scanSeed input).flowLevel := h1
      rw [h_fl] at h'; exact absurd h' (by decide)⟩

/-- `FoldStep` gives `FoldPrefix`: the seed's state, then one step at a time. -/
lemma foldPrefix_of_step (h : FoldStep) : FoldPrefix := fun B BF input g sc path => by
  induction path with
  | seed => exact foldInv_seed g
  | step _ hs ih => exact h B BF input g _ _ ih hs

lemma tied_of_foldInv {B BF : ScannerState → Prop} {input : String} {sc : ScannerState}
    (h : FoldInv B BF input sc) : Tied input sc :=
  ⟨fun h0 => (h.2.2.1 h0).1, fun h1 => (h.2.2.2 h1).1⟩

/-- The fold's state carries the cursor at depth 0 and inside a flow collection. -/
lemma cursor_of_tied {input : String} {sc : ScannerState} (h : Tied input sc) : Cursor sc := by
  rcases Nat.eq_zero_or_pos sc.flowLevel with h0 | h1
  · obtain ⟨⟨_, _, sp, _, _, _, _, _, hc, _⟩, _⟩ := h.1 h0
    exact ⟨sp, hc⟩
  · rcases h.2 h1 with hI | hK
    · obtain ⟨_, _, _, _, sp, _, _, _, _, _, _, _, _, hc, _⟩ := hI
      exact ⟨sp, hc⟩
    · obtain ⟨⟨_, _, _, _, sp, _, _, _, _, _, _, _, _, hc, _⟩, _⟩ := hK
      exact ⟨sp, hc⟩

/-- (i) proved: the `some s'` branch of `scanLoop_trace_of_gap`, which reads nothing of the loop's result. -/
lemma foldStep : FoldStep := fun B BF input g sc s' hinv h_some => by
  obtain ⟨hA, hI, h0, hF⟩ := hinv
  refine ⟨L4YAML.Proofs.ScannerCorrectness.scanNextToken_preserves_AllKeysValid sc s' hA h_some,
    L4YAML.Proofs.DirectiveRuns.DirInv_scanNextToken sc s' hA hI h_some, fun h' => ?_, fun h' => ?_⟩
  · rcases Nat.eq_zero_or_pos sc.flowLevel with h_sc | h_sc
    · obtain ⟨h_d, h_B⟩ := h0 h_sc
      obtain ⟨h_t', h_B'⟩ := g.block sc s' h_some h_sc h' ⟨h_d, h_B⟩
      have h_t' : TDepth0 ⟨input.toList, 0⟩ s' := by
        by_cases hdir : ∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
            scanDirective s_prep ≠ .ok s'
        · by_cases hm : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s'
          · by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
                ContentStep s_prep s' c → ContentResidue ⟨input.toList, 0⟩ sc s_prep c
            · exact h_t' hdir hm hc
            · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
              obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
              obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
              obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
              exact ((content_of_depth0 h_d h_sc hp hcs).resolve_right hc).back
                (by obtain ⟨⟨_, _, _, _, _, _, _, _, h_corr, _⟩, _⟩ := id h_d
                    exact docFree_back h_corr h_some hp hcs.not_boundary)
          · obtain ⟨s_prep, hm⟩ := Classical.not_forall.mp hm
            obtain ⟨c, hm⟩ := Classical.not_forall.mp hm
            obtain ⟨hp, hm⟩ := Classical.not_imp.mp hm
            exact marker_of_depth0 h_d hI h_sc hp (Classical.not_not.mp hm) (dangling_none_of_step h_some hp)
        · obtain ⟨s_prep, hdir⟩ := Classical.not_forall.mp hdir
          obtain ⟨hp, hdir⟩ := Classical.not_imp.mp hdir
          obtain ⟨hc, hdir⟩ := Classical.not_imp.mp hdir
          exact directive_of_depth0 h_d h_sc hp hc (Classical.not_not.mp hdir)
      exact ⟨⟨h_t', h_d.2.1.step h_some h_sc h' h_d.2.2, h_d.2.2.step h_some⟩, h_B'⟩
    · have h_d : Depth0 ⟨input.toList, 0⟩ s' := (hF h_sc).1.elim
        (fun hI => depth0_of_flowClosed ((flow_fold_step _ sc s' h_some h_sc hI).2 h'))
        (fun hK => depth0_of_flowClosed_held ((flowKeyOnly_fold_step h_some h_sc hK).2 h').1
          ((flowKeyOnly_fold_step h_some h_sc hK).2 h').2)
      exact ⟨h_d, g.flowClose sc s' h_some h_sc h' h_d (hF h_sc).2⟩
  · rcases Nat.eq_zero_or_pos sc.flowLevel with h_sc | h_sc
    · obtain ⟨h_fin, h_bf⟩ := g.flowOpen sc s' h_some h_sc h' (h0 h_sc)
      have h_res := open_no_residue hI h_some h_sc h'
      refine ⟨?_, h_bf⟩
      rcases flow_open_of_depth0 h_some h_sc h' (h0 h_sc).1 (open_step_bracket h_some h_sc h').2 with
        h | h | h
      · exact .inl h
      · exact absurd h h_res
      · by_cases hs : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
            ¬ SlotOpen s_prep s'
        · exact .inl (h_fin ⟨h, hs⟩)
        · obtain ⟨s_prep, hs⟩ := Classical.not_forall.mp hs
          obtain ⟨c, hs⟩ := Classical.not_forall.mp hs
          obtain ⟨hp, hs⟩ := Classical.not_imp.mp hs
          exact .inr (flowKeyOnly_open (h0 h_sc).1 h_some h_sc h' h_res hp (Classical.not_not.mp hs))
    · exact ⟨(hF h_sc).1.imp (fun hI => (flow_fold_step _ sc s' h_some h_sc hI).1 h')
          (fun hK => (flowKeyOnly_fold_step h_some h_sc hK).1 h'),
        g.flowStep sc s' h_some h_sc h' (hF h_sc).2⟩

lemma foldPrefix : FoldPrefix := foldPrefix_of_step foldStep

/-- The sides at an input give `Tied` at every state of its prefix, given `FoldStep`. -/
lemma tied_of_sides (h : FoldStep) {input : String} (S : TraceSides input) {sc : ScannerState}
    (path : ScanPrefix input sc) : Tied input sc := by
  obtain ⟨B, BF, g⟩ := scanTraceGap_of_sides S
  exact tied_of_foldInv (foldPrefix_of_step h B BF input g sc path)

/-! ## (ii) the sides along a prefix, by the class of the input: searches, no proof

A stop is a step no disjunct of the walk's decider (`P287.stepB`) clears, labelled by `P287.stopOf`;
it is not a proved failure of a side. -/

/-- 0: scans and parses; 1: scans and does not parse; 2: refused by the scanner. -/
def cls (r : String) : Nat :=
  match scan r with
  | .error _ => 2
  | .ok _ => if (parseYaml r).toOption.isSome then 0 else 1

/-- (strings by class, per label the strings with a stop of that label by class). -/
def tally (rows : List String) : List Nat × List (String × List Nat) := Id.run do
  let mut n := [0, 0, 0]
  let mut m : List (String × List Nat) := []
  let inc (l : List Nat) (k : Nat) : List Nat := l.mapIdx fun i x => if i == k then x + 1 else x
  for r in rows do
    let k := cls r
    n := inc n k
    for l in (P757.stopsAll r).eraseDups do
      match m.find? (·.1 == l) with
      | some _ => m := m.map fun e => if e.1 == l then (l, inc e.2 k) else e
      | none => m := m ++ [(l, inc [0, 0, 0] k)]
  return (n, m)

def sweep (al : List Char) (n : Nat) : List Nat × List (String × List Nat) :=
  tally ((List.range (n + 1)).flatMap (P739.gen al.eraseDups))

/-- The first strings of a class with a stop, with their labels. -/
def examples (al : List Char) (n k take : Nat) : List (String × List String) :=
  (((List.range (n + 1)).flatMap (P739.gen al.eraseDups)).filterMap fun r =>
    let ls := (P757.stopsAll r).eraseDups
    if cls r == k && !ls.isEmpty then some (r, ls) else none).take take

/-- Item 828's named refusals by constructor: (constructor, inputs, inputs with a stop before the refusal). -/
def namedStops : List (Nat × Nat × Nat) :=
  P828.named.map fun (k, is) => (k, is.length, (is.filter fun i => !(P757.stopsAll i).isEmpty).length)

/-- The 19 paid sides hold at every input: no payer reads `scan input = .ok` or membership. -/
lemma paid_every :
    SideEvery SideCloseLine ∧ SideEvery SideDirective ∧ SideEvery SideCloseAhead ∧
    SideEvery SideCloseKeyValue ∧ SideEvery SideOpenProp ∧ SideEvery SideOpenNode ∧
    SideEvery SideContentNode ∧ SideEvery SideIndicatorNode ∧ SideEvery SideColonNodeBreak ∧
    SideEvery SideColonKeySide ∧ SideEvery SideColonExplicit ∧ SideEvery SideColonLine ∧
    SideEvery SideColonNoKey ∧ SideEvery SideKeyStay ∧ SideEvery SideAheadValue ∧
    SideEvery SideAheadSeq ∧ SideEvery SideCloseKeySeq ∧ SideEvery SideOpenReal ∧
    SideEvery SideOpenRest :=
  ⟨sideCloseLine, sideDirective, sideCloseAhead, sideCloseKeyValue, sideOpenProp, sideOpenNode,
    sideContentNode, sideIndicatorNode, sideColonNodeBreak, sideColonKeySide, sideColonExplicit,
    sideColonLine, sideColonNoKey, sideKeyStay, sideAheadValue, sideAheadSeq, sideCloseKeySeq,
    sideOpenReal, sideOpenRest⟩

/-- `BlockStack` has one constructor: `SDepth0` carries no open level to compare with `indents`. -/
lemma blockStack_eq {a b : SurfPos} (h : L4YAML.Proofs.StreamAccum.BlockStack a b) : a = b := by
  cases h; rfl

/-- The stop labels of `r`, without repeats. -/
def stops (r : String) : List String := (P757.stopsAll r).eraseDups

-- Accepted and parsed; behind `?⏎: ` each open side but `contentRest` had a stop until item 896 (`EntryLast`
-- admits the explicit `:` park).  `colonRest`'s stop left: the `:` right of the `?`'s level.
#guard ["?\n: a: b", "?\n: ! a: b", "? a\n: [b]: c", "?\n: :"].all fun r => cls r == 0 && (stops r).isEmpty
#guard cls "?\n :" == 0 && stops "?\n :" == ["colon: self-saved behind a separator"]
-- `contentRest`: its stops are in refused scans only, over the strings read.  Item 911: a property
-- behind a property of an earlier line is the scanner's dangling node, no stop.
#guard [": !\n!", "- !\n!", "? !\n!"].all fun r => cls r == 2 && (stops r).isEmpty
-- item 917: so is the body behind it
#guard cls "!\n! a" == 2 && (stops "!\n! a").isEmpty
-- Fuel 0/1/2 and the empty input: no stop.
#guard ["", "a", "a: b", "[a]", "- a"].all fun r => cls r == 0 && (stops r).isEmpty
-- No named refusal of item 828 has a stop before it.
#guard namedStops.all fun (_, _, n) => n == 0
-- Up to 3 characters: 693 parsed, 2 scanned and unparsed, 416 refused; no stop.
#guard sweep "a:-? \n[]&!".toList 3 == ([693, 2, 416], [])

end Tests.AdversarialInstantiation.P869
