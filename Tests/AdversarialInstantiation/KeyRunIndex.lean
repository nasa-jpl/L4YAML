module

public import Tests.AdversarialInstantiation.KeyRunRows
import all Tests.AdversarialInstantiation.KeyRunRows
public meta import Tests.AdversarialInstantiation.KeyRunRows
public import L4YAML.Proofs.Scanner.KeySlot

/-!
# Item 976 — the `tokenIndex` lead of candidate B, priced (no proof of B, no library edit)

B′ = `KeyPropsB` with `ScanPrefix input sc` as a premise and `KeyRunFull` in the slot form
(`sc.simpleKey.tokenIndex + 2 ≤` the index of `t₁`).  Rows and a caller skeleton only; nothing here proves
B′, and the predictions are in the DOCS entry.
-/

namespace Tests.AdversarialInstantiation.P976
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.KeySlot
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.IndentStackCover
open Tests.AdversarialInstantiation.P961 Tests.AdversarialInstantiation.P975

/-- The library's invariant read at a saved key the cursor has left.  `kept_along`'s full conclusion is
`Kept s` = `(possible → Filled s s.simpleKey ∨ simpleKeyAllowed = true ∧ inFlow = false) ∧ ∀ k ∈ simpleKeyStack,
possible → Filled s k`, `Filled s k` = `SlotOf s k ∧ k.tokenIndex + 2 < s.tokens.size`, and `SlotOf` on
`tokens.drop (tokenIndex + 2) = t :: ts` = `t.pos = k.pos ∧ t.val ≠ .key ∧ Past k.pos s.currentPos ∧
∀ u ∈ ts, Past k.pos u.pos ∧ u.pos.line ≤ s.line`.  NOT USED here: the stacked keys (flow only; the step is at
depth 0), the size bound, `t.val ≠ .key`, the cursor's `Past`, and `u.pos.line ≤ s.line` (none speaks of a
token's place against the key, which is all the slot run reads). -/
lemma behind_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc)
    (hk : sc.simpleKey.possible = true) (ha : sc.simpleKeyAllowed = false) :
    ∀ t ∈ sc.tokens.toList.drop (sc.simpleKey.tokenIndex + 2),
      t.pos = sc.simpleKey.pos ∨ Past sc.simpleKey.pos t.pos := by
  have h := (((kept_along path).1 hk).resolve_right (by simp [ha])).1
  unfold SlotOf at h
  intro t ht
  split at h
  · next e => simp [e] at ht
  · next u us e =>
    rw [e] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact .inl h.1
    · exact .inr (h.2.2.2 t ht).1

/-- `KeyRunFull` with the run's first property at or behind the slots' token (`tokenIndex + 2 ≤` its index). -/
def keyFullSlotB (s : ScannerState) : Bool :=
  match s.tokens.toList.reverse with
  | t₂ :: r => t₂.val.isNodeProperty &&
      (match r.dropWhile (fun t => isPh t.val) with
        | t₁ :: r' => t₁.val.isNodeProperty && decide (s.simpleKey.tokenIndex + 2 ≤ r'.length)
        | [] => false)
  | [] => false

/-- Per asked step (975's `keyNec` at a `&` / `!`): member or not, then the offset, index and slot readings. -/
def ixRows (input : String) : List String :=
  let acc := match parseYaml input with | .ok _ => "acc" | .error _ => "ref"
  (steps input).filterMap fun (sc, _) =>
    match scanNextToken_preprocess sc with
    | .ok (some (_, c)) =>
      if sc.flowLevel == 0 && (c == '&' || c == '!') && keyNec sc then
        some s!"{acc} full={fullB sc.tokens.toList} off={keyFullB sc} ix={keyFullIxB sc} slot={keyFullSlotB sc}"
      else none
    | _ => none

def ixTally (ins : List String) : List (String × Nat) :=
  let all := ins.flatMap ixRows
  (all.eraseDups.mergeSort (· ≤ ·)).map fun k => (k, (all.filter (· == k)).length)

def expectedIx : List (String × Nat) :=
  [("acc full=false off=false ix=false slot=false", 1872), ("acc full=true off=false ix=false slot=false", 1404),
   ("acc full=true off=true ix=true slot=true", 320), ("ref full=false off=false ix=false slot=false", 2520),
   ("ref full=true off=false ix=false slot=false", 1324), ("ref full=true off=true ix=true slot=true", 448)]
-- The model of item 975 is the one state where the readings part: offset false, both index forms true.
#guard fullB cm.tokens.toList && !keyFullB cm && keyFullIxB cm && keyFullSlotB cm

/-- B′'s row at an asked step (item 975's filter; every state is a scan prefix by construction): member or
not, the class with the slot run for `KeyRunFull`, the sides that hold (`L` landing on a later line, `C` column 0,
`O` no offset moved, `R` the slot run, `A` / `T` the duplicate kinds), and 975's `gain` / `gram` marks. -/
def rowsB' (input : String) : List String :=
  let acc := match parseYaml input with | .ok _ => "acc" | .error _ => "ref"
  (steps input).zipIdx.filterMap fun ((sc, s'), n) =>
    match scanNextToken_preprocess sc with
    | .ok (some (p, c)) =>
      let content := (match scanNextToken_dispatchFlowIndicators (adOf p) c with | .ok (some _) => false | _ => true) &&
        (match scanNextToken_dispatchBlockIndicators (adOf p) c with | .ok none => true | _ => false) &&
        !atDocumentStart p && !atDocumentEnd p
      if sc.flowLevel == 0 && (c == '&' || c == '!') && content && keyNec sc then
        let sides := [("L", decide (sc.line < p.line)), ("C", sc.col == 0), ("O", p.offset == sc.offset),
          ("R", keyFullSlotB sc), ("A", c == '&' && lastKind sc == some true), ("T", c == '!' && lastKind sc == some false)]
        let held := String.join ((sides.filter (·.2)).map (·.1))
        let keptNec := keyNec s' && s'.simpleKey.pos.col == sc.simpleKey.pos.col && levelsOf s' == levelsOf sc
        let cls := if held != "" then "residue " ++ held else if keptNec then "kept" else "REFUTE?"
        some s!"{acc} | {n} | {cls}{if held == "" && fullB sc.tokens.toList then " gain" else ""}{
          if gramB input sc s' then " gram" else ""}"
      else none
    | _ => none

def tallyB' (ins : List String) : List (String × Nat) :=
  let all := ins.flatMap fun i => (rowsB' i).map fun r =>
    match r.splitOn " | " with | [a, _, c] => a ++ " " ++ c | _ => r
  (all.eraseDups.mergeSort (· ≤ ·)).map fun k => (k, (all.filter (· == k)).length)

def expectedB' : List (String × Nat) :=
  [("acc kept gain gram", 1092), ("acc kept gram", 896), ("acc residue L", 932), ("acc residue LA", 280),
   ("acc residue LR", 280), ("acc residue LRT", 40), ("acc residue LT", 76), ("ref kept gain gram", 972),
   ("ref kept gram", 1168), ("ref residue L", 1212), ("ref residue LA", 392), ("ref residue LR", 392),
   ("ref residue LRT", 56), ("ref residue LT", 100)]
#guard rowsB' in1 == ["acc | 3 | residue L", "acc | 4 | residue L", "acc | 5 | kept gain gram"]
#guard rowsB' in2 == ["acc | 3 | kept gram", "acc | 4 | residue LRT", "acc | 5 | kept gain gram"]

/-! ## B′ and its skeleton: the caller with `path`, the slot run in the rest -/

/-- `PropFull` with its first property at or behind the saved key's slot: a scanner-state index (rule 8). -/
def KeyRunSlot (sc : ScannerState) : Prop :=
  ∃ ts t₁ mid t₂, sc.tokens.toList = ts ++ t₁ :: (mid ++ [t₂]) ∧ t₁.val.isNodeProperty = true ∧
    t₂.val.isNodeProperty = true ∧ (∀ m ∈ mid, m.val = .placeholder) ∧ sc.simpleKey.tokenIndex + 2 ≤ ts.length

/-- `PropRunOwed` with the slot run for `PropFull`. -/
def PropRunOwedB' (sc s_prep : ScannerState) (c : Char) : Prop :=
  sc.line < s_prep.line ∨ sc.col = 0 ∨ s_prep.offset = sc.offset ∨
    KeyRunSlot sc ∨ (c = '&' ∧ AnchorLast sc) ∨ (c = '!' ∧ TagLast sc)

/-- **B′, stated, not proved**: `keyProps_of_props` on a scan prefix, its three landing sides folded as
`propLanding_sides` folds them, the slot run for `PropFull`.  Its proof is where `behind_of_prefix` (hence
`kept_along`) would be read: at `¬ KeyRunSlot sc` under `PropFull sc`, the slot's token is `t₂` or in `mid`. -/
def KeyPropsB' : Prop :=
  ∀ {input : String} {sp_start : SurfPos} {sc s_prep s' : ScannerState} {c : Char} {ks : List FrameLevel},
    ScanPrefix input sc → TKeyFramesOn true ks sp_start sc → sc.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c → c = '&' ∨ c = '!' →
    (∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e) →
    (TKeyFramesOn true ks sp_start s' ∧ s'.simpleKey.pos.col = sc.simpleKey.pos.col ∧
        levelsOf s' = levelsOf sc) ∨ PropRunOwedB' sc s_prep c

/-- What each of the three call sites of `propKey_of_propKey` holds (`hT`, `hPK hcl`, `h0`, `hp`, `hcs`, `h_ok`,
`hc`) plus the `path` its `block` binds, gives the key off B′.  Restated (item 1010): `¬ PropRunOwed` no longer
refutes the rest alone — the library reads `PropRunFull` (adjacent tokens), the slot run allows reservations
between its two properties — so the run is sent there by `hrun`.  DEAD (item 1010): no scanned state of six
populations, read twice, has the slot run with a reservation inside it (`midRow`), so `hrun` is not justified
by a counterexample; the lemma has no caller. -/
lemma propKey_of_propKeyB' (B : KeyPropsB') {input : String} {sp_start : SurfPos} {sc s_prep s' : ScannerState}
    {c : Char} (path : ScanPrefix input sc) (hT : TFrames0 sp_start sc) (hK : PropKey sp_start sc)
    (h0 : sc.flowLevel = 0) (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_c : ContentStep s_prep s' c) (h_ok : scanNextToken sc = .ok (some s')) (hc : c = '&' ∨ c = '!')
    (hno : ¬ PropRunOwed sc s_prep c) (hrun : KeyRunSlot sc → PropRunFull sc) : PropKey sp_start s' := by
  have h_back : ∀ e, ForbiddenFree.DocFree s' e → ForbiddenFree.DocFree sc e := by
    obtain ⟨_, _, _, _, _, _, _, _, h_corr, _⟩ := id hT
    exact docFree_back h_corr h_ok h_pre h_c.not_boundary
  have hMc := (ContentStep.marksLe_prep h_c).trans (L4YAML.Proofs.PendingKeySound.preprocess_marksLe h_pre)
  have hno' : ¬ PropRunOwedB' sc s_prep c := fun h => hno <| by
    rcases h with h | h | h | ⟨ts, t₁, mid, t₂, h, h1, h2, hm, ho⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl (hrun ⟨ts, t₁, mid, t₂, h, h1, h2, hm, ho⟩))))
    · exact .inr (.inr (.inr (.inr h)))
  rcases hK with hK | ⟨ks, hK, hl⟩
  · obtain ⟨hK', hcol, hlv⟩ := (B path hK.1 h0 h_pre h_c hc h_back).resolve_right hno'
    exact .inl ⟨by rw [pendLevels_of_eq hlv]; exact hK'.remark hMc _, fun l ks hl => by
      rw [hlv] at hl; rw [hcol]; exact hK.2 l ks hl⟩
  · obtain ⟨hK', hcol, hlv⟩ := (B path hK h0 h_pre h_c hc h_back).resolve_right hno'
    exact .inr ⟨ks, hK'.remark hMc _, by rw [hlv, hcol]; exact hl⟩

#print axioms propKey_of_propKeyB'

/-! ## Item 1010 — is the hypothesis `hrun` of the two skeletons needed on a scan?

`PropRunOwedB.owed` (item 975) and `propKey_of_propKeyB'` gained `hrun : run → PropRunFull`.  The old
statements fail only at a state where the candidate's run holds with a reservation between its two
properties (then `PropRunFull` is false: the token before the last is a placeholder) and no other disjunct
of `PropRunOwed` holds.  `midRow` counts, over every scan step before a `&` / `!`: the steps, the states
where the run holds with a non-empty `mid` (offset reading, slot reading), and those of them where the
landing and same-kind disjuncts are false too; last, over EVERY scan step, the states whose tokens end
property, reservations, property wherever the saved key stands (the mirror is not vacuous: that shape is
scanned, with the first property the previous node's — item 1003's stop class).  A search on Boolean
mirrors, not a proof.

Read twice on six populations (`aheadrestsweep mid POP`): no scanned state has either run with a
reservation inside it.  So the old statements are NOT shown false on a scan, `hrun` is not justified by a
counterexample, and neither is proved from `ScanPrefix` here: both candidates are recorded DEAD (item 1010's
entry), their lemmas kept under `hrun`; neither has a caller. -/

/-- The candidate's run with at least one reservation between its two properties. -/
def midB (slot : Bool) (s : ScannerState) : Bool :=
  match s.tokens.toList.reverse with
  | t₂ :: r => t₂.val.isNodeProperty && (r.head?.map (fun t => isPh t.val)).getD false &&
      (match r.dropWhile (fun t => isPh t.val) with
        | t₁ :: r' => t₁.val.isNodeProperty &&
            (if slot then decide (s.simpleKey.tokenIndex + 2 ≤ r'.length)
             else decide (s.simpleKey.pos.offset ≤ t₁.pos.offset))
        | [] => false)
  | [] => false

/-- Tokens end property, reservations (≥ 1), property — wherever the saved key stands. -/
def midShape (s : ScannerState) : Bool :=
  match s.tokens.toList.reverse with
  | t₂ :: r => t₂.val.isNodeProperty && (r.head?.map (fun t => isPh t.val)).getD false &&
      (((r.dropWhile (fun t => isPh t.val)).head?.map (fun t => t.val.isNodeProperty)).getD false)
  | [] => false

/-- (steps before a `&` / `!`, run with `mid ≠ []` by offset, by slot, old implication failing by offset, by
slot, states of any step with the bare shape, first two inputs with a run). -/
def midRow (rs : List String) : Nat × Nat × Nat × Nat × Nat × Nat × List String := Id.run do
  let mut n := 0; let mut mo := 0; let mut ms := 0; let mut fo := 0; let mut fs := 0; let mut sh := 0; let mut ex := #[]
  for i in rs do
    for (sc, _) in steps i do
      if midShape sc then sh := sh + 1
      match scanNextToken_preprocess sc with
      | .ok (some (p, c)) =>
        if c == '&' || c == '!' then
          n := n + 1
          let other := decide (sc.line < p.line) || sc.col == 0 || p.offset == sc.offset ||
            (c == '&' && lastKind sc == some true) || (c == '!' && lastKind sc == some false)
          if midB false sc then mo := mo + 1
          if midB true sc then ms := ms + 1
          if midB false sc && !other then fo := fo + 1
          if midB true sc && !other then fs := fs + 1
          if (midB false sc || midB true sc) && ex.size < 2 then ex := ex.push i
      | _ => pure ()
  return (n, mo, ms, fo, fs, sh, ex.toList)

/-- `midRow` on item 975's own population or on a given one, for the sweep executable. -/
public def midReport (name : String) (rs0 : List String) : String :=
  let rs := if name == "p975" then P975.pop else rs0
  s!"mid {name}: {rs.length} inputs, {repr (midRow rs)}"

#guard midRow P975.pop == (13264, 0, 0, 0, 0, 2948, [])

public def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P975.collect
  let state ← IO.mkRef ({ category := "P976" } : Tests.TestCollector)
  check state "P976 offset, index and slot readings of the key's run agree at all 7,888 asked steps"
    (ixTally pop == expectedIx)
  check state "P976 B′ on 7,888 asked steps: no decidable refutation; the slot run never holds off a later-line landing"
    (tallyB' pop == expectedB')
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P976
