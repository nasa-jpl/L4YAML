module

public import Tests.AdversarialInstantiation.KeyRunRows
import all Tests.AdversarialInstantiation.KeyRunRows
public meta import Tests.AdversarialInstantiation.KeyRunRows
public import L4YAML.Proofs.Scanner.KeySlot

/-!
# Item 976 — the `tokenIndex` lead of candidate B, priced (no proof of B, no library edit)

## B′, predictions (committed before its rows are read)

B′ = `KeyPropsB` with `ScanPrefix input sc` as a premise and `KeyRunFull` in the slot form
(`sc.simpleKey.tokenIndex + 2 ≤` the index of `t₁`).
* S0 (already READ, not a prediction): the slot and offset readings agree at all 7,888 asked steps.
* S1: so B′'s classes are item 975's, row for row: no `REFUTE?`; 4,128 kept, each with the grammar mark.
* S2: item 961's two inputs: step 5 is `kept gain key gram` under B′.
* S3: of B′'s six sides, two are EMPTY on the asked steps: `sc.col = 0` and `s_prep.offset = sc.offset`;
  the landing side, the slot run, and both duplicate sides are inhabited at members and at non-members.
* S4: the skeleton compiles in at most 60 lines; `path` is in scope at all three call sites; `kept_along`
  is read in one place only, behind the slot run (not on the caller's side).
* S5: at most 150 non-blank lines in all (56 spent).
-/

namespace Tests.AdversarialInstantiation.P976
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.KeySlot
open Tests.AdversarialInstantiation.P961 Tests.AdversarialInstantiation.P975

/-- The library's invariant on a scan prefix, read at a saved key the cursor has left: every token from
`tokenIndex + 2` on stands at the key's position or strictly behind it. -/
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

#eval ixTally pop
#eval ixTally pop
#eval (fullB cm.tokens.toList, keyFullB cm, keyFullIxB cm, keyFullSlotB cm)

-- The converse, searched and not found (`exact?` closed nothing; a search, not a proof that none can be stated):
--   ScanPrefix input sc → sc.simpleKey.possible = true → sc.simpleKeyAllowed = false →
--     ∀ t ∈ sc.tokens.toList.take sc.simpleKey.tokenIndex, Past t.pos sc.simpleKey.pos

end Tests.AdversarialInstantiation.P976
