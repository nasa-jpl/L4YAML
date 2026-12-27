module

public import Tests.AdversarialInstantiation.SlotTokenRows
import all Tests.AdversarialInstantiation.SlotTokenRows
import all Tests.AdversarialInstantiation.KeyRunRows
public meta import Tests.AdversarialInstantiation.SlotTokenRows
public import L4YAML.Proofs.Scanner.ScannerCorrectness

/-!
# Item 986 — a measured sample on `P983.TokenSurf` over `ScanPrefix`

Rows first, then a sample; no library edit.  Predictions, committed before any row is read:
* U1: `surfB` at every token of EVERY prefix state of every scan: 0 off, members and non-members.
* U2: between consecutive states the old tokens are kept, or a placeholder is filled in place: 0 other changes.
* U3: every appended token stands at the preprocessed cursor (`s_prep`'s position); every filled placeholder
  gets a position that was already a token's or the saved key's: no third kind.
* U4: `ScanInv` lifts to `ScanPrefix` in at most 25 lines off the library's seed and step lemmas, and gives
  `t.pos.offset ≤ sc.offset` only; that the offset is a prefix's byte size does NOT follow, and the sample
  STOPS at a fact needed per token-pushing step.
* U5: `SlotOf` / `Filled` do not give "the slot's token is not a placeholder" (only `≠ .key`); a state with
  `Kept` and a placeholder at the slot is constructed in at most 25 lines.
* U6: at most 150 non-blank lines.
-/

namespace Tests.AdversarialInstantiation.P986
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open Tests.AdversarialInstantiation.P961 Tests.AdversarialInstantiation.P975 Tests.AdversarialInstantiation.P983

/-- (i) `surfB` at every token of every prefix state (the seed and behind each step). -/
def surfRows (input : String) : List String :=
  (states input).flatMap fun s => s.tokens.toList.map fun t =>
    s!"{accOf input} {kind t.val} {if surfB input t.pos then "at" else "OFF"}"

def samePos (p q : YamlPos) : Bool := p.offset == q.offset && p.line == q.line && p.col == q.col

/-- (i), (ii) One row per token of `s'` at each step `sc → s'`: an old token `kept`; a placeholder `fill`ed,
with where its new position comes from (`key` = a saved key's of `sc`, `same` = unchanged, else `ELSE`); another
old token `CHANGED`; an appended token `push`ed at the preprocessed cursor (`cur`), at `sc`'s (`pre`), at a saved
key's (`key`) or `ELSE`; and `SHRINK` when `s'` has fewer tokens. -/
def stepRows (input : String) : List String :=
  (steps input).flatMap fun (sc, s') =>
    let a := accOf input
    let keys := sc.simpleKey.pos :: sc.simpleKeyStack.toList.map (·.pos)
    let cur := match scanNextToken_preprocess sc with | .ok (some (p, _)) => some p.currentPos | _ => none
    let old := sc.tokens.toList
    (if s'.tokens.size < sc.tokens.size then [s!"{a} SHRINK"] else []) ++
    s'.tokens.toList.zipIdx.map fun (t, i) =>
      match old[i]? with
      | some o =>
        if samePos o.pos t.pos && kind o.val == kind t.val && o.val == t.val then s!"{a} kept"
        else if isPh o.val then
          s!"{a} fill {kind t.val} {if samePos o.pos t.pos then "same" else if keys.any (samePos t.pos) then "key" else "ELSE"}"
        else s!"{a} CHANGED {kind o.val}>{kind t.val}"
      | none =>
        s!"{a} push {kind t.val} {if cur.any (samePos t.pos) then "cur" else if samePos sc.currentPos t.pos then "pre"
          else if keys.any (samePos t.pos) then "key" else "ELSE"}"


open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.KeySlot

lemma scanInv_seed (input : String) : ScanInv (scanSeed input) := by
  have h0 : ScanInv ((ScannerState.mk' input).emit .streamStart) := by
    have h_sz : ((ScannerState.mk' input).emit .streamStart).tokens.size = 1 := by
      rw [L4YAML.Proofs.ScannerProofs.emit_tokens_size, L4YAML.Proofs.ScannerProofs.mk'_tokens_empty]; simp
    constructor
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      rw [h_sz] at hi hj; omega
    · intro ⟨i, hi⟩
      rw [h_sz] at hi
      obtain rfl : i = 0 := by omega
      simp [ScannerState.emit, ScannerState.mk', ScannerState.currentPos]
  unfold scanSeed; dsimp only; split
  · exact consumeBOM_preserves_ScanInv _ h0
  · exact h0

/-- (iii) `ScanInv` on every scan prefix: the seed's, kept by the library's step lemma for `ScanInv` with the key's
validity from `dirInv_of_prefix`. -/
lemma scanInv_of_prefix {input : String} {sc : ScannerState} (path : ScanPrefix input sc) : ScanInv sc := by
  induction path with
  | seed => exact scanInv_seed input
  | step p h ih => exact scanNextToken_preserves_ScanInv _ _ ih (dirInv_of_prefix p).1.1 h

instance (s : ScannerState) (k : SimpleKeyState) : Decidable (SlotOf s k) := by unfold SlotOf Past; split <;> infer_instance
instance (s : ScannerState) : Decidable (Kept s) := by unfold Kept Filled; infer_instance

/-- (iv) "the slot's token is not a placeholder" does NOT follow from `Kept`: the scan of `a` behind its scalar,
with the slot's token made a placeholder, is `Kept` (not a scan prefix).  `Filled s k` is `SlotOf s k ∧
k.tokenIndex + 2 < s.tokens.size`; `SlotOf s k`, on `s.tokens.toList.drop (k.tokenIndex + 2)`: at `[]`,
`s.currentPos = k.pos`; at `t :: ts`, `t.pos = k.pos ∧ t.val ≠ .key ∧ Past k.pos s.currentPos ∧ ∀ u ∈ ts,
Past k.pos u.pos ∧ u.pos.line ≤ s.line`.  Nothing dropped: the only conjunct on the slot's `val` is `≠ .key`. -/
def phSlot : ScannerState :=
  let s := stateAt "a" 1
  { s with tokens := s.tokens.modify (s.simpleKey.tokenIndex + 2) fun t => { t with val := .placeholder } }
#guard phSlot.simpleKey.possible && (phSlot.tokens.toList.drop (phSlot.simpleKey.tokenIndex + 2)).map (kind ·.val) == ["ph"]
#guard decide (Kept phSlot) && decide (Kept (stateAt "a" 1))

/-- (iii) the per-step fact the induction stops at, STATED, not proved; rows: `stepRows` (`kept`, `fill … same`,
`push … cur`, nothing else). -/
def PushAt : Prop :=
  ∀ {s s' : ScannerState}, scanNextToken s = .ok (some s') → ∀ t ∈ s'.tokens.toList,
    (∃ o ∈ s.tokens.toList, o.pos = t.pos) ∨
      ∃ p c, scanNextToken_preprocess s = .ok (some (p, c)) ∧ t.pos = p.currentPos

/-- The cursor's half, STATED, not proved; rows: `curRows`. -/
def CursorSurf : Prop :=
  ∀ {input : String} {s p : ScannerState} {c : Char}, ScanPrefix input s →
    scanNextToken_preprocess s = .ok (some (p, c)) →
    ∃ pre suf, input.toList = pre ++ suf ∧ L4YAML.Proofs.CouplingBridge.listByteSize pre = p.offset

def curRows (input : String) : List String :=
  (steps input).map fun (sc, _) => match scanNextToken_preprocess sc with
    | .ok (some (p, _)) => s!"{accOf input} cursor {if surfB input p.currentPos then "at" else "OFF"}"
    | _ => s!"{accOf input} NO-PREPROCESS"

/-- (iii) the offset part of `TokenSurf`, by induction on the path, from the two stated facts. -/
lemma tokenSurf_offset (hP : PushAt) (hC : CursorSurf) : TokenSurf := by
  intro input sc path
  induction path with
  | seed =>
    have h0 : ∀ t ∈ ((ScannerState.mk' input).emit .streamStart).tokens.toList, t.pos.offset = 0 := by
      simp [ScannerState.emit, ScannerState.mk', ScannerState.currentPos]
    have h1 : ∀ t ∈ (scanSeed input).tokens.toList, t.pos.offset = 0 := by
      unfold scanSeed; dsimp only; split
      · rw [consumeBOM_preserves_tokens]; exact h0
      · exact h0
    intro t ht
    exact ⟨[], input.toList, rfl, by simpa [L4YAML.Proofs.CouplingBridge.listByteSize] using (h1 t ht).symm⟩
  | step p h ih =>
    intro t ht
    rcases hP h t ht with ⟨o, ho, hpos⟩ | ⟨q, c, hq, hpos⟩
    · rw [← hpos]; exact ih o ho
    · rw [hpos]; exact hC p hq

def expectedSurf : List (String × Nat) :=
  [("acc key at", 14105), ("acc ph at", 58286), ("acc prop at", 29980), ("acc tok at", 66477),
   ("ref key at", 8549), ("ref ph at", 55042), ("ref prop at", 18567), ("ref tok at", 63136)]
def expectedStep : List (String × Nat) :=
  [("acc fill key same", 2966), ("acc fill tok same", 2102), ("acc kept", 129619), ("acc push key cur", 430),
   ("acc push ph cur", 16056), ("acc push prop cur", 5848), ("acc push tok cur", 9757), ("ref fill key same", 1753),
   ("ref fill tok same", 1729), ("ref kept", 98836), ("ref push key cur", 529), ("ref push ph cur", 20854),
   ("ref push prop cur", 8200), ("ref push tok cur", 9646)]
def expectedCur : List (String × Nat) := [("acc cursor at", 15171), ("ref cursor at", 15915)]

public def collect : IO Tests.VerifiedSuiteResult := do
  let r ← P983.collect
  let state ← IO.mkRef ({ category := "P986" } : Tests.TestCollector)
  let all := pop ++ popLine
  check state "P986 every token of every prefix state at a surface position (0 off)" (tallyOf surfRows all == expectedSurf)
  check state "P986 per step: tokens kept, placeholders filled in place, pushes at the preprocessed cursor" (tallyOf stepRows all == expectedStep)
  check state "P986 the preprocessed cursor at a surface position at every step" (tallyOf curRows all == expectedCur)
  return { r with tests := r.tests ++ (← Tests.finish state) }

end Tests.AdversarialInstantiation.P986
