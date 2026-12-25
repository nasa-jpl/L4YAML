import Tests.Guards.Proofs.BlockBareWalk

/-!
# `FlowWalk` behind three named goals (item 934): PRICED; the three since proved (item 936)

`flowWalk_of` derives `FlowWalk` from `WholeOpens`, `PartOpens` and `CloseClash`; none is proved here (they are in
`FlowWalkProof.lean`) and no leaf is paid.  Inside flow the head is the innermost open collection's entry at the cursor,
then its rest and the enclosing ones; the walk stops in the entry, so the levels' tails and the rest of the stream are not
read.  The head reads at `floor s` by its own text, so no goal has a scanner premise and `flowWalk_of` does not use
`ScanPrefix`.

The indices (Rule 8): `a`, `m`, `b` are surface positions; `e`, `e'` the reading's events and `n`, `c` the production's own
indentation and context (obligations); `i`, `s` the input and the scanner state; `top` the innermost collection's kind, read
off `s.flowStack`, and `atOpen s`, `floor s`, `surf i s` projections of the state.  None ranges over the scan's history; no
goal has a `TraceOf` premise.
-/

namespace L4YAML.Tests.Guards.QuoteReadingAt
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix levelsOf)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere

/-- the last real token opens a collection or is a `,`: the entry at the cursor is a whole one -/
def atOpen (s : ScannerState) : Bool := (realToks s).head?.any fun t =>
  t.val == .flowSequenceStart || t.val == .flowMappingStart || t.val == .flowEntry

/-- PROVED (`wholeOpens`, item 936): a whole entry behind its separation opens a node at a quote -/
def WholeOpens : Prop := ∀ (n : Nat) (c : YamlContext) (top : Bool) (a m : SurfPos) (e : List Event),
  TSeq (OSep n c) (if top then TFlowSeqEntry n c else TFlowMapEntry n c) a m e → Hd Q (skipSep a) → Opens n (skipSep a)

/-- PROVED (`partOpens`, item 936): the entry behind any other token, its collection's rest behind it, opens a node there -/
def PartOpens : Prop := ∀ (n : Nat) (c : YamlContext) (i : String) (s : ScannerState) (top : Bool) (a m b : SurfPos)
  (e e' : List Event), atOpen s = false → (FlowEntry n c i s top).1 a m e → FlowTail n c top m b e' →
  Hd Q (skipSep a) → Opens n (skipSep a)

/-- PROVED (`closeClash`, item 936): a collection closed with no entry does not stand at a quote -/
def CloseClash : Prop := ∀ (n : Nat) (c : YamlContext) (i : String) (s : ScannerState) (top : Bool) (a b : SurfPos)
  (e : List Event), (FlowEntry n c i s top).2 a b e → ¬ Hd Q (skipSep a)

/-! ## The glue -/

lemma entry_whole {n : Nat} {c : YamlContext} {i : String} {s : ScannerState} {top : Bool} (h : atOpen s = true) :
    (FlowEntry n c i s top).1 = TSeq (OSep n c) (if top then TFlowSeqEntry n c else TFlowMapEntry n c) := by
  unfold atOpen at h
  unfold FlowEntry
  rcases hr : (realToks s).head? with _ | t
  · simp [hr] at h
  · simp only [hr, Option.any_some, Option.map_some] at h ⊢
    cases hv : t.val <;> simp_all

/-- the open collections at a quote: the innermost one's entry opens a node there -/
lemma inner_opens (hW : WholeOpens) (hP : PartOpens) (hC : CloseClash) {n : Nat} {c : YamlContext} {i : String}
    {s : ScannerState} {st : List Bool} {a b : SurfPos} {e : List Event} (h : FlowInner n c i s st a b e)
    (hq : Hd Q (skipSep a)) : Opens n (skipSep a) := by
  cases st with
  | nil => exact h.elim
  | cons top rest =>
    cases h; rename_i h _
    cases h with
    | right _ _ _ h => exact (hC _ _ _ _ _ _ _ _ h hq).elim
    | left _ _ _ h =>
      cases h; rename_i h ht
      cases ho : atOpen s
      · exact hP _ _ _ _ _ _ _ _ _ _ ho h ht hq
      · exact hW _ _ _ _ _ _ (entry_whole ho ▸ h) hq

/-- **`FlowWalk` from the three open goals.** -/
lemma flowWalk_of (hW : WholeOpens) (hP : PartOpens) (hC : CloseClash) : FlowWalk := by
  intro i s _ hCu hf
  have hd : ∀ (q : SurfPos) (c : Char), c = '"' ∨ c = '\'' → q.chars.head? = some c → Hd Q q := by
    rintro ⟨_ | ⟨ch, r⟩, col⟩ c hc hq
    · cases hq
    · obtain rfl : ch = c := by simpa using hq
      exact ⟨_, _, _, rfl, hc⟩
  suffices h : Hd Q (skipSep (surf i s)) → Opens (floor s) (skipSep (surf i s)) from
    ⟨fun hq => (h (hd _ _ (.inl rfl) hq)).reads.1 hq, fun hq => (h (hd _ _ (.inr rfl) hq)).reads.2 hq⟩
  intro hq
  obtain ⟨fin, ev, hCu, -⟩ := hCu
  cases hCu; rename_i hH _
  simp only [OwedStatement.Head, hf, ↓reduceIte, FlowHead] at hH
  cases hH with
  | left _ _ _ h => cases h; rename_i h _; exact inner_opens hW hP hC h hq
  | right _ _ _ h => cases h; rename_i h _; exact inner_opens hW hP hC h hq

end L4YAML.Tests.Guards.QuoteReadingAt
