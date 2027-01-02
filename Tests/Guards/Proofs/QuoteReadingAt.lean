import L4YAML.Proofs.GrammarEquivalence.DoubleQuotedWalk
import Tests.Guards.Proofs.OwedAliasBridges
import L4YAML.Proofs.GrammarEquivalence.OwedHereFlow

/-!
# `QuoteReadingAt` from three walks of the cursor (item 925): PRICED; the three walks since proved

`quoteReadingAt_of_walks` derives `QuoteReadingAt` from three named hypotheses, `BlockBare`, `BlockProp` and `FlowWalk`;
none is proved here, none is discharged, and no leaf is paid.  Each says one thing of the cursor relation `Owed.here`: where
its separations end at a quote, the grammar reads that quoted scalar there, a double-quoted one at the indentation of the
open levels (`floor`).  Their rows (`P925`) decide that text, with the Bool twin of `Owed` for `Cursor` and the grammar's
mirror for the reading, neither proved equal to its `Prop`.  What is proved is the rest: the scanner lands where the cursor's
separations end, `currentIndent + 1` is at most `floor`, a double-quoted reading survives a smaller indentation, and a flow
node that opens at a quote is that scalar (`Opens.reads`, which the walks will spend).

The indices (Rule 8): `q`, `y`, `m` are surface positions; `s`, `p` scanner states; `floor s`, `p.currentIndent` projections
of them; `n`, `k` in the grammar lemmas the production's own indentation.  None ranges over the scan's history, and no walk
has a `TraceOf` premise: membership is not used.
-/

namespace L4YAML.Tests.Guards.QuoteReadingAt
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix corr_of_prefix levelsOf frameOf)
open L4YAML.Proofs.ScalarProduction (peek_some_sp)
open L4YAML.Tests.Guards.OwedStatement (Cursor topWidth propsOf surf)
open L4YAML.Tests.Guards.OwedHere (land_skip surf_of_corr input_of_prefix)
open L4YAML.Tests.Guards.OwedStepFacts (topWidth_eq)
open L4YAML.Tests.Guards.DoubleQuotedWalk (QuoteReadingAt)

/-! ## A double-quoted reading at a smaller indentation -/

lemma prefix_down {n m : Nat} {a b : SurfPos} (h : SFlowLinePrefix n a b) (hm : m ≤ n) : SFlowLinePrefix m a b := by
  cases h; rename_i u hi ho
  induction hi generalizing m with
  | zero s => obtain rfl : m = 0 := by omega
              exact .mk _ _ _ _ (.zero _) ho
  | succ n r col s' hi ih =>
    cases m with
    | zero =>
      have h := ih (Nat.zero_le n) ho
      cases h; rename_i v h0 hs
      cases h0
      refine .mk _ _ _ _ (.zero _) (.some _ _ (.whites _ _ (.mk _ _ _ (.space _ _) ?_)))
      cases hs with
      | none => exact .nil _
      | some _ hs => cases hs with
        | whites => rename_i hs; cases hs; rename_i h1 h2; exact .cons _ _ _ h1 h2
    | succ m =>
      have h := ih (Nat.le_of_succ_le_succ hm) ho
      cases h; rename_i v h1 hs
      exact .mk _ _ _ _ (.succ _ _ _ _ h1) hs

lemma empty_down {n m : Nat} {a b : SurfPos} (h : SLEmpty n .flowIn a b) (hm : m ≤ n) : SLEmpty m .flowIn a b := by
  cases h with
  | block => rename_i hc _ _; simp at hc
  | flow =>
    rename_i hc ho hb
    refine .flow _ _ _ _ _ hc ?_ hb
    cases ho with
    | none => exact .none _
    | some _ h => exact .some _ _ (prefix_down h hm)
  | flowLt =>
    rename_i hc hl hb
    obtain ⟨j, hj, hi⟩ := hl
    by_cases hjm : j < m
    · exact .flowLt _ _ _ _ _ hc ⟨j, hjm, hi⟩ hb
    · exact .flow _ _ _ _ _ hc (.some _ _ (prefix_down (.mk _ _ _ _ hi (.none _)) (by omega))) hb

lemma empties_down {n m : Nat} {a b : SurfPos} (h : GStar (SLEmpty n .flowIn) a b) (hm : m ≤ n) :
    GStar (SLEmpty m .flowIn) a b := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ h _ ih => exact .cons _ _ _ (empty_down h hm) ih

lemma lines_down {n m : Nat} {a b : SurfPos} (h : SNbDoubleMultiLine n a b) (hm : m ≤ n) : SNbDoubleMultiLine m a b := by
  induction h with
  | single _ _ h => exact .single _ _ _ h
  | multi _ _ _ _ _ h hb _ ih =>
    refine .multi _ _ _ _ b _ h ?_ ih
    cases hb with
    | escaped _ h =>
      cases h; rename_i h1 h2 h3 h4 h5
      exact .escaped _ _ _ (.mk _ _ _ _ _ _ _ h1 h2 h3 (empties_down h4 hm) (prefix_down h5 hm))
    | flowFold => rename_i h1 h2 h3; exact .flowFold _ _ _ _ _ h1 (empties_down h2 hm) (prefix_down h3 hm)

/-- **A double-quoted reading at `n` is one at every smaller indentation; in a key, at every indentation.** -/
lemma dq_down {n m : Nat} {k : YamlContext} {q y : SurfPos} (h : SCDoubleQuoted n k q y)
    (hm : m ≤ n ∨ k = .blockKey ∨ k = .flowKey) : SCDoubleQuoted m k q y := by
  cases h; rename_i h1 ht h2
  refine .mk _ _ _ _ _ _ h1 ?_ h2
  cases k <;> simp only [SNbDoubleText, reduceCtorEq, or_false] at ht hm ⊢ <;>
    first | exact ht | exact lines_down ht hm

/-! ## The open goals -/

/-- the indentation `Head` reads the open levels' content at -/
def floor (s : ScannerState) : Nat := if (levelsOf s).isEmpty then 0 else topWidth s + 1

/-- the grammar reads the quoted scalar that opens at `q`: `"` at indentation `n`, `'` at some indentation -/
def Reads (n : Nat) (q : SurfPos) : Prop :=
  (q.chars.head? = some '"' → ∃ k y, SCDoubleQuoted n k q y) ∧
  (q.chars.head? = some '\'' → ∃ n k y, SCSingleQuoted n k q y)

/-- a walk of the cursor relation, over the scan states in `C`: where its separations end at a quote, that scalar reads -/
def Walk (C : ScannerState → Prop) : Prop := ∀ (i : String) (s : ScannerState), ScanPrefix i s → Cursor i s → C s →
  Reads (floor s) (skipSep (surf i s))

/-- outside flow, no property in front of the cursor; proved: `blockBare` (`BlockBareWalk.lean`) -/
def BlockBare : Prop := Walk fun s => s.flowLevel = 0 ∧ propsOf s = []
/-- outside flow, behind a property; proved: `blockProp` (`BlockPropWalk.lean`) -/
def BlockProp : Prop := Walk fun s => s.flowLevel = 0 ∧ propsOf s ≠ []
/-- PROVED (`flowWalk`, item 936): inside flow, a property in front or not -/
def FlowWalk : Prop := Walk fun s => s.flowLevel ≠ 0

/-! ## What is not open -/

/-- the scanner lands on `c` where the separations behind the cursor end -/
lemma landing {i : String} {s p : ScannerState} {c : Char} {q : SurfPos} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hq : ScannerSurfCorr p q) (hc : c = '"' ∨ c = '\'') :
    skipSep (surf i s) = q ∧ q.chars.head? = some c := by
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨sq, hsq, hs⟩ := land_skip hcorr hpre
  obtain rfl : sq = q := (surf_of_corr rfl hsq).symm.trans (surf_of_corr rfl hq)
  obtain ⟨r, rfl⟩ := peek_some_sp hq (L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ hpre)
  refine ⟨?_, rfl⟩
  rw [surf_of_corr (input_of_prefix path) hcorr, hs, skipSep_stop]
  rcases hc with rfl | rfl <;> simp [SepStop]

/-- the landing's `currentIndent + 1` is at most the indentation the cursor's content is read at -/
lemma indent_floor {i : String} {s p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) : (p.currentIndent + 1).toNat ≤ floor s := by
  have hb := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have hle := L4YAML.Proofs.StreamAccum.preprocess_currentIndent_le hpre hb.mono hb.base
  have ht := topWidth_eq path
  unfold floor; split
  · rename_i h
    have hk := (L4YAML.Proofs.IndentReplay.indentReplay_of_prefix path).1.1
    have hd : s.indents.toList.drop 1 = [] := by
      cases hl : s.indents.toList.drop 1 with
      | nil => rfl
      | cons e r =>
        simp only [levelsOf, hl, List.isEmpty_iff, List.flatMap_eq_nil_iff, List.mem_reverse] at h
        have := h e (by simp)
        unfold frameOf at this; split at this <;> simp at this
    have : s.currentIndent = -1 := by
      unfold ScannerState.currentIndent
      rw [← Array.getLast?_toList]
      rcases hl : s.indents.toList with _ | ⟨a, r⟩
      · simp
      · rw [hl] at hd hk; simp at hd hk; subst hd; simp [hk.1]
    omega
  · omega

/-- the grammar reads a flow node from `q`, at indentation `n` or deeper, or as a key: what a walk meets at its landing -/
def Opens (n : Nat) (q : SurfPos) : Prop :=
  ∃ k c m e, TFlowNode k c q m e ∧ (n ≤ k ∨ c = .blockKey ∨ c = .flowKey)

/-- a flow node that opens at a quote is that quoted scalar: the row's reader, for the walks' proofs -/
lemma Opens.reads {n : Nat} {q : SurfPos} (h : Opens n q) : Reads n q := by
  obtain ⟨k, c, m, e, h, hn⟩ := h
  obtain ⟨cs, col⟩ := q
  constructor <;> intro hq <;> cases cs with
    | nil => cases hq
    | cons ch r =>
      cases hq
      cases h with
      | alias _ _ _ _ _ h => cases h.1
      | propsContent _ _ _ _ _ _ _ _ h => rcases props_head h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | propsEmpty _ _ _ _ _ h => rcases props_head h with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
      | content _ _ _ _ _ h =>
        cases h with
        | plain _ _ _ _ h => exact (plain_not_lit h (.mk _ _) (by decide) (by decide)).elim
        | flowSeq _ _ _ _ _ h => cases h <;> cases ‹GLit '[' _ _›
        | flowMap _ _ _ _ _ h => cases h <;> cases ‹GLit '{' _ _›
        | singleQ _ _ _ _ h => first | exact ⟨_, _, _, h⟩ | (cases h; rename_i h _ _; cases h)
        | doubleQ _ _ _ _ h => first | exact ⟨_, _, dq_down h hn⟩ | (cases h; rename_i h _ _; cases h)

/-- **`QuoteReadingAt` from the three walks.** -/
lemma quoteReadingAt_of_walks (hB : BlockBare) (hP : BlockProp) (hF : FlowWalk) : QuoteReadingAt := by
  intro i s p c q _ path hO hpre hq
  have reads : c = '"' ∨ c = '\'' → Reads (floor s) q ∧ q.chars.head? = some c := fun hc => by
    obtain ⟨hs, hd⟩ := landing path hpre hq hc
    refine ⟨hs ▸ ?_, hd⟩
    by_cases hf : s.flowLevel = 0
    · by_cases hp : propsOf s = []
      · exact hB i s path hO.here ⟨hf, hp⟩
      · exact hP i s path hO.here ⟨hf, hp⟩
    · exact hF i s path hO.here hf
  constructor
  · rintro rfl
    obtain ⟨hr, hd⟩ := reads (.inl rfl)
    obtain ⟨k, y, h⟩ := hr.1 hd
    exact ⟨k, y, dq_down h (.inl (indent_floor path hpre))⟩
  · rintro rfl
    obtain ⟨hr, hd⟩ := reads (.inr rfl)
    exact hr.2 hd

end L4YAML.Tests.Guards.QuoteReadingAt
