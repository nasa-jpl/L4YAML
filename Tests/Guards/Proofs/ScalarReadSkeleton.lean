module

public import Tests.Guards.Proofs.ScalarReadPrice

/-!
# Item 1006 — `ScalarRead` on its named missing pieces

Assembly only: every fact not in the tree is a hypothesis, a `def … : Prop` below, and none is proved here.  `d` is
whether no property stands in front (`(propsOf s).isEmpty = d`); the pieces of the two sides are apart.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.ScalarReadSkeleton
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.PreprocessIndentStable (minContentIndentOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.HereBlockPrice L4YAML.Tests.Guards.ScalarReadPrice

/-! ## The grammar's pieces -/

/-- Separations only: the open levels' tails and the rest of the stream do not read a `|` or `>`. -/
def SepsBar : Prop := ∀ i s b m fin e₂ e₃, Hd BarP (skipSep b) → Tails i s (levelsOf s) b m e₂ → Rest m fin e₃ →
  fin.chars = [] → False

/-- Behind a finished node with no property in front, only separations are read. -/
def FinishedBar : Prop := ∀ i s b e, (propsOf s).isEmpty = true → parkOf s = .finished →
  Hd BarP (skipSep (surf i s)) → BlockHead i s (surf i s) b e → skipSep b = skipSep (surf i s)

/-- No property in front: a scalar the park's production reads stands right of no open level. -/
def BareCut : Prop := ∀ i s b e, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = true →
  Hd BarP (skipSep (surf i s)) → Node i s (surf i s) b e → BarAt (nodeN s) (skipSep (surf i s)) b →
  cutLevels (skipSep (surf i s)).col (levelsOf s) = levelsOf s

/-- Behind a property the six alternatives read separations only, or the scalar under the park's indentation. -/
def PropBar : Prop := ∀ i s b e, (propsOf s).isEmpty = false → Hd BarP (skipSep (surf i s)) →
  BlockHead i s (surf i s) b e → skipSep b = skipSep (surf i s) ∨
    (BarAt (nodeN s) (skipSep (surf i s)) b ∧ parkOf s ≠ .finished ∧ parkOf s ≠ .other)

/-- `BareCut` behind a property. -/
def PropCut : Prop := ∀ i s b e, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = false →
  Hd BarP (skipSep (surf i s)) → BlockHead i s (surf i s) b e → BarAt (nodeN s) (skipSep (surf i s)) b →
  cutLevels (skipSep (surf i s)).col (levelsOf s) = levelsOf s

/-! ## The scanner's pieces -/

/-- The state a step preprocesses to at a `|` or `>` stands where the separations end. -/
def SurfBar : Prop := ∀ i s p c, ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) → c = '|' ∨ c = '>' →
  surf i p = skipSep (surf i s)

/-- The step ends at the computed stop under the scanner's own indentation. -/
def StopBar : Prop := ∀ i s s' p c, ScanPrefix i s → scanNextToken s = .ok (some s') →
  scanNextToken_preprocess s = .ok (some (p, c)) → Arm.blockScalar.At p c s' →
  blockScalarStop (minContentIndentOf p) (surf i p) = some (surf i s')

/-- The scanner's indentation is the node's at a park that owes a node, where no level is cut. -/
def IndentBar (d : Bool) : Prop := ∀ i s p c, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = d →
  scanNextToken_preprocess s = .ok (some (p, c)) → parkOf s ≠ .finished → parkOf s ≠ .other →
  cutLevels p.col (levelsOf s) = levelsOf s → minContentIndentOf p = nodeN s

/-! ## The assembly -/

/-- Item 1005's candidate, verbatim. -/
def BarRead : Prop := ∀ i s b m fin e e₂ e₃, ScanPrefix i s → s.flowLevel = 0 → Hd BarP (skipSep (surf i s)) →
  BlockHead i s (surf i s) b e → Tails i s (levelsOf s) b m e₂ → Rest m fin e₃ → fin.chars = [] →
  BarAt (nodeN s) (skipSep (surf i s)) b ∧ cutLevels (skipSep (surf i s)).col (levelsOf s) = levelsOf s

/-- `BarRead` on one side, with the park: `IndentBar` is false at a finished node's. -/
def BarReadOn (d : Bool) : Prop := ∀ i s b m fin e e₂ e₃, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = d →
  Hd BarP (skipSep (surf i s)) → BlockHead i s (surf i s) b e → Tails i s (levelsOf s) b m e₂ → Rest m fin e₃ →
  fin.chars = [] → BarAt (nodeN s) (skipSep (surf i s)) b ∧
    cutLevels (skipSep (surf i s)).col (levelsOf s) = levelsOf s ∧ parkOf s ≠ .finished ∧ parkOf s ≠ .other

/-- `ScalarRead` on one side. -/
def ScalarReadOn (d : Bool) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → s.flowLevel = 0 →
  (propsOf s).isEmpty = d → Cursor i s → scanNextToken s = .ok (some s') →
  scanNextToken_preprocess s = .ok (some (p, c)) → Arm.blockScalar.At p c s' →
  ∃ fin ev, TSeq (Done (blank i s')) (TSeq (Tails i s (cutLevels p.col (levelsOf s))) Rest) (surf i s') fin ev ∧
    fin.chars = []

lemma barRead_bare (A : SepsBar) (F : FinishedBar) (C : BareCut) : BarReadOn true := by
  intro i s b m fin e e₂ e₃ path hf hp hq hH hT hR hfin
  have no : skipSep b ≠ skipSep (surf i s) := fun h => A i s b m fin e₂ e₃ (h ▸ hq) hT hR hfin
  by_cases hk : parkOf s = .finished
  · exact (no (F i s b e hp hk hq hH)).elim
  · have hN : Node i s (surf i s) b e := by
      simp only [BlockHead, hp, hk, ↓reduceIte] at hH; exact hH
    have hB := (park_bar hp hN hq).resolve_left fun h => no h.1
    exact ⟨hB, C i s b e path hf hp hq hN hB, hk, fun ho => by simp [Node, ho, Nope] at hN⟩

lemma barRead_prop (A : SepsBar) (P : PropBar) (C : PropCut) : BarReadOn false := by
  intro i s b m fin e e₂ e₃ path hf hp hq hH hT hR hfin
  obtain ⟨hB, hk⟩ := (P i s b e hp hq hH).resolve_left fun h => A i s b m fin e₂ e₃ (h ▸ hq) hT hR hfin
  exact ⟨hB, C i s b e path hf hp hq hH hB, hk⟩

/-- The two sides give item 1005's candidate. -/
lemma barRead_of (h : ∀ d, BarReadOn d) : BarRead := fun i s b m fin e e₂ e₃ path hf hq hH hT hR hfin =>
  have := h _ i s b m fin e e₂ e₃ path hf rfl hq hH hT hR hfin
  ⟨this.1, this.2.1⟩

/-- One side of `ScalarRead` on the grammar's half and the scanner's. -/
lemma scalarRead_side {d : Bool} (B : BarReadOn d) (S : SurfBar) (T : StopBar) (I : IndentBar d) : ScalarReadOn d := by
  intro i s s' p c _ path hf hp hC h hpre ha
  have hsp := S i s p c path hpre ha.1
  have hpc : p.col = (skipSep (surf i s)).col := by rw [← hsp]; rfl
  have hq : Hd BarP (skipSep (surf i s)) := by
    obtain ⟨sp, hcorr⟩ := corr_of_prefix path
    obtain ⟨-, -, sp', -, -, -, hcp, -⟩ := L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
    obtain ⟨r, hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars p sp' _ hcp
      (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre)
    rw [← hsp, surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)) hcp]
    exact ⟨c, r, sp'.col, by rw [← hr], ha.1⟩
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i b e₁ e₂ hH hTR
  cases hTR; rename_i m e₃ e₄ hT hR
  have hH' : BlockHead i s (surf i s) b e₁ := by simpa [OwedStatement.Head, hf] using hH
  obtain ⟨⟨x, hx, hc⟩, hcut, hk⟩ := B i s b m fin e₁ e₃ e₄ path hf hp hq hH' hT hR hfin
  have hst := T i s s' p c path h hpre ha
  rw [I i s p c path hf hp hpre hk.1 hk.2 (hpc ▸ hcut), hsp, hx] at hst
  obtain rfl : x = surf i s' := Option.some.inj hst
  refine ⟨fin, [] ++ (e₃ ++ e₄), .mk _ _ _ _ _ ⟨rfl, .inr (.inl hc), ?_⟩ (.mk _ _ _ _ _ (by rw [hpc, hcut]; exact hT) hR), hfin⟩
  by_cases hb : b = surf i s'
  · rcases comments_stop hc with h | h | ⟨-, h⟩
    · exact .inr (.inr (hb ▸ h))
    · exact .inr (.inl (hb ▸ h))
    · exact .inr (.inr h)
  · exact .inl hb

/-- **The no-property half of `ScalarRead` on its six pieces.** -/
lemma scalarRead_bare (A : SepsBar) (F : FinishedBar) (C : BareCut) (S : SurfBar) (T : StopBar) (I : IndentBar true) :
    ScalarReadOn true := scalarRead_side (barRead_bare A F C) S T I

/-- **`ScalarRead` on its nine pieces**: the no-property half's six and three behind a property. -/
lemma scalarRead_of (A : SepsBar) (F : FinishedBar) (C : BareCut) (S : SurfBar) (T : StopBar) (I : IndentBar true)
    (P : PropBar) (C' : PropCut) (I' : IndentBar false) : ScalarRead := by
  intro i s s' p c m path hf
  cases hp : (propsOf s).isEmpty
  · exact scalarRead_side (barRead_prop A P C') S T I' i s s' p c m path hf hp
  · exact scalarRead_bare A F C S T I i s s' p c m path hf hp

/-- The leaf on the same pieces, by item 1001's reduction. -/
lemma leaf_of (A : SepsBar) (F : FinishedBar) (C : BareCut) (S : SurfBar) (T : StopBar) (I : IndentBar true)
    (P : PropBar) (C' : PropCut) (I' : IndentBar false) : Leaf .here .blockScalar :=
  leaf_blockScalar (scalarRead_of A F C S T I P C' I')

end L4YAML.Tests.Guards.ScalarReadSkeleton
