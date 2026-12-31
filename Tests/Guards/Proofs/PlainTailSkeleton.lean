import Tests.Guards.Proofs.NodeWalkPrice
/-! Item 972: `cursor_node_stop` with a tail-carrying stop, a skeleton whose missing pieces are hypotheses; superseded by
`PlainSidesSkeleton.lean`, which reads its floor `n₀`.  Two hypotheses read false on the rows of items 972 and 1009 as
stated here: `hBl` at `a #` (the scanner stops at the `#` behind a blank, where `SSLComments` does not start) and `hY`
at `a:{` (see `NodeWalkPrice.BareRead`).  `PlainSides.BlankDone` and `PlainSides.KeyStop` with `PlainSides.ValStart`
replace them.  Nothing is proved of `plain` here. -/
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasRest L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Tests.Guards.OwedLeafOrder (cursor_node)
open L4YAML.Tests.Guards.PerSitePrice (HereLeaf leaf_of_hereLeaf)
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
namespace L4YAML.Tests.Guards.PlainTail
open L4YAML.Tests.Guards.NodeWalkPrice

/-- item 970's floor -/
def n₀ (s : ScannerState) : Nat := if (levelsOf s).isEmpty then 0 else topWidth s + 1

lemma cursor_node_stop_tail {i : String} {s s' : ScannerState} (hf : s.flowLevel = 0) (hp : (propsOf s).isEmpty = true)
    (hC : Cursor i s) (hcp : Hd PlainP (skipSep (surf i s))) (hmk : ¬ SCForbidden (skipSep (surf i s)))
    (hv : parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ (surf i s).col)
    (hi : parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      (surf i s).col = topWidth s + 1)
    (hD : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive →
      levelsOf s = [])
    (hf' : s'.flowLevel = 0) (hp' : (propsOf s').isEmpty = true) (hpk' : parkOf s' = .finished)
    -- route A (item 970), as stated
    (hN : ∀ n m₀ m e, n₀ s ≤ n → TFlowNode n .flowOut (skipSep (surf i s)) m₀ e → SSLComments m₀ m →
      SForbiddenFree (skipSep (surf i s)) m₀ →
      (∃ fin ev, TSeq (Tails i s (levelsOf s)) Rest m fin ev ∧ fin.chars = []) → GOpt SSeparateInLine m₀ (surf i s'))
    -- HOLE 1: the indentation bound and the marker condition, at a reading the tail completes
    (hSide : ∀ n m₀ m e, TFlowNode n .flowOut (skipSep (surf i s)) m₀ e → SSLComments m₀ m →
      (∃ fin ev, TSeq (Tails i s (levelsOf s)) Rest m fin ev ∧ fin.chars = []) →
      n₀ s ≤ n ∧ SForbiddenFree (skipSep (surf i s)) m₀)
    -- HOLE 2: the comments behind the node, read from the scanner's stop
    (hBl : ∀ m₀ m, GOpt SSeparateInLine m₀ (surf i s') → SSLComments m₀ m → SSLComments (surf i s') m)
    (hY : ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ → GOpt SSeparateInLine (surf i s') u)
    (hE : ∀ l ∈ levelsOf s', explicitOpen i s' l.width = explicitOpen i s l.width)
    (hL : levelsOf s' = cutLevels (skipSep (surf i s)).col (levelsOf s))
    (hK : ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ →
      keyOk s' = true ∧ s'.simpleKey.pos.col = (skipSep (surf i s)).col) :
    Cursor i s' := by
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hTR
  cases hTR; rename_i b e₃ e₄ hTl hR
  -- behind the step: a finished node's head
  have head' : ∀ {x e}, (Done ((charBefore i s'.offset).any fun c => c == ' ' || c == '\t') (surf i s') x e ∨
      (keyOk s' = true ∧ ColonVal s'.simpleKey.pos.col (surf i s') x e)) → OwedStatement.Head i s' (surf i s') x e := by
    intro x e h
    simp only [OwedStatement.Head, hf', ↓reduceIte, BlockHead, hp', hpk']
    rcases h with h | h
    · exact .left _ _ _ h
    · exact .right _ _ _ h
  -- the alias as a node of the park's production, or as the first key of a mapping it opens
  have landed : ∀ {m e}, (∃ fin ev, TSeq (Tails i s (levelsOf s)) Rest m fin ev ∧ fin.chars = []) →
      Land (surf i s) m e → ∃ e', OwedStatement.Head i s' (surf i s') m e' := by
    rintro m e ht (⟨n, m₀, hn, hc⟩ | ⟨u, k₁, k₂, hk, -, hcv⟩)
    · obtain ⟨hn0, hfree⟩ := hSide _ _ _ _ hn hc ht
      have hc := hBl _ _ (hN _ _ _ _ hn0 hn hc hfree ht) hc
      refine ⟨[], head' (.inl ⟨rfl, .inr (.inl hc), ?_⟩)⟩
      rcases comments_stop hc with h | h | ⟨h, h'⟩
      · by_cases hm : m = surf i s'
        · exact .inr (.inr (hm ▸ h))
        · exact .inl hm
      · by_cases hm : m = surf i s'
        · exact .inr (.inl (hm ▸ h))
        · exact .inl hm
      · exact .inr (.inr h')
    · cases hcv; rename_i u₁ x₁ x₂ hl hrest
      obtain ⟨hl, rfl⟩ := hl
      cases hl; rename_i r col
      obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl
      have ho := hY _ _ r col hk rfl
      exact ⟨_, head' (.inr ⟨hok, by
        rw [hcol]
        exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ hrest⟩)⟩
  -- read by the park's production at the top level's column or right of it: the cut keeps every level
  have land : Land (surf i s) m e₁ → topWidth s ≤ (skipSep (surf i s)).col → Cursor i s' := fun hl hw => by
    -- the tail is the cursor's own: `hTl`, `hR`, `hfin`
    obtain ⟨e'', hh⟩ := landed ⟨fin, _, TSeq.mk _ _ _ _ _ hTl hR, hfin⟩ hl
    have hkeep : levelsOf s' = levelsOf s := hL.trans (cut_top _ hw)
    refine ⟨fin, _, TSeq.mk _ _ _ _ _ hh (TSeq.mk _ _ _ e₃ _ ?_ hR), hfin⟩
    rw [hkeep, tails_congr_on _ (hkeep ▸ hE)]; exact hTl
  -- the alias as the next key of an open mapping, where the park's production reads nothing and ends at a
  -- line start: the mapping's level stands at the alias's column, and the cut stops at it or above it
  have tail : skipSep m = skipSep (surf i s) → (m.col = 0 ∨ m.chars = [] ∨ levelsOf s = []) → Cursor i s' := by
    intro hsk hst
    have hcm : Hd PlainP (skipSep m) := hsk ▸ hcp
    rcases tails_key (levelsOf s) hTl hcm with ⟨rfl, -⟩ |
      ⟨pre, l, post, m₁, m₂, k₁, k₂, k₃, hls, hseq, hind, ⟨u, x₁, x₂, hk, -, hcv⟩, hmt, hpost⟩
    · have h1 := rest_land hR (hsk ▸ hmk)
      rw [skipSep_stop (s := fin) (by simp [SepStop, hfin])] at h1
      obtain ⟨_, _, _, h2, -⟩ := hcm
      rw [h1, h2] at hfin; cases hfin
    · rw [hsk] at hind hk
      have hw : l.width = (skipSep (surf i s)).col := by
        rcases hst with h | h | h
        · have := sindent_col hind; omega
        · have h0 := skipSep_stop (s := m) (by simp [SepStop, h])
          rw [hsk] at h0
          obtain ⟨_, _, _, h2, -⟩ := hcp
          rw [h0] at h2; rw [h2] at h; cases h
        · simp [h] at hls
      obtain ⟨pre', hcut⟩ := cut_keep (k := (skipSep (surf i s)).col) (l := l) (post := post) (by omega) pre
      have hls' : levelsOf s' = pre' ++ l :: post := by rw [hL, hls, hcut]
      cases hcv; rename_i u₁ y₁ y₂ hl hval
      obtain ⟨hl, rfl⟩ := hl
      cases hl; rename_i r col
      obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl
      have ho := hY _ _ r col hk rfl
      have hkv : ColonVal s'.simpleKey.pos.col (surf i s') m₂ ([] ++ (y₂ ++ k₂)) := by
        rw [hcol, ← hw]; exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ (.mk _ _ _ _ _ hval hmt)
      have hpost' : Tails i s' post m₂ b k₃ := by
        rw [tails_congr_on post fun x hx => hE x (by rw [hls']; simp [hx])]; exact hpost
      have htl : Tails i s' (levelsOf s') m₂ b k₃ := by
        rw [hls']; exact tails_skip pre' (.mk _ _ _ [] _ (levelTail_nil i s' l m₂) hpost')
      exact ⟨fin, _, TSeq.mk _ _ _ _ _ (head' (.inr ⟨hok, hkv⟩)) (TSeq.mk _ _ _ _ _ htl hR), hfin⟩
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp] at hH
  by_cases hfinp : parkOf s = .finished
  · simp only [hfinp, ↓reduceIte] at hH
    cases hH with
    | left _ _ _ h => exact tail (done_skip h).1 ((done_stop h).imp id .inl)
    | right _ _ _ h => exact (colonVal_clash h.2 hcp).elim
  · simp only [hfinp, ↓reduceIte] at hH
    by_cases hb : parkOf s = .value ∨ parkOf s = .blockEntry ∨ parkOf s = .key
    · rcases park_at hb hH hcp hv hi with ⟨hc, -⟩ | ⟨hl, hw⟩
      · refine tail (sslComments_skip hc).symm ?_
        rcases comments_stop hc with h | h | ⟨h, h'⟩
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inl (h ▸ h')
      · exact land hl hw
    · have hnil : levelsOf s = [] := by
        cases hpk : parkOf s <;> simp_all [Node]
        exact hH.elim
      rcases park_land hp hH hcp hmk hv hi with ⟨h1, -⟩ | hl
      · exact tail h1 (.inr (.inr hnil))
      · exact land hl (by simp [topWidth, hnil])

#print axioms cursor_node_stop_tail
end L4YAML.Tests.Guards.PlainTail
