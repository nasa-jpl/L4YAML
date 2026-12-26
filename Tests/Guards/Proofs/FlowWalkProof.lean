import Tests.Guards.Proofs.FlowWalkPrice
import Tests.Guards.Proofs.BlockPropWalk

/-!
# `FlowWalk`: the cursor's walk inside flow (item 936)

`flowWalk` proves the last of the three goals `QuoteReadingAt` is derived from, so `quoteReadingAt` holds with no premise.
No leaf is paid and no reading site is connected here.

Inside flow the innermost open collection's entry stands at the cursor.  Behind an opener or a `,` it is a whole entry, and
at a quote it starts with a flow node (`wholeOpens`).  Behind any other token it is empty, a node behind a separation, or a
`:`; the collection's rest starts at a bracket or a `,` and a `:` is no quote, so the node is read (`partOpens`).  A
collection closed with no entry stands at its bracket (`closeClash`).  The node is read at the head's own indentation,
which is `floor s`, so no lemma here has a scanner premise.

The indices (Rule 8): `a`, `b`, `m`, `x`, `y` are surface positions; `e`, `e'` the reading's events and `n`, `c` the
production's own indentation and context (obligations); `i`, `s` the input and the scanner state; `top` the innermost
collection's kind and `atOpen s` a projection of the state; `ch` a character of the grammar; `P` the relation behind a `:`.
None ranges over the scan's history; no lemma has a `TraceOf` premise.
-/

namespace L4YAML.Tests.Guards.QuoteReadingAt
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.DoubleQuotedWalk (QuoteReadingAt)

/-- No quote where a character that is not one is read. -/
lemma lit_clash {ch : Char} {x y : SurfPos} (h : GLit ch x y) (h1 : ch ≠ '"') (h2 : ch ≠ '\'') : ¬ Hd Q x := by
  rintro ⟨c, r, col, rfl, hc⟩
  cases h
  rcases hc with rfl | rfl <;> contradiction

/-- A JSON-like node at a quote is a flow node there. -/
lemma jsonNode_opens {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (h : TCFlowJsonNode n c a b e)
    (hq : Hd Q a) : Opens n a := by
  cases h with
  | content _ _ _ _ _ h =>
    refine ⟨n, c, b, e, .content _ _ _ _ _ ?_, .inl (Nat.le_refl _)⟩
    cases h with
    | flowSeq _ _ _ _ _ h => exact .flowSeq _ _ _ _ _ h
    | flowMap _ _ _ _ _ h => exact .flowMap _ _ _ _ _ h
    | singleQ _ _ _ _ h => exact .singleQ _ _ _ _ h
    | doubleQ _ _ _ _ h => exact .doubleQ _ _ _ _ h
  | propsContent _ _ _ _ _ _ _ _ hp =>
    exact (hq.clash (props_hd hp) fun _ _ q p => by rcases q with rfl | rfl <;> simp [PropP] at p).elim

/-- A flow node behind an optional separation opens where the separations end. -/
lemma sepNode_opens {n : Nat} {c : YamlContext} {a x y : SurfPos} {e : List Event} (hs : GOpt (SSeparate n c) a x)
    (h : TFlowNode n c x y e) : Opens n (skipSep a) := by
  rw [← gopt_sep_det hs (node_sepStop h)]
  exact ⟨n, c, y, e, h, .inl (Nat.le_refl _)⟩

/-- The rest of a collection starts at its bracket or at a `,`: not at a quote. -/
lemma tail_clash {n : Nat} {c : YamlContext} {top : Bool} {m b : SurfPos} {e : List Event} (h : FlowTail n c top m b e) :
    ¬ Hd Q (skipSep m) := by
  intro hq
  cases h; rename_i x _ _ hs h
  have hx : EStop x := by
    cases h with
    | left _ _ _ h => exact (close_start h).1
    | right _ _ _ h => cases h; rename_i h _; exact litStop_of_lit h.1 (.inl rfl)
  rw [← gopt_sep_det hs.1 (estop_sepStop hx)] at hq
  obtain ⟨ch, r, col, rfl, hc⟩ := hq
  rcases hc with rfl | rfl <;> simp [EStop] at hx

/-- A `:` behind an optional separation is no quote. -/
lemma sepColon_clash {n : Nat} {c : YamlContext} {P : TRel} {a b : SurfPos} {e : List Event}
    (h : TSeq (OSep n c) (TSeq (Lift (GLit ':')) P) a b e) : ¬ Hd Q (skipSep a) := by
  intro hq
  cases h; rename_i hs h
  cases h; rename_i h _
  rw [← gopt_sep_det hs.1 (colon_sepStop h.1)] at hq
  exact lit_clash h.1 (by decide) (by decide) hq

/-- A `:` behind blanks of its line is no quote. -/
lemma inlineColon_clash {P : TRel} {a b : SurfPos} {e : List Event}
    (h : TSeq (Lift (RSeq (GOpt SSeparateInLine) (GLit ':'))) P a b e) : ¬ Hd Q (skipSep a) := by
  intro hq
  cases h; rename_i h _
  obtain ⟨⟨m, h1, h2⟩, -⟩ := h
  have hm : skipSep a = m := by
    rw [← skipSep_stop (colon_sepStop h2)]
    cases h1 with
    | none => rfl
    | some _ h => exact sepInLine_skip h
  exact lit_clash h2 (by decide) (by decide) (hm ▸ hq)

/-- **`CloseClash`**: a collection closed with no entry stands at its bracket, not at a quote. -/
lemma closeClash : CloseClash := by
  intro n c i s top a b e h hq
  cases flowEntry_close h with
  | mk _ _ _ _ _ hs hc =>
    rw [← gopt_sep_det hs.1 (estop_sepStop (close_start hc).1)] at hq
    cases top <;> exact lit_clash hc.1 (by decide) (by decide) hq

/-- **`WholeOpens`**: a whole entry at a quote starts with a flow node. -/
lemma wholeOpens : WholeOpens := by
  intro n c top a m e h hq
  cases h; rename_i x _ e₂ hs h
  have hsh : EShape n c x m e₂ := by
    cases top
    · exact mapEntry_shape h
    · exact seqEntry_shape h
  rw [← gopt_sep_det hs.1 (eshape_sepStop hsh)] at hq ⊢
  cases hsh with
  | k hk => cases hk with
    | node hn => exact ⟨n, c, _, _, hn, .inl (Nat.le_refl _)⟩
    | key hn _ _ _ => exact ⟨n, c, _, _, hn, .inl (Nat.le_refl _)⟩
    | jkey hj _ _ _ _ => exact jsonNode_opens hj hq
  | quest hl _ _ => exact (lit_clash hl (by decide) (by decide) hq).elim
  | colon hl _ => exact (lit_clash hl (by decide) (by decide) hq).elim

/-- **`PartOpens`**: behind a token that is no opener and no `,`, the entry at a quote is a node behind a separation. -/
lemma partOpens : PartOpens := by
  intro n c i s top a m b e e' ho h ht hq
  have hHere : ∀ {e}, Here a m e → Opens n (skipSep a) := fun h => (tail_clash (h.1 ▸ ht) hq).elim
  have hOpen : ∀ {e}, TAlt Here (TAlt (TSeq (OSep n c) (TSeq (TFlowNode n c) (OptT (FlowColonVal n c))))
      (FlowColonVal n c)) a m e → Opens n (skipSep a) := by
    intro e h
    cases h with
    | left _ _ _ h => exact hHere h
    | right _ _ _ h => cases h with
      | left _ _ _ h => cases h; rename_i hs h; cases h; rename_i h _; exact sepNode_opens hs.1 h
      | right _ _ _ h => exact (sepColon_clash h hq).elim
  unfold FlowEntry at h
  simp only at h
  split at h
  iterate 3
    · rename_i heq
      rcases hr : (realToks s).head? with _ | t <;> simp [atOpen, hr] at ho heq
      simp [heq] at ho
  · cases h with
    | left _ _ _ h => exact hHere h
    | right _ _ _ h => cases h; rename_i hs h; exact sepNode_opens hs.1 h
  · split at h
    · cases h; rename_i x _ _ hl h
      have hx : skipSep x = skipSep a := by
        split at hl
        · cases hl with
          | left _ _ _ hl => rw [hl.1]
          | right _ _ _ hl =>
            obtain ⟨⟨y, hy, z, hz, hw⟩, -⟩ := hl
            rw [optText_comment_skip (.some _ _ hy) hz, gstar_slComment_skip hw]
        · rw [hl.1]
      rw [← hx] at hq
      cases h with
      | left _ _ _ h => exact (tail_clash (h.1 ▸ ht) hq).elim
      | right _ _ _ h =>
        split at h
        · exact (inlineColon_clash h.2 hq).elim
        · exact (sepColon_clash h hq).elim
    · exact hOpen h
  · exact hOpen h

/-- **`FlowWalk`**: inside flow, where the cursor's separations end at a quote the grammar reads that quoted scalar, a
double-quoted one at the open levels' indentation. -/
lemma flowWalk : FlowWalk := flowWalk_of wholeOpens partOpens closeClash

/-- **`QuoteReadingAt`**, with no premise. -/
lemma quoteReadingAt : QuoteReadingAt := quoteReadingAt_of_walks blockBare blockProp flowWalk

/-! ### The six proved sites, with no reading premise (item 939)

Constructors 2, 3, 4, 5, 6 and 23 are not raised at a `"` of a member's scan, behind `Owed i s` (still a HYPOTHESIS).
No leaf: nothing says that a refused scan stopped there (`QuoteSiteOf`, OPEN), and no scan has `Owed`. -/
open L4YAML.Tests.Guards.DoubleQuotedWalk (SiteUnraised site_2 site_3 site_5 site_6 site_23)
open L4YAML.Tests.Guards.QuotedSites (site_4)

lemma unraised_2 : SiteUnraised 2 := site_2 quoteReadingAt.reading
lemma unraised_3 : SiteUnraised 3 := site_3 quoteReadingAt.reading
lemma unraised_4 : SiteUnraised 4 := site_4 quoteReadingAt.reading
lemma unraised_5 : SiteUnraised 5 := site_5 quoteReadingAt.reading
lemma unraised_6 : SiteUnraised 6 := site_6 quoteReadingAt.reading
lemma unraised_23 : SiteUnraised 23 := site_23 quoteReadingAt.reading

end L4YAML.Tests.Guards.QuoteReadingAt
