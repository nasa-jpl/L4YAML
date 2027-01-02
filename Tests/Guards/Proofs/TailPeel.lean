import Tests.Guards.Proofs.HeadPeelBare
import L4YAML.Proofs.GrammarEquivalence.PositionalStepWalk
import L4YAML.Proofs.Serialization.TraceOf.ContentTransports

/-!
# `TailPeel`: an open mapping's next key read at a property (item 971)

Outside flow, where the head stops in front of the property, the tails read it as the next key of the mapping level at its
column, and the head behind the property reads the key's rest.  Capstone: 7.7 `parse_iff_grammar`, through
`HereLeaf .anchor` and `.tag` (`PropWalkPrice.hereLeaf_prop_of`), both open.

The scanner saves that key only where no property is in front on its line (`PropBehind.saved`).  One in front is on an
earlier line: behind a property the cursor is right of every level (`propPark_of_prefix`), and a separation that ends left
of where it starts crosses a line break (`line_of_col`).

Indices (Rule 8): `a`, `b`, `q`, `x`, `m`, `u`, `fin` surface positions, `i`, `s`, `s'` the input and two scanner states,
`ls` a list of levels (a projection, `levelsOf s`).  None ranges over the scan's history; no lemma has a `TraceOf` premise.
Rows: `Tests/AdversarialInstantiation/TailPeelRows.lean`.
-/

namespace L4YAML.Tests.Guards.TailPeel
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix corr_of_prefix levelsOf_width_le scanNextToken_input)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.DirectiveRuns (vals nonPh)
open L4YAML.Proofs.PropsAdjacent (lk kind lk_append)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.PropWalkPrice L4YAML.Tests.Guards.HeadPeelBare
open L4YAML.Tests.Guards.PositionalStepFacts (PT)

/-! ## The grammar at a property -/

/-- No other character's literal where the separations end at a property. -/
lemma lit_clash {a x y : SurfPos} {d : Char} (hq : Hd PropP (skipSep a)) (hs : skipSep a = skipSep x) (h : GLit d x y)
    (hd : d = '-' ∨ d = ':') : False := by
  cases h
  exact prop_clash (P := fun ch _ => ch = d) hq hs ⟨_, _, _, rfl, rfl⟩ fun _ _ p => by
    subst p; rcases hd with rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by rintro (h | h) <;> cases h⟩

/-- **The open levels' tails at a property**: they read nothing, or a mapping level's next key there (`tails_key`). -/
lemma tails_prop {i : String} {s : ScannerState} : ∀ (ls : List FrameLevel) {a b : SurfPos} {e : List Event},
    Tails i s ls a b e → Hd PropP (skipSep a) → b = a ∨ TailAt i s ls a b
  | [], _, _, _, h, _ => .inl h.1
  | l :: ls, a, b, e, h, hq => by
    cases h; rename_i a₁ e₁ e₂ hl ht
    have deep : a₁ = a → b = a ∨ TailAt i s (l :: ls) a b := by
      rintro rfl; exact (tails_prop ls ht hq).imp_right (·.cons l)
    have key : ∀ {e₁}, TCompactMapTail l.width a a₁ e₁ → l.isSeq = false → b = a ∨ TailAt i s (l :: ls) a b := by
      intro e₁ hm hseq
      cases hm with
      | nil => exact deep rfl
      | cons _ _ s₁ s₂ _ _ _ hi _ he hm =>
        obtain rfl : skipSep a = s₁ := by
          rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
        obtain ⟨u, k₁, k₂, hk, hv⟩ := entry_key' he hq
        exact .inr ⟨[], l, ls, s₂, a₁, _, _, _, rfl, hseq, hi, ⟨u, k₁, k₂, hk, rfl, hv⟩, hm, ht⟩
    unfold LevelTail at hl
    split at hl
    · cases hl with
      | nil => exact deep rfl
      | cons _ _ _ _ _ _ _ _ hi hd => exact (lit_clash hq (sindent_skip hi) hd (.inl rfl)).elim
    · rename_i hseq
      split at hl
      · cases hl; rename_i ho hm
        cases ho with
        | left _ _ _ hh => obtain ⟨rfl, -⟩ := hh; exact key hm (by simpa using hseq)
        | right _ _ _ hx =>
          obtain ⟨_, _, hi, hd, -⟩ := hx
          exact (lit_clash hq (sindent_skip hi) hd (.inr rfl)).elim
      · exact key hl (by simpa using hseq)

/-- The rest of the stream reads no property (`rest_land`). -/
lemma rest_prop {a b : SurfPos} {e : List Event} (h : Rest a b e) (hq : Hd PropP (skipSep a)) :
    skipSep b = skipSep a := by
  have no : ∀ {P : Char → List Char → Prop} {x y : SurfPos}, Hd PropP (skipSep x) → skipSep y = skipSep x → Hd P y →
      (∀ ch r, P ch r → ch = '.' ∨ ch = '%' ∨ ch = '-') → False := fun hx hs hd hP =>
    prop_clash hx hs.symm hd fun _ _ p => by
      rcases hP _ _ p with rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by rintro (h | h) <;> cases h⟩
  have suf : ∀ {x y e}, TStar TLDocumentSuffix x y e → Hd PropP (skipSep x) → y = x := by
    intro x y e h hx
    cases h with
    | nil => rfl
    | cons _ _ _ _ _ hs => exact (no hx rfl (suffix_hd hs).2 fun _ _ => .inl).elim
  cases h; rename_i hs ht
  obtain rfl := suf hs hq
  clear hs
  induction ht with
  | nil => rfl
  | cons s₁ s₂ s₃ _ _ hstep _ ih =>
    have h12 : skipSep s₂ = skipSep s₁ := by
      cases hstep with
      | left _ _ _ h =>
        cases h; rename_i hp _
        cases hp; rename_i hs _
        exact (no hq rfl (suffix_hd hs).2 fun _ _ => .inl).elim
      | right _ _ _ h =>
        cases h; rename_i x _ _ hc h
        cases h; rename_i y _ _ ho hs
        have hx : skipSep x = skipSep s₁ := (gstar_slComment_skip hc.1).symm
        cases ho with
        | none => rw [suf hs (hx ▸ hq), hx]
        | some _ _ _ he => exact (no hq hx (explicit_hd he).2 fun _ _ p => .inr (.inr p)).elim
    rw [ih (h12 ▸ hq), h12]

/-- An implicit key read at a property has the property's end inside it. -/
lemma key_behind {q u x : SurfPos} {e : List Event} {r : List Char} {col : Nat} (hE : EndsAt q x) (hq : Hd PropP q)
    (h : TImplicitKey q u e) (hu : u = ⟨':' :: r, col⟩) : HeadPeelBare.Behind q x := by
  cases h with
  | jsonKey _ s₁ _ _ hf ho =>
    refine (flow_peel hE hq hf fun _ => ?_).1
    cases ho with
    | none => rw [hu]; simp [TagStop]
    | some _ hs => cases hs with
      | whites _ _ hg => cases hg; rename_i hw _; exact sepHead_tagStop (sswhite_head hw)
      | startOfLine => rw [hu]; simp [TagStop]
  | yamlKey _ _ _ hp _ => exact (hq.clash (contentHead_flowHead (plain_contentHead hp)) fun _ _ p q => q.2 p).elim

/-! ## The line of the property -/

/-- A separation skipped ends right of where it starts, or crosses a line break. -/
lemma skip_col (cs : List Char) : ∀ (b : Bool) (col : Nat), ∃ mid, cs = mid ++ (skip b cs col).chars ∧
    (col ≤ (skip b cs col).col ∨ ∃ ch ∈ mid, isLineBreakProp ch) := by
  induction cs with
  | nil => intro b col; exact ⟨[], by cases b <;> simp [skip]⟩
  | cons c cs ih =>
    intro b col
    have go : ∀ b' col', col ≤ col' ∨ isLineBreakProp c → ∃ mid, c :: cs = mid ++ (skip b' cs col').chars ∧
        (col ≤ (skip b' cs col').col ∨ ∃ ch ∈ mid, isLineBreakProp ch) := by
      intro b' col' h
      obtain ⟨mid, h1, h2⟩ := ih b' col'
      refine ⟨c :: mid, by rw [List.cons_append, ← h1], ?_⟩
      rcases h with h | h
      · rcases h2 with h2 | ⟨ch, hm, hb⟩
        · exact .inl (by omega)
        · exact .inr ⟨ch, by simp [hm], hb⟩
      · exact .inr ⟨c, by simp, h⟩
    cases b <;> simp only [skip] <;> repeat' split
    all_goals first
      | exact go _ _ (.inl (by omega))
      | exact go _ _ (.inr (by rename_i h; simpa [isLineBreakProp, isLineFeedProp, isCarriageReturnProp] using h))
      | exact ⟨[], rfl, .inl (Nat.le_refl _)⟩

/-- A later cursor behind a separation that ends left of its start is on a later line. -/
lemma line_of_col {s s' : ScannerState} {a b : SurfPos} (h : ScannerSurfCorr s a) (h' : ScannerSurfCorr s' b)
    (hin : s'.input = s.input) (hb : b.chars <:+ (skipSep a).chars) (hc : (skipSep a).col < a.col) : s'.line ≠ s.line := by
  obtain ⟨mid, hm, hbr⟩ := skip_col a.chars false a.col
  have hbr := hbr.resolve_left (by unfold skipSep at hc; omega)
  obtain ⟨r, hr⟩ := hb
  obtain ⟨pre, hp, -⟩ := h.input_prefix
  have ha : a.chars = mid ++ (r ++ b.chars) := by rw [hr]; exact hm
  have h1 := (h.line_col pre hp).2.2.2
  have h2 := (h'.line_col (pre ++ mid ++ r) (by rw [hin, hp, ha]; simp)).2.2.2.1
  have h3 := lineBreaks_lt_of_break pre mid hbr fun ⟨h4, h5⟩ => h1.2.1 ⟨h4, by
    obtain ⟨_, hm', -⟩ := hbr; cases mid with
    | nil => cases hm'
    | cons => simpa [ha] using h5⟩
  have h4 := lineBreaks_le_append (pre ++ mid) r
  omega

/-- With a property in front, the last real token is one. -/
lemma lk_props (L : List PT) : ((L.reverse.takeWhile fun t => t.val.isNodeProperty || t.val == .placeholder).filter
    (·.val.isNodeProperty)) ≠ [] → lk 0 (L.map (·.val)) ≠ 0 := by
  rw [← List.reverse_reverse L]; generalize L.reverse = R
  rw [List.reverse_reverse]
  induction R with
  | nil => simp
  | cons t R ih =>
    intro h
    rw [List.reverse_cons, List.map_append, lk_append]
    by_cases hp : t.val = .placeholder
    · have h0 : YamlToken.placeholder.isNodeProperty = false := rfl
      simpa [lk, nonPh, hp] using ih (by simpa [hp, h0] using h)
    · cases hv : t.val <;> simp_all [lk, nonPh, kind, YamlToken.isNodeProperty]

/-- **Behind a property the cursor is right of every open level.** -/
lemma right_of_level {i : String} {s : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = false) {l : FrameLevel} (hl : l ∈ levelsOf s) : l.width < s.col := by
  have hne := lk_props s.tokens.toList (by simpa [propsOf] using hp)
  obtain ⟨-, -, t, hb, hk, -⟩ := L4YAML.Tests.Guards.PositionalStepProofs.lastProp_of_prefix path hne
  have ht : t.val.isNodeProperty = true := by
    have : kind t.val ≠ 0 := hk ▸ hne
    revert this; cases t.val <;> simp [kind, YamlToken.isNodeProperty]
  have h1 := (L4YAML.Proofs.Serialization.TraceOf.ContentTransports.propPark_of_prefix path hf hb ht).2
  have hB := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have h2 := levelsOf_width_le hB.base hB.mono hl
  omega

/-! ## The statement -/

/-- **`TailPeel`.** -/
lemma tailPeel : TailPeel := by
  intro i s s' m b fin e₁ e₂ e₃ hf st hx _ hsk hst hTl hR hfin
  have hq : Hd PropP (at_ i s) := by
    have h := st.head
    revert h; rcases at_ i s with ⟨_ | ⟨ch, r⟩, col⟩
    · simp
    · intro h; exact ⟨ch, r, col, rfl, by simpa [PropP] using h⟩
  have hE : EndsAt (at_ i s) (surf i s') := fun y h t => st.extent y h.symm t
  rcases tails_prop _ hTl (hsk ▸ hq) with rfl |
    ⟨pre, l, post, m₁, m₂, _, k₂, k₃, hls, hseq, hind, ⟨u, x₁, x₂, hk, -, hcv⟩, hmt, hpost⟩
  · have h1 := rest_prop hR (hsk ▸ hq)
    rw [skipSep_stop (s := fin) (by simp [SepStop, hfin]), hsk] at h1
    obtain ⟨_, _, _, h2, -⟩ := hq
    rw [h1, h2] at hfin; cases hfin
  rw [hsk] at hind hk
  have hw : l.width = (at_ i s).col := by
    rcases hst with h | h | h
    · have := sindent_col hind; omega
    · have h0 := skipSep_stop (s := m) (by simp [SepStop, h])
      obtain ⟨_, _, _, h2, -⟩ := hq
      rw [← hsk, h0] at h2; rw [h2] at h; cases h
    · simp [h] at hls
  -- the key behind the property
  have hat : ∃ e, KeyAt (at_ i s) m₂ e := by
    cases hcv; rename_i hl hval
    exact ⟨_, u, x₁, _, hk, rfl, .mk _ _ _ _ _ hl (by rw [← hw]; exact .mk _ _ _ _ _ hval hmt)⟩
  obtain ⟨_, hat⟩ := hat
  obtain ⟨⟨u', _, r, col, hku, hu⟩, e, h⟩ := key_peel hE hq hat
  -- it is saved: a property in front is on an earlier line
  obtain ⟨ho, hc⟩ := st.behind.saved hf (by
    cases hp : (propsOf s).isEmpty with
    | true => exact .inl rfl
    | false =>
      obtain ⟨sp, hs⟩ := corr_of_prefix st.path
      obtain ⟨sp', hs'⟩ := corr_of_prefix (st.path.step st.step)
      have hi := input_of_prefix st.path
      have hi' := input_of_prefix (st.path.step st.step)
      have h1 := right_of_level st.path hf hp (l := l) (by simp [hls])
      have hb := (key_behind hE hq hku hu).2
      rw [surf_of_corr hi' hs'] at hb
      unfold at_ at hb hw
      rw [surf_of_corr hi hs] at hb hw
      exact .inr (line_of_col hs hs' (hi'.trans hi.symm) hb (by rw [hs.col_eq]; omega))) u' _ r col hku hu
  -- the level stays, and the levels the cut keeps on top of it read nothing
  obtain ⟨pre', hcut⟩ := cut_keep (k := (at_ i s).col) (l := l) (post := post) (by omega) pre
  have hls' : levelsOf s' = pre' ++ l :: post := by rw [st.behind.cut hf, hls, hcut]
  have htl : Tails i s' (levelsOf s') m₂ b k₃ := by
    rw [hls']
    refine tails_skip pre' (.mk _ _ _ [] _ (levelTail_nil i s' l m₂) ?_)
    rw [tails_congr_on post fun x _ => st.behind.explicit x.width]; exact hpost
  refine ⟨fin, _, .mk _ _ _ e _ ?_ (.mk _ _ _ _ _ htl hR), hfin⟩
  simp only [OwedStatement.Head, st.behind.flow, hf, ↓reduceIte, BlockHead, st.behind.props, Bool.false_eq_true]
  refine ⟨hx, .right _ _ _ (.right _ _ _ (.right _ _ _ (.right _ _ _ ?_)))⟩
  rcases h with h | h
  · exact .left _ _ _ ⟨ho, hc ▸ h⟩
  · exact .right _ _ _ ⟨ho, hc ▸ h⟩

#print axioms tailPeel

end L4YAML.Tests.Guards.TailPeel
