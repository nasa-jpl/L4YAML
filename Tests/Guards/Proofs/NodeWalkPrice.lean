/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.OwedLeafOrder
import Tests.Guards.Proofs.PerSitePrice

/-!
# The four node walks and the `here` leaves of `alias`, `doubleQuoted`, `singleQuoted`, `plain`, PRICED (item 953)

Statements and glue only; no open statement is proved here.  Capstone: 7.7 `parse_iff_grammar`, through `scans`,
`OwedStepFree` and its `Leaf .here a` (`leaf_of_hereLeaf`).

A step of a node arm is read by the class of the state in front (`Front`): outside flow with no property, outside
flow behind a property, inside flow not behind a `?`, inside flow behind a `?`.  `Walk k a` is the cursor across the
arm's step in class `k`, on `Cursor i s` alone; `WalkM k a` is the same at a member, the membership a hypothesis.
`HereLeaf a` is the four `WalkM k a` (`hereLeaf_of_walks`).

The bare walk is `cursor_node_stop` (`cursor_node` on the readings its proof spends) from three inputs: the front's columns (`bareFront`, proved here off
`park_cols` and `doc_levels`), the scanner's facts of the step (`BareFacts a`, OPEN but for the alias) and the
grammar's readings where the separations end (`BareRead a`; read at each arm below its definition).  Rows:
`Tests/AdversarialInstantiation/NodeWalkRows.lean`.
-/

namespace L4YAML.Tests.Guards.NodeWalkPrice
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

/-! ## The classes of the state in front -/

/-- The state in front of a node's step. -/
inductive Front where
  | bare | prop | flow | flowKey
  deriving DecidableEq, Repr

/-- `bare`: outside flow, no property in front.  `prop`: outside flow behind a property.  `flow`: inside flow, the
last real token not a `?`.  `flowKey`: inside flow behind a `?`. -/
def Front.At : Front → ScannerState → Prop
  | .bare, s => s.flowLevel = 0 ∧ (propsOf s).isEmpty = true
  | .prop, s => s.flowLevel = 0 ∧ (propsOf s).isEmpty = false
  | .flow, s => s.flowLevel ≠ 0 ∧ lastIs s (· == .key) = false
  | .flowKey, s => s.flowLevel ≠ 0 ∧ lastIs s (· == .key) = true

lemma front_cases (s : ScannerState) : ∃ k : Front, k.At s := by
  by_cases hf : s.flowLevel = 0
  · cases hp : (propsOf s).isEmpty
    · exact ⟨.prop, hf, hp⟩
    · exact ⟨.bare, hf, hp⟩
  · cases hk : lastIs s (· == .key)
    · exact ⟨.flow, hf, hk⟩
    · exact ⟨.flowKey, hf, hk⟩

/-! ## The walks -/

/-- The cursor across a step of arm `a` from a state of class `k`, on `Cursor i s` alone. -/
def Walk (k : Front) (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → k.At s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' → Cursor i s'

/-- The same at a member: the membership is spent. -/
def WalkM (k : Front) (a : Arm) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → k.At s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' → Cursor i s'

lemma Walk.toM {k : Front} {a : Arm} (h : Walk k a) : WalkM k a :=
  fun i s s' p c _ path hk hC hs hpre ha => h i s s' p c path hk hC hs hpre ha

/-- **`HereLeaf a` is its four walks.** -/
lemma hereLeaf_of_walks {a : Arm} (hB : WalkM .bare a) (hP : WalkM .prop a) (hF : WalkM .flow a)
    (hX : WalkM .flowKey a) : HereLeaf a := by
  intro i s s' p c m path hC hs hpre ha
  obtain ⟨k, hk⟩ := front_cases s
  cases k
  · exact hB i s s' p c m path hk hC hs hpre ha
  · exact hP i s s' p c m path hk hC hs hpre ha
  · exact hF i s s' p c m path hk hC hs hpre ha
  · exact hX i s s' p c m path hk hC hs hpre ha

/-! ## The bare walk: `cursor_node`, its inputs named -/

/-- `cursor_node`'s `hv`, `hi`, `hD`. -/
def BareFront (i : String) (s : ScannerState) : Prop :=
  (parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ (surf i s).col) ∧
  (parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
    (surf i s).col = topWidth s + 1) ∧
  (parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive →
    levelsOf s = [])

/-- Proved: the front's columns, off `park_cols` and `doc_levels`. -/
lemma bareFront {i : String} {s : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) : BareFront i s :=
  have h := L4YAML.Tests.Guards.QuoteReadingAt.park_cols path hf (List.isEmpty_iff.mp hp)
  ⟨h.1, h.2, doc_levels path hp⟩

/-- The scanner's facts of a node's step outside flow with no property in front: the content character opens a
node (`CP`); behind, outside flow, no property, a finished node; the `?` states kept; the levels cut at the node's
column; a key saved at the node's column where a `:` can follow it.  Not to be proved at `.plain`: the last conjunct
reads false there on the Bool twin, at `a:b⏎c` (item 1015; `#guard` in `PlainKeySharedCollect.lean`): the key `a` is read in
front of the `:`, the scalar crosses the break, and no key is saved on the scanner's line.  No declaration
instantiates `BareFacts` at `.plain` (`BareFactsInstances.lean`). -/
def BareFacts (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = true →
  Cursor i s → scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  Hd CP (skipSep (surf i s)) ∧ s'.flowLevel = 0 ∧ (propsOf s').isEmpty = true ∧ parkOf s' = .finished ∧
    (∀ w, explicitOpen i s' w = explicitOpen i s w) ∧
    levelsOf s' = cutLevels (skipSep (surf i s)).col (levelsOf s) ∧
    ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ →
      keyOk s' = true ∧ s'.simpleKey.pos.col = (skipSep (surf i s)).col


/-- The grammar's readings at one step, as `cursor_node_stop` spends them: a flow node the grammar reads where the
separations end, with comments behind it, stops where the scanner does; an implicit key there that a `:` follows is
the scanner's span and blanks. -/
def ReadStop (i : String) (s s' : ScannerState) : Prop :=
  (∀ n m₀ m e, TFlowNode n .flowOut (skipSep (surf i s)) m₀ e → SSLComments m₀ m → m₀ = surf i s') ∧
  ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ → GOpt SSeparateInLine (surf i s') u

/-- The grammar's readings at a node's step outside flow with no property in front, no membership.  Proved at the two
quoted arms (`DoubleQuotedBare.bareRead_doubleQuoted`, `SingleQuotedBare.bareRead_singleQuoted`).  Not to be proved at
`.plain`: both halves of `ReadStop` read false there on the Bool twins.  The node half fails at `a ` and at `a⏎a`
(item 970).  The key half fails at `a:{`: the grammar reads the implicit key `a` in front of the `:`, the scanner's
scalar is `a:{`, and no run of blanks leads from its stop back to that `:`; the `#guard`s of `PlainSidesCollect.lean`
hold the witness.  `PlainSides.KeyStop` asks the key half only when a blank, a break or the end is behind the `:`,
and `PlainSides.ValStart` is what then supplies that condition.  No declaration instantiates `BareRead` at `.plain`
(`BareReadInstances.lean`). -/
def BareRead (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → s.flowLevel = 0 → (propsOf s).isEmpty = true →
  Cursor i s → scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  ReadStop i s s'

/-- **`cursor_node` on the readings it spends.**  `cursor_node`'s proof with `hN` asked only of a node with comments
behind it and `hY` only of a key a `:` follows: `cursor_node`'s own `hN` and `hY` fail at a single-quoted scalar
with a `''` (the shorter reading stops at the first of the pair) and at a plain scalar with a blank. -/
lemma cursor_node_stop {i : String} {s s' : ScannerState} (hf : s.flowLevel = 0) (hp : (propsOf s).isEmpty = true)
    (hC : Cursor i s) (hcp : Hd PlainP (skipSep (surf i s))) (hmk : ¬ SCForbidden (skipSep (surf i s)))
    (hv : parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ (surf i s).col)
    (hi : parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
      (surf i s).col = topWidth s + 1)
    (hD : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive →
      levelsOf s = [])
    (hf' : s'.flowLevel = 0) (hp' : (propsOf s').isEmpty = true) (hpk' : parkOf s' = .finished)
    (hN : ∀ n m₀ m e, TFlowNode n .flowOut (skipSep (surf i s)) m₀ e → SSLComments m₀ m → m₀ = surf i s')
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
  have landed : ∀ {m e}, Land (surf i s) m e → ∃ e', OwedStatement.Head i s' (surf i s') m e' := by
    rintro m e (⟨n, m₀, hn, hc⟩ | ⟨u, k₁, k₂, hk, -, hcv⟩)
    · obtain rfl := hN _ _ _ _ hn hc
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
    obtain ⟨e'', hh⟩ := landed hl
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


/-- **The bare walk from the scanner's facts and the grammar's readings**, through `cursor_node_stop`. -/
lemma walk_bare_of {a : Arm} (hF : BareFacts a) (hR : BareRead a) : Walk .bare a := by
  intro i s s' p c path ⟨hf, hp⟩ hC hs hpre ha
  obtain ⟨hv, hi, hD⟩ := bareFront path hf hp
  obtain ⟨hcp, hf', hp', hpk', hE, hL, hK⟩ := hF i s s' p c path hf hp hC hs hpre ha
  obtain ⟨hN, hY⟩ := hR i s s' p c path hf hp hC hs hpre ha
  exact cursor_node_stop hf hp hC (hd_plain hcp) (cp_markerFree hcp) hv hi hD hf' hp' hpk' hN hY (fun l _ => hE l.width) hL hK

/-! ## The alias: what is proved, and item 930's statements -/

/-- Proved (items 909, 910): the alias's bare walk. -/
lemma walk_bare_alias : Walk .bare .alias := by
  rintro i s s' p c path ⟨hf, hp⟩ hC hs hpre ⟨rfl, hc⟩
  exact cursor_alias_block_of_prefix path hf hp hC hs hpre hc

/-- The alias behind a property, from item 930's three statements. -/
lemma walk_prop_alias_of (hPA : AliasPropAllowed) (hPF : AliasPropFront) (hPR : AliasPropRead) : Walk .prop .alias := by
  rintro i s s' p c path ⟨hf, hp⟩ hC hs hpre ⟨rfl, hc⟩
  exact hPR i s s' path hs hf hp hC (star_at path hpre) (hPF i s path hf hp)
    (prop_facts path hf hs hpre hc (hPA i s p s' ⟨path, hs, hpre, hc⟩ hf hp))

/-- The alias inside flow not behind a `?`, from item 930's two statements. -/
lemma walk_flow_alias_of (hFS : AliasFlowStep) (hFR : AliasFlowRead) : Walk .flow .alias := by
  rintro i s s' p c path ⟨hf, hk⟩ hC hs hpre ⟨rfl, hc⟩
  exact hFR i s s' path hs hf hC (star_at path hpre) (hFS i s p s' ⟨path, hs, hpre, hc⟩ hf) hk

/-! ## The four `here` leaves, each from its walks -/

/-- `doubleQuoted`: the bare walk through `cursor_node_stop`, the walk behind a property on the cursor alone; inside
flow the walks are at a member (the cursor twin is lost at non-members there). -/
lemma hereLeaf_doubleQuoted_of (hF : BareFacts .doubleQuoted) (hR : BareRead .doubleQuoted)
    (hP : Walk .prop .doubleQuoted) (hFl : WalkM .flow .doubleQuoted) (hX : WalkM .flowKey .doubleQuoted) :
    HereLeaf .doubleQuoted :=
  hereLeaf_of_walks (walk_bare_of hF hR).toM hP.toM hFl hX

/-- `singleQuoted`: the same. -/
lemma hereLeaf_singleQuoted_of (hF : BareFacts .singleQuoted) (hR : BareRead .singleQuoted)
    (hP : Walk .prop .singleQuoted) (hFl : WalkM .flow .singleQuoted) (hX : WalkM .flowKey .singleQuoted) :
    HereLeaf .singleQuoted :=
  hereLeaf_of_walks (walk_bare_of hF hR).toM hP.toM hFl hX

/-- `alias`: the bare walk is proved; behind a flow `?` the walk is at a member. -/
lemma hereLeaf_alias_of (hPA : AliasPropAllowed) (hPF : AliasPropFront) (hPR : AliasPropRead)
    (hFS : AliasFlowStep) (hFR : AliasFlowRead) (hX : WalkM .flowKey .alias) : HereLeaf .alias :=
  hereLeaf_of_walks walk_bare_alias.toM (walk_prop_alias_of hPA hPF hPR).toM (walk_flow_alias_of hFS hFR).toM hX

/-- `plain`: every walk at a member. -/
lemma hereLeaf_plain_of (hB : WalkM .bare .plain) (hP : WalkM .prop .plain) (hFl : WalkM .flow .plain)
    (hX : WalkM .flowKey .plain) : HereLeaf .plain :=
  hereLeaf_of_walks hB hP hFl hX

/-- The four leaves of `OwedStepSplit`, from the four `HereLeaf`. -/
lemma leaves_of (h1 : HereLeaf .doubleQuoted) (h2 : HereLeaf .singleQuoted) (h3 : HereLeaf .alias)
    (h4 : HereLeaf .plain) : Leaf .here .doubleQuoted ∧ Leaf .here .singleQuoted ∧ Leaf .here .alias ∧ Leaf .here .plain :=
  ⟨leaf_of_hereLeaf h1, leaf_of_hereLeaf h2, leaf_of_hereLeaf h3, leaf_of_hereLeaf h4⟩

/-- info: 'L4YAML.Tests.Guards.NodeWalkPrice.hereLeaf_of_walks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hereLeaf_of_walks
#print axioms bareFront
#print axioms cursor_node_stop
#print axioms walk_bare_of
#print axioms walk_bare_alias
#print axioms hereLeaf_doubleQuoted_of
#print axioms hereLeaf_singleQuoted_of
#print axioms hereLeaf_alias_of
#print axioms hereLeaf_plain_of
#print axioms leaves_of

end L4YAML.Tests.Guards.NodeWalkPrice
