import Tests.Guards.Proofs.PlainSidesSkeleton
/-! Item 1019: the two key-side hypotheses of `PlainSidesSkeleton.lean` that are false as stated, refuted on the
stated constants; the two corrected; the skeleton reassembled from the corrected ones.  The corrected statements
are not proved, nothing is paid. -/
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (scanSeed levelsOf ScanPrefix adOf)
open L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedAliasRest L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Tests.Guards.OwedStatement
namespace L4YAML.Tests.Guards.PlainSidesCorrected
open L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.NodeWalkPrice L4YAML.Tests.Guards.PlainTail

/-- **`ValStart` is false at `b`**, column 0: the start of a line is a separation, so the comments alternative of
`Val` reads nothing there, and `b` is none of a blank, a break or the end. -/
lemma not_valStart : ¬ ValStart := fun h => by
  have := h 0 ['b'] 0 ⟨['b'], 0⟩ [] (.right _ _ _ ⟨.startOfLine _ _ (.nil _), rfl⟩)
  simp [colonEnd] at this

/-- The key `a` of `a:b⏎c`, read by the grammar in front of the first `:`. -/
lemma key_a : TImplicitKey ⟨"a:b\nc".toList, 0⟩ ⟨':' :: "b\nc".toList, 1⟩ [] :=
  .yamlKey _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'a' _ 0
    (by simp [isNsPlainSafe, isNsChar, isLineBreakProp, isWhiteSpaceProp, isPrintableProp, isLineFeedProp,
      isCarriageReturnProp, isSpaceProp, isTabProp]) (by simp [isIndicatorProp])) (.nil _)) (.none _)

/-- **`KeySaved` is false at `a:b⏎c`**, at the scanner's first step: the grammar reads the key `a`, the scanner's
scalar runs to the second line, and the key saved is on the first. -/
lemma not_keySaved : ∃ s', scanNextToken (scanSeed "a:b\nc") = .ok (some s') ∧
    ¬ KeySaved "a:b\nc" (scanSeed "a:b\nc") s' := by
  have h : ((scanNextToken (scanSeed "a:b\nc")).toOption.join.map keyOk) = some false := by decide +kernel
  have hq : skipSep (surf "a:b\nc" (scanSeed "a:b\nc")) = ⟨"a:b\nc".toList, 0⟩ := rfl
  match hs : scanNextToken (scanSeed "a:b\nc") with
  | .ok (some s') =>
    refine ⟨s', rfl, fun hK => ?_⟩
    have := (hK _ _ _ _ (hq ▸ key_a) rfl).1
    simp [hs, Except.toOption, this] at h
  | .ok none => simp [hs, Except.toOption] at h
  | .error _ => simp [hs, Except.toOption] at h

/-! ## The two statements corrected, and the skeleton reassembled from them

Neither is proved.  `ValStartR` asks `ValStart` right of column 0, where the value behind a `:` stands;
`KeySavedE` asks `KeySaved` under `KeyStop`'s condition. -/

/-- KEY SIDES: `ValStart` right of column 0. -/
def ValStartR : Prop := ∀ k r col y e, Val k ⟨r, col + 1⟩ y e → colonEnd r = true

/-- KEY SIDES: `KeySaved` when a blank, a break or the end is behind the `:`. -/
def KeySavedE (i : String) (s s' : ScannerState) : Prop :=
  ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ → colonEnd r = true →
    keyOk s' = true ∧ s'.simpleKey.pos.col = (skipSep (surf i s)).col

/-- The statement as first written gives the corrected one: the correction asks less.  (`ValStart` as first written is
false, `not_valStart`: a lemma from it to `ValStartR` was vacuous, and item 1049 deleted it.) -/
lemma keySavedE_of {i : String} {s s' : ScannerState} (h : KeySaved i s s') : KeySavedE i s s' :=
  fun u e r col hk hu _ => h u e r col hk hu

/-- **FIRST-KEY SIDE.**  The cursor's head opens a mapping whose first key stands at the content character. -/
lemma first_key_sideR {i : String} {s s' : ScannerState} {m b fin : SurfPos} {e₁ e₃ e₄ : List Event}
    (hB : Behind s') (hk : KeyAt (skipSep (surf i s)) m e₁) (hTl : Tails i s (levelsOf s) m b e₃)
    (hR : Rest b fin e₄) (hfin : fin.chars = []) (hw : topWidth s ≤ (skipSep (surf i s)).col)
    (hV : ValStartR) (hY : KeyStop i s s') (hK : KeySavedE i s s') (hL : LevelsCut i s s') (hE : KeysKept i s s') : Cursor i s' := by
  obtain ⟨u, k₁, k₂, hk, -, hcv⟩ := hk
  cases hcv; rename_i u₁ x₁ x₂ hl hrest
  obtain ⟨hl, rfl⟩ := hl
  cases hl; rename_i r col
  have hce : colonEnd r = true := by cases hrest with | mk _ _ _ _ _ hv _ => exact hV _ _ _ _ _ hv
  obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl hce
  have ho := hY _ _ r col hk rfl hce
  exact cursor_kept (head_behind hB (.inr ⟨hok, by
    rw [hcol]
    exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ hrest⟩)) hTl hR hfin hw hL hE

/-- **NEXT-KEY SIDE.**  The cursor's head stops in front of the content character, at a line start, the end, or
with no level open; an open mapping's tail reads the plain as its next key. -/
lemma next_key_sideR {i : String} {s s' : ScannerState} {m b fin : SurfPos} {e₃ e₄ : List Event}
    (hB : Behind s') (hcp : Hd PlainP (skipSep (surf i s))) (hmk : ¬ SCForbidden (skipSep (surf i s))) (hTl : Tails i s (levelsOf s) m b e₃) (hR : Rest b fin e₄)
    (hfin : fin.chars = []) (hsk : skipSep m = skipSep (surf i s)) (hst : m.col = 0 ∨ m.chars = [] ∨ levelsOf s = [])
    (hV : ValStartR) (hY : KeyStop i s s') (hK : KeySavedE i s s') (hL : LevelsCut i s s') (hE : KeysKept i s s') : Cursor i s' := by
  unfold LevelsCut at hL; unfold KeysKept at hE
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
    obtain ⟨hok, hcol⟩ := hK _ _ r col hk rfl (hV _ _ _ _ _ hval)
    have ho := hY _ _ r col hk rfl (hV _ _ _ _ _ hval)
    have hkv : ColonVal s'.simpleKey.pos.col (surf i s') m₂ ([] ++ (y₂ ++ k₂)) := by
      rw [hcol, ← hw]; exact .mk _ _ _ [] _ ⟨⟨_, ho, .mk _ _⟩, rfl⟩ (.mk _ _ _ _ _ hval hmt)
    have hpost' : Tails i s' post m₂ b k₃ := by
      rw [tails_congr_on post fun x hx => hE x (by rw [hls']; simp [hx])]; exact hpost
    have htl : Tails i s' (levelsOf s') m₂ b k₃ := by
      rw [hls']; exact tails_skip pre' (.mk _ _ _ [] _ (levelTail_nil i s' l m₂) hpost')
    exact ⟨fin, _, TSeq.mk _ _ _ _ _ (head_behind hB (.inr ⟨hok, hkv⟩)) (TSeq.mk _ _ _ _ _ htl hR), hfin⟩

/-! ## The three sides assembled: which reading the cursor supplies -/

/-- **The bare `plain` step on its named hypotheses.**  The cursor's own reading is the one spent: `park_land` and
`park_at` (proved) send its head to `Land`'s node side, to `Land`'s `KeyAt` side, or to a stop in front of the
plain, and `tails_key` (proved) reads the next key off the tails. -/
lemma cursor_plain_sidesR {i : String} {s s' : ScannerState} (hf : s.flowLevel = 0) (hp : (propsOf s).isEmpty = true)
    (hC : Cursor i s) (hcp : Hd PlainP (skipSep (surf i s))) (hmk : ¬ SCForbidden (skipSep (surf i s))) (hF : BareFront i s) (hB : Behind s')
    (hPick : Pick i s) (hA : RouteA i s s') (hDone : BlankDone i s') (hV : ValStartR) (hY : KeyStop i s s') (hK : KeySavedE i s s')
    (hL : LevelsCut i s s') (hE : KeysKept i s s') : Cursor i s' := by
  obtain ⟨hv, hi, hD⟩ := hF
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hTR
  cases hTR; rename_i b e₃ e₄ hTl hR
  have hH0 := hH
  have land : Land (surf i s) m e₁ → topWidth s ≤ (skipSep (surf i s)).col → Cursor i s' := by
    rintro (⟨n, m₀, hn, hc⟩ | hk) hw
    · exact node_side hB hH0 hTl hR hfin hn hc hw hPick hA hDone hL hE
    · exact first_key_sideR hB hk hTl hR hfin hw hV hY hK hL hE
  have tail : skipSep m = skipSep (surf i s) → (m.col = 0 ∨ m.chars = [] ∨ levelsOf s = []) → Cursor i s' :=
    fun hsk hst => next_key_sideR hB hcp hmk hTl hR hfin hsk hst hV hY hK hL hE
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

/-! ## The scanner facts `KeyStop` lacks

Stated, not proved.  The rows' tie to `KeySaved` is in `Tests/AdversarialInstantiation/PlainCorrectedTie.lean`. -/

/-- FIRST FACT `KeyStop` lacks: the scalar stays on the preprocessed state's line when an implicit key read at the
content character ends at a `:` with a blank, a break or the end behind it.  (Against the line of the state in
front of preprocessing it is false at `k: v⏎j: w`.) -/
def StaysOnLine (i : String) (s s' : ScannerState) : Prop :=
  ∀ p c u e r col, scanNextToken_preprocess s = .ok (some (p, c)) → TImplicitKey (skipSep (surf i s)) u e →
    u = ⟨':' :: r, col⟩ → colonEnd r = true → s'.line = p.line

/-- SECOND FACT `KeyStop` lacks, as first stated: no in-line entry of a plain leaves the scanner's stop.  FALSE at
`a #` on the node side (the stop is the `#`, which `SNbNsPlainInLineEntry.hash` reads); false at no key row. -/
def StopNoEntry (c : YamlContext) (i : String) (s' : ScannerState) : Prop :=
  ∀ z, ¬ SNbNsPlainInLineEntry c (surf i s') z

/-- The second fact where the rows read no failure: the stop is the blanks behind the end of a one-line plain read
at the content character, and no in-line entry leaves that end. -/
def EndNoEntry (i : String) (s s' : ScannerState) : Prop :=
  ∃ g, SNsPlainOneLine .blockKey (skipSep (surf i s)) g ∧ GStar SSWhite g (surf i s') ∧
    ∀ z, ¬ SNbNsPlainInLineEntry .blockKey g z

/-- What route A needs beside it: no continuation line at the floor's indentation or deeper leaves the stop.
FALSE as stated at `a⏎...`: the line behind the break is a marker line, which only `SForbiddenFree` excludes. -/
def StopNoLine (i : String) (s s' : ScannerState) : Prop :=
  ∀ n a b d e z, n₀ s ≤ n → GStar SSWhite (surf i s') a → SBBreak a b → GStar (SLEmpty n .flowIn) b d →
    SFlowLinePrefix n d e → ¬ SNsPlainChar .flowOut e z

/-- The second fact is one statement for the key (`blockKey`) and for route A's node (`flowOut`). -/
lemma plainChar_blockKey_iff {x z : SurfPos} : SNsPlainChar .blockKey x z ↔ SNsPlainChar .flowOut x z :=
  ⟨fun h => by
    cases h with
    | safe _ _ _ h₁ h₂ h₃ => exact .safe _ _ _ _ h₁ h₂ h₃
    | colonSafe p _ _ _ h₁ => exact .colonSafe _ p _ _ _ h₁,
   fun h => by
    cases h with
    | safe _ _ _ h₁ h₂ h₃ => exact .safe _ _ _ _ h₁ h₂ h₃
    | colonSafe p _ _ _ h₁ => exact .colonSafe _ p _ _ _ h₁⟩
lemma stopNoEntry_iff {i : String} {s' : ScannerState} : StopNoEntry .blockKey i s' ↔ StopNoEntry .flowOut i s' := by
  have key : ∀ x z, SNbNsPlainInLineEntry .blockKey x z ↔ SNbNsPlainInLineEntry .flowOut x z := fun x z =>
    ⟨fun h => by
      cases h with
      | mk _ _ h₁ h₂ => exact .mk _ _ _ _ h₁ (plainChar_blockKey_iff.1 h₂)
      | hash _ h₁ => exact .hash _ _ _ h₁,
     fun h => by
      cases h with
      | mk _ _ h₁ h₂ => exact .mk _ _ _ _ h₁ (plainChar_blockKey_iff.2 h₂)
      | hash _ h₁ => exact .hash _ _ _ h₁⟩
  exact ⟨fun h z hz => h z ((key _ z).2 hz), fun h z hz => h z ((key _ z).1 hz)⟩

/-- **Route A's stop needs the second fact and one more.**  No step of a `flowOut` plain at the floor's indentation
or deeper leaves the scanner's stop, from the key side's second fact and `StopNoLine`; neither alone gives it. -/
lemma stop_no_pstep {i : String} {s s' : ScannerState} (hE : StopNoEntry .blockKey i s') (hL : StopNoLine i s s')
    {n : Nat} (hn : n₀ s ≤ n) {z : SurfPos} : ¬ PStep n .flowOut (surf i s') z := fun h => by
  cases h with
  | entry h => exact stopNoEntry_iff.1 hE _ h
  | line h₁ h₂ h₃ h₄ h₅ => exact hL _ _ _ _ _ _ hn h₁ h₂ h₃ h₄ h₅

/-- The lemma priced for the sweeps' quantifier, on the landed `stepN`: its states are scan prefixes. -/
lemma stepN_seed_prefix (i : String) (k : Nat) : ScanPrefix i (stepN k (scanSeed i)) := stepN_prefix k .seed

#print axioms not_valStart
#print axioms not_keySaved
#print axioms cursor_plain_sidesR
#print axioms stop_no_pstep
#print axioms stepN_seed_prefix
end L4YAML.Tests.Guards.PlainSidesCorrected
