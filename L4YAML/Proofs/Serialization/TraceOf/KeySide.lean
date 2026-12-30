/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Coupling.CouplingBridge
public import L4YAML.Proofs.Coupling.LandingTab
public import L4YAML.Proofs.Coupling.ScannerCoupling
public import L4YAML.Proofs.Coupling.TabIndentBridge
public import L4YAML.Proofs.Foundation.SurfaceSpan
public import L4YAML.Proofs.Production.PreprocessProduction
public import L4YAML.Proofs.Production.StreamAccum
public import L4YAML.Proofs.Scanner.CloseStaleExplicitKey
public import L4YAML.Proofs.Scanner.ColFloor
public import L4YAML.Proofs.Scanner.ContentAllowDirectives
public import L4YAML.Proofs.Scanner.CursorReplay
public import L4YAML.Proofs.Scanner.DirectiveReplay
public import L4YAML.Proofs.Scanner.DirectiveRuns
public import L4YAML.Proofs.Scanner.DocStartLiveInv
public import L4YAML.Proofs.Scanner.EntryBoundaryLayout
public import L4YAML.Proofs.Scanner.FlowAdjacency
public import L4YAML.Proofs.Scanner.IndentStackBase
public import L4YAML.Proofs.Scanner.IndentStackCover
public import L4YAML.Proofs.Scanner.IndentStackMono
public import L4YAML.Proofs.Scanner.LineOpenGuard
public import L4YAML.Proofs.Scanner.PreprocessIndentStable
public import L4YAML.Proofs.Scanner.PropsAdjacent
public import L4YAML.Proofs.Scanner.PropsRunLineCoupling
public import L4YAML.Proofs.Scanner.ScalarWalkColFloor
public import L4YAML.Proofs.Scanner.ScanStrictCoupling
public import L4YAML.Proofs.Scanner.ScannerContracts
public import L4YAML.Proofs.Scanner.ScannerCorrectness
public import L4YAML.Proofs.Scanner.ScannerDirectivesPresent
public import L4YAML.Proofs.Scanner.StaleCursorFloor
public import L4YAML.Proofs.Serialization.SerializationWellFormed
public import L4YAML.Proofs.Serialization.TokenEvents
public import L4YAML.Proofs.Serialization.TraceOf.ContentTransports
public import L4YAML.Proofs.Serialization.TraceOf.DocBridge
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import L4YAML.Scanner.Document
public import L4YAML.Scanner.Indent
public import L4YAML.Scanner.NodeProperties
public import L4YAML.Scanner.Scalar
public import L4YAML.Scanner.Scanner
public import L4YAML.Scanner.SimpleKey
public import L4YAML.Scanner.State
public import L4YAML.Scanner.TokenQueries
public import L4YAML.Scanner.Whitespace
public import L4YAML.Spec.CharPredicates
public import L4YAML.Spec.Types
public import L4YAML.Surface.Basic
public import L4YAML.Surface.Combinators
public import L4YAML.Token.Token

@[expose] public section

/-! # The `key` side for every input (capstone 7.7, leg `scans`; item 1032)

`sideKey : SideKey input` with no scan premise.  The side is cut by the reason `ColonKey` holds (`KeyColonResidue`), and the
residue by where the key was saved: behind a node on its line (`NodeLineContent`, off `NodeStepKey` and `NodeNic`), behind a
property on its line (`PropLineBody`), and saved at the step itself (`SameLineSaved`, off `noColon_saved`).
The Boolean mirrors, their ties and the rows stay in `Tests/AdversarialInstantiation/KeyAskedNoColon.lean` (`PKeyAsked`). -/

set_option autoImplicit false

namespace L4YAML.Proofs.Serialization.TraceOf.KeySide
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentTransports
open L4YAML.Proofs.StreamAccum L4YAML.Proofs L4YAML.CharPredicates L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.DirectiveReplay
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- A possible saved key is on no later line than the cursor, behind every step of a scan. -/
def KeyLineBehind (input : String) : Prop :=
  ∀ s, ScanPrefix input s → s.simpleKey.possible = true → s.simpleKey.pos.line ≤ s.line

/-- A body's dispatch that leaves a possible key found one: `dispatchContent_key_pos`'s twin. -/
lemma dispatchContent_key_possible {s s' : ScannerState} {c : Char}
    (hok : scanNextToken_dispatchContent s c = .ok s')
    (h1 : c ≠ '&') (h2 : c ≠ '*') (h3 : c ≠ '!') (hp : s'.simpleKey.possible = true) :
    s.simpleKey.possible = true := by
  by_cases hbs : c = '|' ∨ c = '>'
  · rw [L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_simpleKey_false hbs hok] at hp; cases hp
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i heq; exact absurd (by simpa using heq) h1
  split at hok
  · rename_i heq; exact absurd (by simpa using heq) h2
  split at hok
  · rename_i heq; exact absurd (by simpa using heq) h3
  split at hok
  · rename_i heq
    exact absurd (by simpa using heq) hbs
  split at hok
  · split at hok
    · cases hok
    · rename_i s₁ h_s
      have hk := L4YAML.Proofs.ScannerCorrectness.scanDoubleQuoted_preserves_simpleKey _ _ h_s
      have h := Except.ok.inj hok; subst h
      split at hp
      · rw [← hk]; exact hp
      · rw [← hk]; exact hp
  split at hok
  · split at hok
    · cases hok
    · rename_i s₁ h_s
      have hk := L4YAML.Proofs.ScannerCorrectness.scanSingleQuoted_preserves_simpleKey _ _ h_s
      have h := Except.ok.inj hok; subst h
      split at hp
      · rw [← hk]; exact hp
      · rw [← hk]; exact hp
  split at hok
  · rw [← L4YAML.Proofs.ScannerCorrectness.scanPlainScalar_preserves_simpleKey _ _ hok]; exact hp
  · cases hok

/-- **The mechanism, by build**: a body over a line break keys no accepted `:` behind it, from `KeyLineBehind` and landed lemmas only. -/
lemma multiline_of_keyLine {input : String} (h : KeyLineBehind input) {sc s' s_prep : ScannerState} {c : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0) (h_ok : scanNextToken sc = .ok (some s'))
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, c))) (h_c : ContentStep s_prep s' c)
    (hc : c ≠ '&' ∧ c ≠ '*' ∧ c ≠ '!') (h_line : s'.line ≠ s_prep.line) :
    ∀ q s'', scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
      q.simpleKey.pos.offset = q.offset ∨ q.simpleKey.possible = false ∨
        ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l := by
  intro q s'' hq hi
  obtain ⟨sp, h_corr⟩ := corr_of_prefix path
  obtain ⟨sp_prep, hcp⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp h_corr s_prep c h_pre
  obtain ⟨sp', hc'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_corr sc sp h_corr s' h_ok
  obtain ⟨sp_q, hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s' sp' hc' q ':' hq
  have h_fl : s_prep.flowLevel = 0 := by
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ h_pre]; exact h0
  obtain ⟨-, h_not_doc, h_dispatch⟩ := h_c
  generalize h_ad : (if s_prep.allowDirectives then
    { s_prep with allowDirectives := false, documentEverStarted := true } else s_prep) = s_ad
      at h_not_doc h_dispatch
  have h3 : s_ad.flowLevel = 0 ∧ s_ad.simpleKey = s_prep.simpleKey ∧ s_ad.offset = s_prep.offset ∧
      s_ad.peek? = s_prep.peek? := by
    rw [← h_ad]; split <;> exact ⟨h_fl, rfl, rfl, rfl⟩
  obtain ⟨h_fla, h_ska, h_offa, h_pka⟩ := h3
  have h_fl' : s'.flowLevel = 0 := by
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ h_dispatch]; exact h_fla
  have h_nfq : q.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hq, h_fl']; rfl
  rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hq with hs | hs
  · exact .inl (by rw [hs.2]; rfl)
  by_cases hposs : q.simpleKey.possible = false
  · exact .inr (.inl hposs)
  replace hposs : q.simpleKey.possible = true := by simpa using hposs
  by_cases h_beh : q.simpleKey.pos.offset = q.offset
  · exact .inl h_beh
  by_cases h_ek : ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l
  · exact .inr (.inr h_ek)
  exfalso
  have h_kk : KeyKept q := fun l hl =>
    Classical.byContradiction fun hn => h_ek ⟨l, hl, fun h => hn (.inl h),
      Classical.byContradiction fun h => hn (.inr ⟨h_beh, h⟩)⟩
  have h_cl := colon_key_line hi h_nfq hposs h_kk
  have h_p' : s'.simpleKey.possible = true := by rw [← hs]; exact hposs
  have h_pos : q.simpleKey.pos = s_prep.simpleKey.pos := by
    rw [hs, dispatchContent_key_pos h_dispatch hc.1 hc.2.1 hc.2.2 h_p', h_ska]
  have h_in' : s'.input = sc.input := scanNextToken_input h_corr h_ok
  have h_inp : s_prep.input = sc.input := L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre
  have h_gt : s_prep.offset < s'.offset := by
    have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_offset_gt s_ad s' c
      (L4YAML.Proofs.ScalarWalkColFloor.peek_some_lt
        (by rw [h_pka]; exact L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre))
      (by rw [h_pka]; exact L4YAML.Proofs.StreamAccum.preprocess_some_peek h_pre)
      (by by_cases h : s_ad.col = 0
          · simp [h_not_doc h]
          · simp [h]) h_dispatch
    omega
  have h_le1 : s_prep.line ≤ s'.line := line_le_of_corr hcp hc' (by rw [h_in', h_inp]) (Nat.le_of_lt h_gt)
  have h_le2 : s'.line ≤ q.line := line_le_of_corr hc' hcq
    (L4YAML.Proofs.TabIndentBridge.preprocess_input hq)
    (L4YAML.Proofs.ScannerCorrectness.preprocess_offset_ge _ _ _ hq)
  have h_kl : s_prep.simpleKey.pos.line ≤ s_prep.line := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape h_pre with hf | hf
    · rw [hf.2]; exact Nat.le_refl _
    · have hpp : sc.simpleKey.possible = true := by
        rw [← hf, ← h_ska]; exact dispatchContent_key_possible h_dispatch hc.1 hc.2.1 hc.2.2 h_p'
      have := line_le_of_corr h_corr hcp h_inp
        (L4YAML.Proofs.ScannerCorrectness.preprocess_offset_ge _ _ _ h_pre)
      have := h sc path hpp
      rw [hf]; omega
  rw [h_pos] at h_cl
  omega

/-- The candidate residue: behind an asked step that is no property's and leaves none of `NoColon`'s facts, a `:` the
dispatcher takes is no inherited key's (`ColonKey`'s last three disjuncts). -/
def KeyColonResidue (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false →
    KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c → (PropLast sc → PropOwed sc s_prep s' c) →
    c ≠ '&' → c ≠ '!' → ¬ NoColon s' →
    ∀ q s'', scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
      q.simpleKey.pos.offset = q.offset ∨ q.simpleKey.possible = false ∨
        ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l

/-- The other NEW link: an asked body step that stays on its line leaves `NoColon`. -/
def SameLineNoColon (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c →
    (PropLast sc → PropOwed sc s_prep s' c) → c ≠ '&' → c ≠ '!' →
    (s'.line = s_prep.line ∨ c = '*') → NoColon s'

/-- **The chain, by build**: the two NEW links give `KeyColonResidue`. -/
lemma residue_of_links {input : String} (hk : KeyLineBehind input) (hs : SameLineNoColon input) :
    KeyColonResidue input := by
  intro sc s' s_prep c B h0 hp hcs ha h1 h2 ha' hb hn
  by_cases hl : s'.line = s_prep.line ∨ c = '*'
  · exact absurd (hs sc s' s_prep c B h0 hp hcs ha h1 h2 ha' hb hl) hn
  · exact multiline_of_keyLine hk B.2.2.1 B.2.1 B.1 hp hcs
      ⟨ha', fun e => hl (.inr e), hb⟩ fun e => hl (.inl e)

/-- `KeyLineBehind` is LANDED: it is `ColFloor.key` of the scan's bundle; `KeyPosLine` is not needed. -/
lemma keyLineBehind_landed (input : String) : KeyLineBehind input := fun _ path hp => by
  have := (bundle_of_prefix path).cf.key hp
  unfold L4YAML.Proofs.ColFloor.Behind at this; omega

/-- The residue from the one NEW link `SameLineNoColon`. -/
lemma residue_of_sameLine {input : String} (hs : SameLineNoColon input) : KeyColonResidue input :=
  residue_of_links (keyLineBehind_landed input) hs

/-- `SameLineNoColon` where the body's key was saved at it (`simpleKeyAllowed` at the preprocessed state). -/
def SameLineSaved (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c →
    (PropLast sc → PropOwed sc s_prep s' c) → c ≠ '&' → c ≠ '!' →
    (s'.line = s_prep.line ∨ c = '*') → s_prep.simpleKeyAllowed = true → NoColon s'

/-- `SameLineNoColon` where no key was saved at the body: no sampled step is asked here. -/
def SameLineUnsaved (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c →
    (PropLast sc → PropOwed sc s_prep s' c) → c ≠ '&' → c ≠ '!' →
    (s'.line = s_prep.line ∨ c = '*') → s_prep.simpleKeyAllowed = false → NoColon s'

/-- The goal `noColon_saved`'s proof leaves at a content character, as printed: a body opening with `:` across whites behind a node on its line, its key saved at it. -/
def FreshNodeArm (input : String) : Prop :=
  ∀ s p t, ScanPrefix input s → s.flowLevel = 0 → scanNextToken s = .ok (some t) →
    scanNextToken_preprocess s = .ok (some (p, ':')) → ContentStep p t ':' → t.line = p.line →
    p.simpleKeyAllowed = true → scanNextToken_checkBareDocument p = .ok () → KeyOwed ⟨input.toList, 0⟩ s p t ':' →
    NodeLast s → p.line = s.line → s.col ≠ 0 → NoColon p

/-- `UnsavedNotOwed`'s arm behind a node: the scanner takes no content step there with no key saved. Its mirror `nodeLineContentB` is tied by `nodeLineContent_iff_rows`. -/
def NodeLineContent (input : String) : Prop :=
  ∀ s p t c, ScanPrefix input s → s.flowLevel = 0 → scanNextToken s = .ok (some t) →
    scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c → NodeLast s → p.simpleKeyAllowed = true

/-- `UnsavedNotOwed`'s arm behind a property: a body with no key saved at it is no alias and not right behind the property. Its mirror `propLineBodyB` is tied by `propLineBody_iff_rows`. -/
def PropLineBody (input : String) : Prop :=
  ∀ r s p t c, PropStep input r s → s.flowLevel = 0 → scanNextToken s = .ok (some t) →
    scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c → p.simpleKeyAllowed = false →
    c ≠ '&' → c ≠ '!' → c ≠ '*' ∧ p.offset ≠ s.offset

/-- The candidate for `SameLineUnsaved`: a one-line body step with no key saved at it is not asked. -/
def UnsavedNotOwed (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false → c ≠ '&' → c ≠ '!' → (s'.line = s_prep.line ∨ c = '*') →
    s_prep.simpleKeyAllowed = false →
    ¬ (KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧ (PropLast sc → PropOwed sc s_prep s' c))

lemma sameLineUnsaved_of_notOwed {input : String} (h : UnsavedNotOwed input) : SameLineUnsaved input :=
  fun sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl hu =>
    absurd ⟨hK, hP⟩ (h sc s' s_prep c B h0 hp hcs ha ha' hb hl hu)

/-- `UnsavedNotOwed` from its two arms and landed lemmas (`stand`, `land_of_prop`): by build. -/
lemma unsavedNotOwed_of_lines {input : String} (h1 : NodeLineContent input) (h2 : PropLineBody input) :
    UnsavedNotOwed input := by
  rintro sc s' s_prep c ⟨h_ok, hf0, path, -⟩ - hp hc hta n1 n2 hln ha ⟨-, hP⟩
  have hd := (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1
  rcases stand path hf0 hd with ⟨hN, -⟩ | ⟨r, hS⟩ | ⟨-, hs, -⟩
  · rw [h1 sc s_prep s' c path hf0 h_ok hp hc hN] at ha; cases ha
  · obtain ⟨hl, -⟩ := land_of_prop hS hf0 hd hp ha
    obtain ⟨k1, k2⟩ := h2 r sc s_prep s' c hS hf0 h_ok hp hc ha n1 n2
    obtain ⟨pr, h, hr0, q, d, hq, hs, hdc⟩ := hS
    have hz := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hdc
      ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hs.2.2
    rcases hP (propLast_of_prop hs.2.2 hdc) with h | h | h | h | h | h | h | h | h
    · exact n1 h
    · exact k1 h
    · exact n2 h
    · rw [L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_ska (.inl h) hc.2.2] at hta; cases hta
    · rw [L4YAML.Proofs.StreamAccum.dispatchContent_blockScalar_ska (.inr h) hc.2.2] at hta; cases hta
    · exact hln.elim (fun e => h e) k1
    · omega
    · omega
    · exact k2 h
  · rw [L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono hs hp] at ha; cases ha

/-- The residue from what is still NEW: `SameLineSaved` and the two arms of the unsaved class. -/
lemma residue_of_arms {input : String} (h1 : SameLineSaved input) (h2 : NodeLineContent input)
    (h3 : PropLineBody input) : KeyColonResidue input :=
  residue_of_sameLine fun sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl => by
    cases h : s_prep.simpleKeyAllowed with
    | true => exact h1 sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl h
    | false => exact sameLineUnsaved_of_notOwed (unsavedNotOwed_of_lines h2 h3) sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl h

/-- **The assembly**: the residue, the library's `colonKey_of_noColon`, and at a property's step its `noColon_of_owed`. -/
lemma sideKey_all_of_residue (h : ∀ input, KeyColonResidue input) : ∀ input, SideKey input :=
  fun input sc s' s_prep c B h0 hp hcs ha h1 h2 h3 => .inr <| by
    have b := (bundle_of_prefix B.2.2.1).step B.1
    by_cases hn : NoColon s'
    · exact colonKey_of_noColon b h0 hn
    by_cases hc : c = '&' ∨ c = '!'
    · exact colonKey_of_noColon b h0
        (L4YAML.Proofs.Serialization.TraceOf.ContentTransports.noColon_of_owed B.2.2.1 B.2.1 B.1 hp hcs hc h1 (h3 hc))
    · exact fun q s'' hq hi => .inr (.inr (h input sc s' s_prep c B h0 hp hcs ha h1 h2
        (fun e => hc (.inl e)) (fun e => hc (.inr e)) hn q s'' hq hi))

/-- The per-step fact: behind a node's last token outside flow the key flag is down, or the cursor is at a line's start, or the line's rest is off the line (a block scalar's end). -/
def NodeStepKey (input : String) : Prop := ∀ s, ScanPrefix input s → s.flowLevel = 0 → NodeLast s →
  s.simpleKeyAllowed = false ∨ s.col = 0 ∨ L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s

/-- A preprocess that stays on its line keeps the key flag. -/
def PreLineFlag : Prop := ∀ (s p : ScannerState) (c : Char), scanNextToken_preprocess s = .ok (some (p, c)) →
  s.flowLevel = 0 → p.line = s.line → p.simpleKeyAllowed = s.simpleKeyAllowed

/-- A preprocess that leaves its line raises the key flag. -/
def PreLineRearm : Prop := ∀ (s p : ScannerState) (c : Char), scanNextToken_preprocess s = .ok (some (p, c)) →
  s.flowLevel = 0 → p.line ≠ s.line → p.simpleKeyAllowed = true

/-- A `:` that reaches content on a node's line passed the adjacent-value check: a key is saved at it. -/
def NodeColonCheck (input : String) : Prop := ∀ (s p t : ScannerState), ScanPrefix input s →
  scanNextToken s = .ok (some t) → scanNextToken_preprocess s = .ok (some (p, ':')) → ContentStep p t ':' →
  s.flowLevel = 0 → NodeLast s → p.line = s.line → s.col ≠ 0 → p.simpleKeyAllowed = true

/-- A preprocess that stays on its line off a line's start crosses white space only. -/
def PreLineWhites : Prop := ∀ (s p : ScannerState) (a b : SurfPos) (c : Char),
  scanNextToken_preprocess s = .ok (some (p, c)) → ScannerSurfCorr s a → ScannerSurfCorr p b → p.line = s.line →
  s.col ≠ 0 → GStar SSWhite a b

/-- `NodeLineKey` at a landing character that is on the line and no white: all `FreshNodeArm` asks (`:`). -/
def NodeLineKeyOn (input : String) : Prop :=
  ∀ s p c, ScanPrefix input s → s.flowLevel = 0 → scanNextToken_preprocess s = .ok (some (p, c)) →
    NodeLast s → p.line = s.line → s.col ≠ 0 → ¬(c = ' ' ∨ c = '\t') → ¬ L4YAML.Proofs.LineOpenGuard.OffLine c →
    p.simpleKeyAllowed = false

lemma freshNodeArm_of_nodeLineKeyOn {input : String} (h : NodeLineKeyOn input) : FreshNodeArm input :=
  fun s p _ path h0 _ hp _ _ ha _ _ hN hl hz => by
    rw [h s p _ path h0 hp hN hl hz (by decide) (by unfold L4YAML.Proofs.LineOpenGuard.OffLine; decide)] at ha
    cases ha

/-- `NodeLineKeyOn` from the per-step fact and two links: assembly, no link proved. -/
lemma nodeLineKeyOn_of_links {input : String} (a1 : NodeStepKey input) (a2 : PreLineFlag) (a6 : PreLineWhites) :
    NodeLineKeyOn input := by
  intro s p c path h0 hp hN hl hz hw ho
  rcases a1 s path h0 hN with h | h | h
  · rw [a2 s p c hp h0 hl]; exact h
  · exact absurd h hz
  · exfalso
    obtain ⟨a, ha⟩ := corr_of_prefix path
    obtain ⟨b, hb⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s a ha p c hp
    exact ho ((h _ ha.chars_from).across_whites (a6 s p a b c hp ha hb hl hz)
      (L4YAML.Proofs.LineOpenGuard.head_of_peek hb (L4YAML.Proofs.StreamAccum.preprocess_some_peek hp)) hw)

/-- `NodeLineContent` from four links and landed lemmas (`stand`, `nodeRest_of_prefix`): assembly, no link proved. -/
lemma nodeLineContent_of_links {input : String} (a2 : PreLineFlag) (a4 : PreLineRearm) (a5 : NodeColonCheck input)
    (a6 : PreLineWhites) : NodeLineContent input := by
  intro s p t c path h0 h_ok hp hc hN
  by_cases hl : p.line = s.line
  case neg => exact a4 s p c hp h0 hl
  have hd := (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1
  by_cases hz : s.col = 0
  · rw [a2 s p c hp h0 hl]
    rcases stand path h0 hd with ⟨-, h⟩ | ⟨r, pr, h, -, q, d, hq, hs, hdc⟩ | ⟨-, h, -⟩
    · exact h hz
    · exact absurd hN (not_nodeLast_of_prop hs.2.2 hdc)
    · exact h
  · obtain ⟨a, ha⟩ := corr_of_prefix path
    obtain ⟨b, hb⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s a ha p c hp
    obtain ⟨hw', h'⟩ := L4YAML.Proofs.LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
    have := h' (((nodeRest_of_prefix path h0 hN ha).resolve_left (by rw [ha.col_eq]; exact hz)).across_whites
      (a6 s p a b c hp ha hb hl hz)
      (L4YAML.Proofs.LineOpenGuard.head_of_peek hb (L4YAML.Proofs.StreamAccum.preprocess_some_peek hp)) hw')
    subst this
    exact a5 s p t path h_ok hp hc h0 hN hl hz

/-- `...` leaves no node's last token. -/
lemma not_nodeLast_docEnd {s s' : ScannerState} (hd : scanDocumentEnd s = .ok s') : ¬ NodeLast s' := by
  rintro ⟨t, ht, h⟩
  obtain ⟨ends, de, htk, -, hde⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens s s' hd
  have : t = de := by
    have h2 : s'.tokens.toList.getLast? = some de := by rw [htk]; simp
    have h3 : s'.tokens.back? = s'.tokens.toList.getLast? := by
      simp [Array.back?, List.getLast?_eq_getElem?]
    rw [h3, h2] at ht; exact (Option.some.inj ht).symm
  subst this
  rw [hde] at h
  rcases h with h | h | h <;> cases h

/-- Behind a node's last token no directive is allowed: `Inv.allow` read at the last token. -/
lemma allow_of_nodeLast {input : String} {s : ScannerState} (path : ScanPrefix input s) (h : NodeLast s) :
    s.allowDirectives = false := by
  obtain ⟨t, ht, hv⟩ := h
  have ha := (L4YAML.Proofs.DirectiveReplay.inv_of_prefix path).allow
  obtain ⟨L, hs⟩ : ∃ L, L4YAML.Proofs.DirectiveRuns.vals s = L ++ [t.val] := by
    have h3 : s.tokens.back? = s.tokens.toList.getLast? := by
      simp [Array.back?, List.getLast?_eq_getElem?]
    rw [h3] at ht
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp ht
    exact ⟨l.map Positioned.val, by
      simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, hl]⟩
  rw [ha, hs, L4YAML.Proofs.DirectiveReplay.allowRun_snoc]
  rcases hv with hv | hv | hv
  · cases htv : t.val <;> simp_all [YamlToken.isNodeBody, L4YAML.Proofs.DirectiveReplay.allowStep]
  · rw [hv]; rfl
  · rw [hv]; rfl

/-- A flow indicator that lands at depth 0 lowers the key flag: it is a `]` or a `}`. -/
lemma flowIndicator_allowed {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (h0 : s'.flowLevel = 0) :
    s'.simpleKeyAllowed = false := by
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (have hs := Option.some.inj (Except.ok.inj h); subst hs
       first
         | rfl
         | (rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel] at h0; omega)
         | (rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel] at h0; omega)
         | (rename_i hne _ _ heq
            rw [L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ heq] at h0
            exact absurd (by simpa using h0) hne))

/-- `NodeStepKey`'s body behind one step, by the step's arm. -/
lemma nodeStepKey_step {input : String} {p sc : ScannerState} (path : ScanPrefix input sc)
    (h_ok : scanNextToken p = .ok (some sc)) (hend : sc.inputEnd = sc.input.utf8ByteSize)
    (h0 : sc.flowLevel = 0) (h_nl : NodeLast sc) :
    sc.simpleKeyAllowed = false ∨ sc.col = 0 ∨ L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine sc := by
  obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
  rcases hk with ⟨rfl, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have ha := (L4YAML.Proofs.DirectiveRuns.scanDirective_fields q sc hd).2.2
    rw [L4YAML.Proofs.DocStartLiveInv.scanDirective_allowDirectives_true q sc hd] at ha
    exact absurd ha (by rw [allow_of_nodeLast path h_nl]; simp)
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
    · exact absurd h_nl (not_nodeLast_docStart _)
    · exact absurd h_nl (not_nodeLast_docEnd hd)
  · exact .inl (flowIndicator_allowed hf h0)
  · exact absurd h_nl (TPendingNode.not_nodeLast_dispatchBlock hi.2)
  · by_cases hpr : c = '&' ∨ c = '!'
    · exact absurd h_nl (not_nodeLast_of_prop hc.2.2 hpr)
    · by_cases hbs : c = '|' ∨ c = '>'
      · exact .inr (L4YAML.Proofs.LineOpenGuard.dispatchContent_blockScalar_restOffLine hbs hend hc.2.2)
      · exact .inl (L4YAML.Proofs.StreamAccum.dispatchContent_value_key_facts hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))
          (fun h => hbs (.inl h)) (fun h => hbs (.inr h))).2

/-- `NodeStepKey` for every input. -/
lemma nodeStepKey (input : String) : NodeStepKey input := by
  intro s path h0 h_nl
  cases path with
  | seed =>
    exfalso
    obtain ⟨t, ht, hv⟩ := h_nl
    unfold L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed at ht
    split at ht
    · simp only [ScannerState.consumeBOM, ScannerState.advance] at ht
      repeat' split at ht
      all_goals
        simp [ScannerState.emit, ScannerState.mk'] at ht
        subst ht
        rcases hv with hv | hv | hv <;> cases hv
    · simp [ScannerState.emit, ScannerState.mk'] at ht
      subst ht
      rcases hv with hv | hv | hv <;> cases hv
  | step hp h =>
    obtain ⟨sp, hc⟩ := corr_of_prefix (.step hp h)
    exact nodeStepKey_step (.step hp h) h hc.end_eq h0 h_nl

/-- A content step outside flow is the dispatcher's content arm: its gates stood aside. -/
lemma content_arm {s p t : ScannerState} {c : Char} (h_ok : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (hc : ContentStep p t c) (h0 : s.flowLevel = 0) :
    BlockGate p c ∧ scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none := by
  obtain ⟨q, d, hq, hk⟩ := step_kind h_ok
  rw [hp] at hq
  obtain ⟨rfl, rfl⟩ : p = q ∧ c = d := by simpa using hq
  rcases hk with ⟨rfl, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨hG, hb', -⟩
  · have h1 := (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p t hd).2.2
    rw [L4YAML.Proofs.DocStartLiveInv.scanDirective_allowDirectives_true p t hd,
      L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ hc.2.2] at h1
    split at h1 <;> simp_all
  · exfalso
    have hb : atDocumentBoundary p = true := by
      unfold atDocumentBoundary
      rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have hz : p.col = 0 := by
      unfold atDocumentBoundary atDocumentStart atDocumentEnd at hb
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hb
      rcases hb with h | h <;> exact h.1.1.1.1
    rw [hc.not_boundary hz] at hb
    cases hb
  · exfalso
    have hf0 : (adOf p).flowLevel = 0 := by
      unfold adOf; split <;> simp [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]
    have h1 := flow_dispatch_open hf hf0
    rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2] at h1
    change 1 ≤ (adOf p).flowLevel at h1
    omega
  · exfalso
    by_cases hpr : c = '&' ∨ c = '!'
    · exact TPendingNode.not_propLast_dispatchBlock hi.2 (propLast_of_prop hc.2.2 hpr)
    · exact TPendingNode.not_nodeLast_dispatchBlock hi.2
        (nodeLast_of_content hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h)))
  · exact ⟨hG, hb'⟩

/-- Behind a finished node outside flow the indent check is spent, or the cursor is at a line start, or the rest is off the line. -/
def NodeNic (input : String) : Prop :=
  ∀ s, ScanPrefix input s → s.flowLevel = 0 → NodeLast s →
    s.needIndentCheck = false ∨ s.col = 0 ∨
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s

/-- A flow indicator's step that ends outside flow spends the indent check. -/
lemma flowIndicator_nic {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) (h0 : s'.flowLevel = 0) :
    s'.needIndentCheck = false := by
  replace h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (have hs := Option.some.inj (Except.ok.inj h); subst hs
       first
         | rfl
         | (rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel] at h0; omega)
         | (rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel] at h0; omega)
         | (rename_i hne _ _ heq
            rw [L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ heq] at h0
            exact absurd (by simpa using h0) hne))

/-- `NodeNic` at a step. -/
lemma nodeNic_step {input : String} {p sc : ScannerState} (path : ScanPrefix input sc)
    (h_ok : scanNextToken p = .ok (some sc)) (hend : sc.inputEnd = sc.input.utf8ByteSize)
    (h0 : sc.flowLevel = 0) (h_nl : NodeLast sc) :
    sc.needIndentCheck = false ∨ sc.col = 0 ∨ L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine sc := by
  obtain ⟨q, c, hq, hk⟩ := step_kind h_ok
  rcases hk with ⟨rfl, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have ha := (L4YAML.Proofs.DirectiveRuns.scanDirective_fields q sc hd).2.2
    rw [L4YAML.Proofs.DocStartLiveInv.scanDirective_allowDirectives_true q sc hd] at ha
    exact absurd ha (by rw [allow_of_nodeLast path h_nl]; simp)
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hd⟩
    · exact absurd h_nl (not_nodeLast_docStart _)
    · exact absurd h_nl (not_nodeLast_docEnd hd)
  · exact .inl (flowIndicator_nic hf h0)
  · exact absurd h_nl (TPendingNode.not_nodeLast_dispatchBlock hi.2)
  · by_cases hpr : c = '&' ∨ c = '!'
    · exact absurd h_nl (not_nodeLast_of_prop hc.2.2 hpr)
    · by_cases hbs : c = '|' ∨ c = '>'
      · exact .inr (L4YAML.Proofs.LineOpenGuard.dispatchContent_blockScalar_restOffLine hbs hend hc.2.2)
      · have hfl : p.flowLevel = 0 := by
          have h1 := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
          have h2 := preprocess_preserves_flowLevel _ _ _ hq
          rw [h0] at h1
          change 0 = (adOf q).flowLevel at h1
          have h3 : (adOf q).flowLevel = q.flowLevel := by unfold adOf; split <;> rfl
          omega
        have hn := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
          (by unfold ScannerState.inFlow; rw [hfl]; rfl) hq
        exact .inl (dispatchContent_needIndentCheck_false hc.2.2 (fun h => hpr (.inl h)) (fun h => hpr (.inr h))
          (fun h => hbs (.inl h)) (fun h => hbs (.inr h)) (by split <;> exact hn))

/-- `NodeNic` for every input. -/
lemma nodeNic (input : String) : NodeNic input := by
  intro s path h0 h_nl
  cases path with
  | seed =>
    exfalso
    obtain ⟨t, ht, hv⟩ := h_nl
    unfold L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed at ht
    split at ht
    · simp only [ScannerState.consumeBOM, ScannerState.advance] at ht
      repeat' split at ht
      all_goals
        simp [ScannerState.emit, ScannerState.mk'] at ht
        subst ht
        rcases hv with hv | hv | hv <;> cases hv
    · simp [ScannerState.emit, ScannerState.mk'] at ht
      subst ht
      rcases hv with hv | hv | hv <;> cases hv
  | step hp h =>
    obtain ⟨sp, hc⟩ := corr_of_prefix (.step hp h)
    exact nodeNic_step (.step hp h) h hc.end_eq h0 h_nl

/-- A preprocess reads its line and key flag off the skip. -/
lemma pre_line {s p : ScannerState} {c : Char} (hp : scanNextToken_preprocess s = .ok (some (p, c))) :
    ∃ k, skipToContent s = .ok k ∧ p.line = k.line ∧ p.simpleKeyAllowed = k.simpleKeyAllowed := by
  obtain ⟨u, k, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  refine ⟨k, hsk, ?_, ?_⟩
  · rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
    rcases hu with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _
  · rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_allowed]
    rcases hu with rfl | rfl
    · rfl
    · exact L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed _ _

/-- `PreLineFlag`. -/
lemma preLineFlag : PreLineFlag := fun s p c hp _ hl => by
  obtain ⟨k, hsk, h1, h2⟩ := pre_line hp
  unfold skipToContent at hsk
  rw [h2]; exact skipToContentLoop_allowed_of_line_eq _ hsk (h1 ▸ hl)

/-- `PreLineRearm`. -/
lemma preLineRearm : PreLineRearm := fun s p c hp h0 hl => by
  obtain ⟨k, hsk, h1, h2⟩ := pre_line hp
  rw [h2]
  exact L4YAML.Proofs.StaleCursorFloor.skipToContent_allowed_of_line_ne hsk (by simp [ScannerState.inFlow, h0]) (h1 ▸ hl)

/-- A preprocess that stays on its line off a line's start: whites only, and the stale tail's payload kept. -/
lemma pre_stay {s p : ScannerState} {a : SurfPos} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (ha : ScannerSurfCorr s a) (hl : p.line = s.line)
    (hz : s.col ≠ 0) : ∃ b, ScannerSurfCorr p b ∧ GStar SSWhite a b ∧
      (s.needIndentCheck = false → L4YAML.Proofs.FlowAdjacency.LastTokenReal s.tokens →
        p.line = s.line ∧ p.needIndentCheck = false ∧
        lastRealToken? p.tokens = lastRealToken? s.tokens ∧
        penultRealToken? p.tokens = penultRealToken? s.tokens) ∧
      (s.needIndentCheck = false → s.simpleKeyAllowed = false →
        p.simpleKey = s.simpleKey ∧ p.tokens = s.tokens ∧ s.offset ≤ p.offset ∧ p.simpleKeyAllowed = false) := by
  obtain ⟨m, w, b, hd, hw, -, hb, hk, -⟩ := preprocess_some_ssl_comments_anyCol s a p c ha hp
  obtain rfl : b = w := hk.resolve_right (by rw [preprocess_some_peek hp]; simp)
  refine ⟨b, hb, ?_⟩
  rcases hd with ⟨hf, -, -⟩ | ⟨rfl, h1, -, h2, -⟩
  case inr => exact ⟨hw, h1, h2⟩
  exfalso
  have h_in := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have key : BreakBetween a b ∨ atEnd b → False := by
    rintro (h | h)
    · exact not_breakBetween_of_line ha hb h_in (by omega) h
    · have := peek_eq_head_of_corr hb
      have he : b.chars = [] := h
      rw [preprocess_some_peek hp, he] at this
      cases this
  rcases hf with h | ⟨-, x, y, hx, hy, hs⟩
  · rcases line_lt_of_crossed ha hb h_in (preprocess_some_peek hp) h hw with h | h
    · omega
    · exact hz h
  · exact key (breakOrEnd_extend_right (gstar_suffix (fun _ _ => sswhite_suffix) hw) (breakOrEnd_extend_right
      (gstar_suffix (fun _ _ => slComment_suffix) hs)
      (breakOrEnd_extend_left (scNbCommentText_suffix hx) (sbComment_breakOrEnd hy))))

/-- `PreLineWhites`, off the stay. -/
lemma preLineWhites : PreLineWhites := fun s p a b c hp ha hb hl hz => by
  obtain ⟨b', hb', hw, -⟩ := pre_stay hp ha hl hz
  rwa [ScannerSurfCorr_unique hb hb']

/-- `NodeColonCheck` for every input: a stale node tail refutes the adjacent-value check. -/
lemma nodeColonCheck (input : String) : NodeColonCheck input := by
  intro s p t path h_ok hp hc h0 hN hl hz
  cases h_ska : p.simpleKeyAllowed with
  | true => rfl
  | false =>
  exfalso
  have hs : s.simpleKeyAllowed = false := by rw [← preLineFlag s p _ hp h0 hl]; exact h_ska
  obtain ⟨a, ha⟩ := corr_of_prefix path
  obtain ⟨b, hb, hw, h1, h2⟩ := pre_stay hp ha hl hz
  obtain ⟨hG, hbi⟩ := content_arm h_ok hp hc h0
  have h_nf : (adOf p).inFlow = false := by
    unfold adOf ScannerState.inFlow
    split <;> simp [preprocess_preserves_flowLevel _ _ _ hp, h0]
  rcases nodeNic input s path h0 hN with h | h | h
  · exact checkAdjacentValue_refutes_stale ⟨h, hs, hN.completedTail.1.1, hN.completedTail.1.2⟩ h_nf h1 h2
      (content_step_parts h_ok hp hG hbi).2
  · exact hz h
  · exact absurd ((h _ ha.chars_from).across_whites hw
      (L4YAML.Proofs.LineOpenGuard.head_of_peek hb (preprocess_some_peek hp)) (by decide))
      (by unfold L4YAML.Proofs.LineOpenGuard.OffLine; decide)

/-- `NodeLineContent` for every input. -/
lemma nodeLineContent (input : String) : NodeLineContent input :=
  nodeLineContent_of_links preLineFlag preLineRearm (nodeColonCheck input) preLineWhites

/-- `NodeLineKeyOn` for every input. -/
lemma nodeLineKeyOn (input : String) : NodeLineKeyOn input :=
  nodeLineKeyOn_of_links (nodeStepKey input) preLineFlag preLineWhites

/-- `PropLineBody` for every input: behind a property on its line the alias is refused, and the property's follower is a separator the content dispatch does not take. -/
lemma propLineBody (input : String) : PropLineBody input := by
  intro r s p t c hS h0 h_ok hp hc ha n1 n2
  have hdp := fun {s p : ScannerState} {c : Char} => L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent s p c
  obtain ⟨hln, htk⟩ := land_of_prop hS h0 ((hdp hp).symm.trans hc.1) hp ha
  obtain ⟨hG, hbi⟩ := content_arm h_ok hp hc h0
  obtain ⟨pr, h, hr0, q, d, hq, hs, hdc⟩ := hS
  have path := pr.step h
  have hpk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hp
  have hc2 : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have hatk : (adOf p).tokens = s.tokens := by rw [← htk]; unfold adOf; split <;> rfl
  have hal : (adOf p).line = s.line := by rw [← hln]; unfold adOf; split <;> rfl
  obtain ⟨v, hv, hvp⟩ := propLast_of_prop hs.2.2 hdc
  have hvl := (propPark_of_prefix path h0 hv hvp).1
  have hlr := L4YAML.Proofs.PropsAdjacent.lastReal_of_back hv (L4YAML.Proofs.StreamAccum.not_placeholder_of_isNodeProperty hvp)
  refine ⟨?_, ?_⟩
  · rintro rfl
    have hg := L4YAML.Proofs.PropsRunLineCoupling.lastTokenIsNodePropertyOnLine_of_last (tokens := (adOf p).tokens) (l := (adOf p).line)
      (by rw [hatk]; exact hlr) hvp (by rw [hal]; exact hvl)
    have hf : (adOf p).inFlow = false := by rw [show (adOf p).inFlow = p.inFlow by unfold adOf; split <;> rfl]; unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
    unfold scanNextToken_dispatchContent at hc2
    simp [lastTokenIsNodeProperty, hg, hf, bind, Except.bind] at hc2
  · intro ho
    obtain ⟨a, hca⟩ := corr_of_prefix path
    obtain ⟨b, hcb⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s a hca p c hp
    have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
    have he : s.peek? = p.peek? := by unfold ScannerState.peek?; rw [hca.end_eq, hcb.end_eq, hin, ho]
    have hn : L4YAML.Proofs.StreamAccum.NextIsSep s := by
      rcases hdc with rfl | rfl
      · exact L4YAML.Proofs.StreamAccum.dispatchContent_anchor_next hs.2.2
      · exact L4YAML.Proofs.StreamAccum.dispatchContent_tag_next hs.2.2
    unfold L4YAML.Proofs.StreamAccum.NextIsSep at hn
    rw [he, hpk] at hn
    rcases hn with hn | ⟨rfl, hn⟩
    · exact dispatchContent_not_sep hn hc2
    · have hx : (adOf p).peekAt? 1 = s.peekAt? 1 := by
        have : (adOf p).peekAt? 1 = p.peekAt? 1 := by unfold adOf; split <;> rfl
        rw [this]; unfold ScannerState.peekAt?; rw [hca.end_eq, hcb.end_eq, hin, ho]
      have hf : (adOf p).inFlow = false := by rw [show (adOf p).inFlow = p.inFlow by unfold adOf; split <;> rfl]; unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
      unfold scanNextToken_dispatchContent at hc2
      simp [bind, Except.bind, pure, Except.pure] at hc2
      rw [hx, hf] at hc2
      cases hk : s.peekAt? 1 with
      | none => rw [hk] at hc2; simp [canStartPlainScalarBool] at hc2
      | some n =>
        rw [hk] at hn hc2
        have hff : s.inFlow = false := by unfold ScannerState.inFlow; rw [h0]; rfl
        simp only [hff, Bool.false_and, Bool.or_false] at hn
        have h1 := hn
        simp only [isBlankBool, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1 <;> simp [canStartPlainScalarBool, h1] at hc2

/-- `SameLineSaved` for every input: the copy at the preprocessed state, carried over the content step. -/
lemma sameLineSaved (input : String) : SameLineSaved input := by
  rintro sc s' s_prep c ⟨h_ok, hf0, path, -⟩ h0 hp hc hta hK - n1 n2 hl ha
  have n3 : c ≠ '|' := fun h => by rw [StreamAccum.dispatchContent_blockScalar_ska (.inl h) hc.2.2] at hta; cases hta
  have n4 : c ≠ '>' := fun h => by rw [StreamAccum.dispatchContent_blockScalar_ska (.inr h) hc.2.2] at hta; cases hta
  have hln : s'.line = s_prep.line := by
    rcases hl with h | rfl
    · exact h
    · exact (PropsRunLineCoupling.dispatchContent_alias_line_nic
        ((adOf_peek _).trans (StreamAccum.preprocess_some_peek hp)) hc.2.2).1.trans (by unfold adOf; split <;> rfl)
  obtain ⟨hG, hb⟩ := content_arm h_ok hp hc hf0
  have hbare := (content_step_parts h_ok hp hG hb).1
  have h := noColon_saved path hf0 h_ok hp hc n3 n4 hln ha hbare hK (fun h hN hl2 hz => by
    subst h
    exact freshNodeArm_of_nodeLineKeyOn (nodeLineKeyOn input) sc s_prep s' path hf0 h_ok hp hc hln ha hbare hK hN hl2 hz)
  have k1 : s'.simpleKey.pos = s_prep.simpleKey.pos :=
    (StreamAccum.dispatchContent_value_key_facts hc.2.2 n1 n2 n3 n4).1.2.2.trans (by split <;> rfl)
  have e1 : s'.implicitValueLine = s_prep.implicitValueLine :=
    (ScannerCorrectness.dispatchContent_preserves_implicitValueLine _ _ _ hc.2.2).trans (adOf_ivl s_prep)
  have e2 : s'.docStartLine = s_prep.docStartLine := by
    rw [ScannerCorrectness.dispatchContent_preserves_docStartLine _ _ _ hc.2.2]; split <;> rfl
  have e3 : s'.indents = s_prep.indents := by
    rw [IndentStackBase.dispatchContent_preserves_indents hc.2.2]; split <;> rfl
  obtain ⟨a, hca⟩ := corr_of_prefix path
  unfold NoColon at h ⊢
  rw [e1, e2, hln, scanNextToken_input hca h_ok, k1, ← TabIndentBridge.preprocess_input hp]
  exact h.imp_right (·.imp_right (·.imp_left (·.of_eq e3 (by rw [k1]))))

/-- **`SideKey` for every input, on the test tree.** Nothing is paid: the dashboard reads the library. -/
lemma sideKey (input : String) : SideKey input :=
  sideKey_all_of_residue (fun i => residue_of_arms (sameLineSaved i) (nodeLineContent i) (propLineBody i)) input

end L4YAML.Proofs.Serialization.TraceOf.KeySide
