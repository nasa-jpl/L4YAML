module

public import Tests.AdversarialInstantiation.KeyDoomSkeleton
public import Tests.AdversarialInstantiation.AheadRestNoColon
public meta import Tests.AdversarialInstantiation.KeyDoomSkeleton
public meta import Tests.AdversarialInstantiation.AheadRestNoColon

@[expose] public section

/-!
# The `key` side by the library's `NoColon`, a candidate: one stated piece, no proof

`AskedNoColon` is `SideKey`'s text with `NoColon` behind the step for its conclusion; the library's
`colonKey_of_noColon` assembles the side from it by build, for every input, with no scan premise.
The rows decide `NoColon` itself; which steps are asked is read on Boolean mirrors (`keydoomsweep`): a search.
By that search the candidate is REFUTED at an accepted input: `&x !t b⏎  c` parses and `NoColon` fails behind its asked step.
`KeyColonResidue` is what is left: the side cut by the reason `ColonKey` holds; `asked_of_premises` ties the rows to it.`nodeStepKey` proves the per-step fact `NodeStepKey` for every input; every other link here is stated and unproved.
-/

namespace Tests.AdversarialInstantiation.PKeyAsked
open L4YAML L4YAML.Scanner L4YAML.Surface Tests.AdversarialInstantiation
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentTransports

/-- The candidate: behind every step the `key` side asks about, one of `NoColon`'s four facts. -/
def AskedNoColon (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false →
    KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c → (PropLast sc → PropOwed sc s_prep s' c) →
    (c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c) →
    NoColon s'

/-- **The assembly**: the candidate gives the `key` side by its `ColonKey` disjunct. -/
lemma sideKey_all_of_askedNoColon (h : ∀ input, AskedNoColon input) : ∀ input, SideKey input :=
  fun input sc s' s_prep c B h0 hp hcs ha h1 h2 h3 =>
    .inr (colonKey_of_noColon ((bundle_of_prefix B.2.2.1).step B.1) h0 (h input sc s' s_prep c B h0 hp hcs ha h1 h2 h3))

/-- A possible saved key's `pos` is a position of the input, its line the breaks before it. Recorded with its rows: no caller, not owed. -/
def KeyPosLine (input : String) : Prop :=
  ∀ s, ScanPrefix input s → s.simpleKey.possible = true →
    ∃ pre rest, s.input.toList = pre ++ rest ∧ listByteSize pre = s.simpleKey.pos.offset ∧
      s.simpleKey.pos.line = lineBreaks pre

/-- A possible saved key is on no later line than the cursor, behind every step of a scan. -/
def KeyLineBehind (input : String) : Prop :=
  ∀ s, ScanPrefix input s → s.simpleKey.possible = true → s.simpleKey.pos.line ≤ s.line

/-- The trial: `KeyLineBehind` from the missing link and the landed `KeysBehindCursor`. -/
lemma keyLineBehind_of_posLine {input : String} (h : KeyPosLine input) : KeyLineBehind input := by
  intro s path hp
  obtain ⟨pre, rest, e, z, hl⟩ := h s path hp
  obtain ⟨sp, hc⟩ := corr_of_prefix path
  obtain ⟨p₂, e₂, z₂⟩ := hc.input_prefix
  have hlt := (bundle_of_prefix path).kbc.1 hp
  have h₂ := (hc.line_col p₂ e₂).2.2.2.1
  rw [e] at e₂
  rcases List.append_eq_append_iff.mp e₂ with ⟨t, rfl, -⟩ | ⟨t, rfl, -⟩
  · rw [hl, h₂]; exact lineBreaks_le_append pre t
  · rw [listByteSize_append] at z; omega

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

/-- The mirror's "the `:` refused" tied to the constant: no `IndicatorStep` takes that `:`. -/
lemma not_indicator_of_refused {t : ScannerState}
    (h : (match scanNextToken_dispatchBlockIndicators (P146.ad (P205.prepS t)) ':' with
      | .ok (some _) => true | _ => false) = false) :
    ∀ p s'', scanNextToken_preprocess t = .ok (some (p, ':')) → ¬ IndicatorStep p s'' ':' := by
  intro p s'' hp hi
  obtain rfl := P205.prepS_eq hp
  unfold P146.ad at h
  rw [hi.2] at h
  cases h

/-- `KeyColonResidue` narrowed to its `?`-pending disjunct: a candidate to test, not the route. -/
def KeyColonPending (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c →
    (PropLast sc → PropOwed sc s_prep s' c) → c ≠ '&' → c ≠ '!' → ¬ NoColon s' →
    ∀ q s'', scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
      ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l

/-- `NoColon` behind each accepted step of a scan, the constant by `decide`. -/
def noColonAt (r : String) : List Bool := Id.run do
  let mut s := scanSeed r
  let mut out : List Bool := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) => out := out ++ [decide (NoColon t)]; s := t
    | _ => fuel := 0
  return out

-- The four separating pairs: the constant separates `:`/`::` and `? : a`/`? ::`, not `a⏎a`/`a a` nor `a`/`a `.
#guard [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::"].map noColonAt ==
  [[true], [false, true], [false], [false], [false], [false], [false, true, true], [false, false, true]]

-- The candidate's refuting row: an accepted input with `NoColon` false behind every step (no `:` is next there).
#guard (L4YAML.TokenParser.parseYaml "&x !t b\n  c").isOk && noColonAt "&x !t b\n  c" == [false, false, false]

/-- `ColonKey`'s first hypothesis false: no `:` is handed next.  Nothing to prove. -/
lemma colonKey_of_not_colon {sp : SurfPos} {s : ScannerState}
    (h : ∀ p, scanNextToken_preprocess s ≠ .ok (some (p, ':'))) : ColonKey sp s :=
  fun p _ hp _ => absurd hp (h p)

/-- `ColonKey`'s second hypothesis false: the dispatcher refuses the `:`.  Nothing to prove. -/
lemma colonKey_of_refused {sp : SurfPos} {s : ScannerState}
    (h : ∀ p s'', scanNextToken_preprocess s = .ok (some (p, ':')) → ¬ IndicatorStep p s'' ':') : ColonKey sp s :=
  fun p s'' hp hi => absurd hi (h p s'' hp)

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

/-- The first candidate for `FreshNodeArm`, REFUTED on the mirror at a refused step (`|⏎ a\\x01b`: a block scalar ends at a
character off the line, the key flag up); `NodeLineKeyOn` is the candidate that stands. -/
def NodeLineKey (input : String) : Prop :=
  ∀ s p c, ScanPrefix input s → s.flowLevel = 0 → scanNextToken_preprocess s = .ok (some (p, c)) →
    NodeLast s → p.line = s.line → s.col ≠ 0 → p.simpleKeyAllowed = false

lemma freshNodeArm_of_nodeLineKey {input : String} (h : NodeLineKey input) : FreshNodeArm input :=
  fun s p _ path h0 _ hp _ _ ha _ _ hN hl hz => by rw [h s p _ path h0 hp hN hl hz] at ha; cases ha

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

/-- The two classes give `SameLineNoColon`, and with the missing link the residue: by build. -/
lemma residue_of_classes {input : String} (hk : KeyPosLine input) (h1 : SameLineSaved input)
    (h2 : SameLineUnsaved input) : KeyColonResidue input :=
  residue_of_links (keyLineBehind_of_posLine hk) fun sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl => by
    cases h : s_prep.simpleKeyAllowed with
    | true => exact h1 sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl h
    | false => exact h2 sc s' s_prep c B h0 hp hcs ha hK hP ha' hb hl h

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

/-- The residue's conclusion where the mirror reads no inherited key's `:` (the three disjuncts, never a frame). -/
lemma residue_of_mirror {t q s'' : ScannerState} (h : P287.keyColonB t = false)
    (hq : scanNextToken_preprocess t = .ok (some (q, ':'))) (hi : IndicatorStep q s'' ':') :
    q.simpleKey.pos.offset = q.offset ∨ q.simpleKey.possible = false ∨
      ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l := by
  have he := P205.prepS_eq hq
  have hpre : P287.preB t ':' = true := by unfold P287.preB; rw [hq]; simp
  simp only [P287.keyColonB, hpre, Bool.true_and, ← he, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
  rcases h with ((h | h) | h) | h
  rotate_left 3
  · have h2 := hi.2
    unfold P146.ad at h
    rw [h2] at h
    cases h
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ?_)
    cases hl : q.explicitKeyLine with
    | none => rw [hl] at h; cases h
    | some l =>
      rw [hl] at h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, bne_eq_false_iff_eq] at h
      exact ⟨l, rfl, h.1, h.2⟩

/-- "Asked", the mirror the sweep reads: no decided refutation of `KeyOwed`, `PropOwed`, `PropRunOwed` at the step. -/
def askedB (s p t : ScannerState) (c : Char) (b : Bool) : Bool :=
  !(P278.clearB s p t c || P285.compactClearB s p t c ||
      (c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && p.simpleKeyAllowed &&
        (t.line != p.line || p.implicitValueLine == some p.line ||
          (match p.indents.back? with | some top => top.isSequence && top.column == (p.col : Int) | none => false)))) &&
    !(P278.propB s && P281.propClearB s p t c) && !((c == '&' || c == '!') && b && P287.propRunClearB s)

/-- **The tie, one direction**: the side's premises at a step of the walk give the mirror; the rows bound the constant. -/
lemma asked_of_premises {input : String} {s p t : ScannerState} {c : Char} {b : Bool} (fp : P287.FlagPath input s b)
    (h0 : s.flowLevel = 0) (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hK : KeyOwed ⟨input.toList, 0⟩ s p t c) (hP : PropLast s → PropOwed s p t c)
    (hR : c = '&' ∨ c = '!' → PropStepClear input s → PropRunOwed s p c) : askedB s p t c b = true := by
  simp only [askedB, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact P278.clear_sound hp h hK
    · exact P285.compactClear_sound hp h hK
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, ha⟩, hl⟩ := h
      refine SavedBody.not_keyOwed ⟨c1, c2, c3, ha, ?_⟩ c4 c5 hK
      rcases hl with (hl | hl) | hl
      · exact .inl hl
      · exact .inr (.inl hl)
      · refine .inr (.inr ?_)
        cases hb : p.indents.back? with
        | none => rw [hb] at hl; cases hl
        | some top =>
          rw [hb] at hl
          simp only [Bool.and_eq_true, beq_iff_eq] at hl
          exact ⟨top, rfl, hl.1, hl.2⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.and_eq_true] at h
    exact P281.propClear_sound h.2 (hP (P278.prop_iff.mpr h.1))
  · refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact P287.propRunClear_sound hp h.2 (hR h.1.1 (P287.propStepClear_of_flag fp h.1.2 h0))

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

/-- The characters of `input` from byte `p`, by fuel: the list `CharsFromOffset` relates to `p`. -/
def charsFrom (input : String) : Nat → Nat → List Char
  | 0, _ => []
  | f + 1, p => if p ≥ input.utf8ByteSize then [] else
      String.Pos.Raw.get input ⟨p⟩ :: charsFrom input f (String.Pos.Raw.next input ⟨p⟩).byteIdx

lemma charsFrom_spec (input : String) : ∀ f p, input.utf8ByteSize ≤ p + f →
    CharsFromOffset input p (charsFrom input f p) := by
  intro f
  induction f with
  | zero => intro p h; exact .at_end p (by omega)
  | succ f ih =>
    intro p h
    unfold charsFrom
    split
    · exact .at_end p (by omega)
    · refine .cons p (by omega) _ _ rfl (ih _ ?_)
      have := Char.utf8Size_pos (String.Pos.Raw.get input ⟨p⟩)
      simp only [String.Pos.Raw.next, String.Pos.Raw.byteIdx_add_char]
      omega

instance (c : Char) : Decidable (L4YAML.Proofs.LineOpenGuard.OffLine c) := by
  unfold L4YAML.Proofs.LineOpenGuard.OffLine; infer_instance

/-- The mirror of `LineStop OffLine` on a list. -/
def restOffB : List Char → Bool
  | [] => true
  | c :: r => if c = ' ' ∨ c = '\t' then restOffB r else decide (L4YAML.Proofs.LineOpenGuard.OffLine c)

lemma restOffB_iff : ∀ l, restOffB l = true ↔ L4YAML.Proofs.LineOpenGuard.LineStop L4YAML.Proofs.LineOpenGuard.OffLine l := by
  intro l
  induction l with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons c r ih =>
    unfold restOffB
    split
    next hw =>
      refine ⟨fun h => .white hw (ih.1 h), fun h => ?_⟩
      cases h with
      | stop _ hnw _ => exact absurd hw hnw
      | white _ t => exact ih.2 t
    next hw =>
      refine ⟨fun h => .stop r hw (of_decide_eq_true h), fun h => ?_⟩
      cases h with
      | stop _ _ hst => exact decide_eq_true hst
      | white hw' _ => exact absurd hw' hw

/-- The mirror of `NodeLast`. -/
def nodeLastB (s : ScannerState) : Bool :=
  match s.tokens.back? with
  | some t => t.val.isNodeBody || (match t.val with | .flowSequenceEnd => true | .flowMappingEnd => true | _ => false)
  | none => false

lemma nodeLastB_iff (s : ScannerState) : nodeLastB s = true ↔ NodeLast s := by
  unfold nodeLastB NodeLast
  cases h : s.tokens.back? with
  | none => simp
  | some t =>
    simp only [Option.some.injEq, exists_eq_left', Bool.or_eq_true]
    refine or_congr Iff.rfl ?_
    cases t.val <;> simp

/-- The mirror of `NodeStepKey`'s body at a state. -/
def nodeStepB (s : ScannerState) : Bool :=
  !(s.flowLevel == 0 && nodeLastB s) || !s.simpleKeyAllowed || s.col == 0 ||
    restOffB (charsFrom s.input (s.input.utf8ByteSize - s.offset) s.offset)

/-- The tie, both ways: the mirror is `NodeStepKey`'s body at the state. -/
lemma nodeStepB_iff (s : ScannerState) : nodeStepB s = true ↔ (s.flowLevel = 0 → NodeLast s →
    s.simpleKeyAllowed = false ∨ s.col = 0 ∨
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s) := by
  have hr : restOffB (charsFrom s.input (s.input.utf8ByteSize - s.offset) s.offset) = true ↔
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s := by
    have hc := charsFrom_spec s.input (s.input.utf8ByteSize - s.offset) s.offset (by omega)
    rw [restOffB_iff]
    exact ⟨fun h l hl => by rw [CharsFromOffset_unique hl hc]; exact h, fun h => h _ hc⟩
  unfold nodeStepB
  rw [← nodeLastB_iff, ← hr]
  cases s.simpleKeyAllowed <;> cases nodeLastB s <;> by_cases h0 : s.flowLevel = 0 <;> by_cases hz : s.col = 0 <;>
    simp [h0, hz]

/-- The mirror of `NodeLineKeyOn`'s body at a state. -/
def nodeLineOnB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, c)) => !(s.flowLevel == 0 && nodeLastB s && p.line == s.line && s.col != 0 &&
      !decide (c = ' ' ∨ c = '\t') && !decide (L4YAML.Proofs.LineOpenGuard.OffLine c)) || !p.simpleKeyAllowed
  | _ => true

/-- The tie, both ways: the mirror is `NodeLineKeyOn`'s body at the state. -/
lemma nodeLineOnB_iff (s : ScannerState) : nodeLineOnB s = true ↔ ∀ p c, s.flowLevel = 0 →
    scanNextToken_preprocess s = .ok (some (p, c)) → NodeLast s → p.line = s.line → s.col ≠ 0 →
    ¬(c = ' ' ∨ c = '\t') → ¬ L4YAML.Proofs.LineOpenGuard.OffLine c → p.simpleKeyAllowed = false := by
  unfold nodeLineOnB
  simp only [← nodeLastB_iff]
  cases h : scanNextToken_preprocess s with
  | error e => simp
  | ok o =>
    cases o with
    | none => simp
    | some pc =>
      obtain ⟨p, c⟩ := pc
      simp only [Except.ok.injEq, Option.some.injEq, Prod.mk.injEq, and_imp]
      constructor
      · rintro hb p' c' h0 rfl rfl hN hl hz hw ho
        simpa [h0, hN, hl, hz, hw, ho] using hb
      · intro hb
        have := hb p c
        by_cases h0 : s.flowLevel = 0 <;> by_cases hN : nodeLastB s = true <;> by_cases hl : p.line = s.line <;>
          by_cases hz : s.col = 0 <;> by_cases hw : (c = ' ' ∨ c = '\t') <;>
          by_cases ho : L4YAML.Proofs.LineOpenGuard.OffLine c <;> simp_all

/-! ## `NodeStepKey` for every input -/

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

/-! ### The links of `NodeLineContent` and `NodeLineKeyOn`: mirrors tied both ways, then the links -/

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

/-- The tie of the content arm's mirror, both ways, at a step outside flow. -/
lemma contentArmB_iff {s p t : ScannerState} {c : Char} (h_ok : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p, c))) (h0 : s.flowLevel = 0) :
    P287.contentArmB s c = true ↔ ContentStep p t c := by
  constructor
  · intro h
    obtain ⟨h1, h2, -⟩ := P287.contentStep_of h h_ok
    rw [hp] at h1
    obtain ⟨rfl, -⟩ : p = P205.prepS s ∧ c = c := by simpa using h1
    exact h2
  · intro hc
    obtain ⟨hG, hb⟩ := content_arm h_ok hp hc h0
    obtain rfl := P205.prepS_eq hp
    have hnb := hc.2.1
    have hd := hc.1
    unfold scanNextToken at h_ok
    simp only [bind, Except.bind, pure, Except.pure] at h_ok
    rw [hp] at h_ok
    simp only at h_ok
    split at h_ok
    · simp at h_ok
    rename_i u1 h1
    split at h_ok
    · simp at h_ok
    rename_i u2 h2
    rw [hG.1] at h_ok
    simp only at h_ok
    split at h_ok
    · simp at h_ok
    rename_i u3 h3
    split at h_ok
    · simp at h_ok
    rename_i u4 h4
    rw [hG.2] at h_ok
    simp only at h_ok
    rw [hb] at h_ok
    simp only at h_ok
    split at h_ok
    · simp at h_ok
    rename_i u5 h5
    have h5' : scanNextToken_checkAdjacentValue (adOf (P205.prepS s)) c = .ok u5 := h5
    have hnb' : (adOf (P205.prepS s)).col = 0 → atDocumentBoundary (adOf (P205.prepS s)) = false := hnb
    have e : P146.ad (P205.prepS s) = adOf (P205.prepS s) := rfl
    simp only [P287.contentArmB, P287.gatesB, P287.preB, e, hp, h1, h2, h3, h4, h5', hG.1, hG.2, hb, hd, P287.okU,
      P287.okN, Bool.and_true, beq_self_eq_true, Bool.not_false, Bool.true_and, Bool.or_eq_true, bne_iff_ne, ne_eq,
      Bool.not_eq_true']
    by_cases hz : (adOf (P205.prepS s)).col = 0
    · exact .inr (hnb' hz)
    · exact .inl hz

/-- The mirror of `NodeLineContent`'s body at a state. -/
def nodeLineContentB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s, scanNextToken s with
  | .ok (some (p, c)), .ok (some _) =>
      !(s.flowLevel == 0 && P287.contentArmB s c && nodeLastB s) || p.simpleKeyAllowed
  | _, _ => true

/-- The tie, both ways: the mirror is `NodeLineContent`'s body at the state. -/
lemma nodeLineContentB_iff (s : ScannerState) : nodeLineContentB s = true ↔ ∀ p t c, s.flowLevel = 0 →
    scanNextToken s = .ok (some t) → scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c →
    NodeLast s → p.simpleKeyAllowed = true := by
  unfold nodeLineContentB
  constructor
  · intro hb p t c h0 h_ok hp hc hN
    rw [hp, h_ok] at hb
    simpa [h0, (contentArmB_iff h_ok hp h0).2 hc, (nodeLastB_iff s).2 hN] using hb
  · intro h
    split
    · rename_i p c t hp h_ok
      by_cases h0 : s.flowLevel = 0
      · by_cases ha : P287.contentArmB s c = true
        · by_cases hN : nodeLastB s = true
          · simp [h p t c h0 h_ok hp ((contentArmB_iff h_ok hp h0).1 ha) ((nodeLastB_iff s).1 hN)]
          · simp [hN]
        · simp [ha]
      · simp [h0]
    · rfl

/-- The mirror of `PropLineBody`'s body at a state. -/
def propLineBodyB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s, scanNextToken s with
  | .ok (some (p, c)), .ok (some _) =>
      !(s.flowLevel == 0 && P287.contentArmB s c && P278.propB s && !p.simpleKeyAllowed && c != '&' && c != '!') ||
        (c != '*' && p.offset != s.offset)
  | _, _ => true

/-- The tie, both ways: the mirror is `PropLineBody`'s body at the state, `PropLast` for the property's step. -/
lemma propLineBodyB_iff (s : ScannerState) : propLineBodyB s = true ↔ ∀ p t c, s.flowLevel = 0 →
    scanNextToken s = .ok (some t) → scanNextToken_preprocess s = .ok (some (p, c)) → ContentStep p t c →
    PropLast s → p.simpleKeyAllowed = false → c ≠ '&' → c ≠ '!' → c ≠ '*' ∧ p.offset ≠ s.offset := by
  unfold propLineBodyB
  constructor
  · intro hb p t c h0 h_ok hp hc hP hs ha hb'
    rw [hp, h_ok] at hb
    simpa [h0, (contentArmB_iff h_ok hp h0).2 hc, P278.prop_iff.1 hP, hs, ha, hb'] using hb
  · intro h
    split
    · rename_i p c t hp h_ok
      by_cases h0 : s.flowLevel = 0
      · by_cases ha : P287.contentArmB s c = true
        · by_cases hP : P278.propB s = true
          · cases hs : p.simpleKeyAllowed with
            | true => simp
            | false =>
              by_cases h1 : c = '&'
              · simp [h1]
              by_cases h2 : c = '!'
              · simp [h2]
              have := h p t c h0 h_ok hp ((contentArmB_iff h_ok hp h0).1 ha) (P278.prop_iff.2 hP) hs h1 h2
              simp [this.1, this.2]
          · simp [hP]
        · simp [ha]
      · simp [h0]
    · rfl

/-- `NodeLineContent` is its mirror at every state of the scan. -/
lemma nodeLineContent_iff_rows (input : String) :
    NodeLineContent input ↔ ∀ s, ScanPrefix input s → nodeLineContentB s = true :=
  ⟨fun h s path => (nodeLineContentB_iff s).2 fun p t c h0 h_ok hp hc hN => h s p t c path h0 h_ok hp hc hN,
    fun h s p t c path h0 h_ok hp hc hN => (nodeLineContentB_iff s).1 (h s path) p t c h0 h_ok hp hc hN⟩

/-- `PropLineBody` is its mirror at every state of the scan: behind a content step a property's step is `PropLast`. -/
lemma propLineBody_iff_rows (input : String) :
    PropLineBody input ↔ ∀ s, ScanPrefix input s → propLineBodyB s = true := by
  constructor
  · intro h s path
    refine (propLineBodyB_iff s).2 fun p t c h0 h_ok hp hc hP hs ha hb => ?_
    have hd := (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1
    rcases stand path h0 hd with ⟨hN, -⟩ | ⟨r, hr⟩ | ⟨hn, -⟩
    · exact absurd hP hN.not_propLast
    · exact h r s p t c hr h0 h_ok hp hc hs ha hb
    · exact absurd hP hn
  · intro h r s p t c hr h0 h_ok hp hc hs ha hb
    obtain ⟨pr, hstep, -, q, d, -, hqc, hd⟩ := hr
    exact (propLineBodyB_iff s).1 (h s (.step pr hstep)) p t c h0 h_ok hp hc (propLast_of_prop hqc.2.2 hd) hs ha hb

/-- Behind a finished node outside flow the indent check is spent, or the cursor is at a line start, or the rest is off the line. -/
def NodeNic (input : String) : Prop :=
  ∀ s, ScanPrefix input s → s.flowLevel = 0 → NodeLast s →
    s.needIndentCheck = false ∨ s.col = 0 ∨
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s

/-- The mirror of `NodeNic`'s body at a state. -/
def nodeNicB (s : ScannerState) : Bool :=
  !(s.flowLevel == 0 && nodeLastB s) || !s.needIndentCheck || s.col == 0 ||
    restOffB (charsFrom s.input (s.input.utf8ByteSize - s.offset) s.offset)

/-- The tie, both ways: the mirror is `NodeNic`'s body at the state. -/
lemma nodeNicB_iff (s : ScannerState) : nodeNicB s = true ↔ (s.flowLevel = 0 → NodeLast s →
    s.needIndentCheck = false ∨ s.col = 0 ∨
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s) := by
  have hr : restOffB (charsFrom s.input (s.input.utf8ByteSize - s.offset) s.offset) = true ↔
      L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s := by
    have hc := charsFrom_spec s.input (s.input.utf8ByteSize - s.offset) s.offset (by omega)
    rw [restOffB_iff]
    exact ⟨fun h l hl => by rw [CharsFromOffset_unique hl hc]; exact h, fun h => h _ hc⟩
  unfold nodeNicB
  rw [← nodeLastB_iff, ← hr]
  cases s.needIndentCheck <;> cases nodeLastB s <;> by_cases h0 : s.flowLevel = 0 <;> by_cases hz : s.col = 0 <;>
    simp [h0, hz]

/-! ### The links proved -/

section
open L4YAML.Proofs.StreamAccum L4YAML.Proofs L4YAML.CharPredicates L4YAML.Proofs.SurfaceSpan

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

end

/-- `NodeLineContent` for every input. -/
lemma nodeLineContent (input : String) : NodeLineContent input :=
  nodeLineContent_of_links preLineFlag preLineRearm (nodeColonCheck input) preLineWhites

/-- `NodeLineKeyOn` for every input. -/
lemma nodeLineKeyOn (input : String) : NodeLineKeyOn input :=
  nodeLineKeyOn_of_links (nodeStepKey input) preLineFlag preLineWhites

/-- `SameLineSaved`'s mirror at a state. It asks at MORE steps than the constant: `askedB` only excludes the decided
refutations of `KeyOwed` and `PropOwed`, and the step's `Depth0`, `TFrames0`, `PropColonKey` are not read. -/
def sameLineSavedB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s, scanNextToken s with
  | .ok (some (p, c)), .ok (some t) =>
      !(s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !t.simpleKeyAllowed && askedB s p t c false &&
        c != '&' && c != '!' && (t.line == p.line || c == '*') && p.simpleKeyAllowed) || decide (NoColon t)
  | _, _ => true

/-- The tie, the mirror's way: where the mirror asks, it is `NoColon` at the stepped state, both ways. -/
lemma sameLineSavedB_iff {s p t : ScannerState} {c : Char} (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (h_ok : scanNextToken s = .ok (some t)) (h0 : s.flowLevel = 0) (h0' : t.flowLevel = 0) (hc : ContentStep p t c)
    (ha : t.simpleKeyAllowed = false) (hq : askedB s p t c false = true) (n1 : c ≠ '&') (n2 : c ≠ '!')
    (hl : t.line = p.line ∨ c = '*') (hs : p.simpleKeyAllowed = true) : sameLineSavedB s = true ↔ NoColon t := by
  unfold sameLineSavedB
  rw [hp, h_ok]
  simp only [h0, h0', (contentArmB_iff h_ok hp h0).2 hc, ha, hq, hs]
  rcases hl with hl | hl <;> simp [n1, n2, hl]

/-- The tie, the constant's way: the mirror at every state of the scan gives `SameLineSaved`. The converse does not
hold as stated: `KeyOwed` is not decided, the mirror asks wherever it is not refuted. -/
lemma sameLineSaved_of_rows {input : String} (h : ∀ s, ScanPrefix input s → sameLineSavedB s = true) :
    SameLineSaved input := by
  rintro sc s' s_prep c ⟨h_ok, hf0, path, -⟩ h0 hp hc hta hK hP n1 n2 hl ha
  obtain ⟨b, fp⟩ := P287.flagPath_of_prefix path
  have hq := asked_of_premises (b := b) fp hf0 hp hK hP (fun h => (h.elim n1 n2).elim)
  have hq' : askedB sc s_prep s' c false = true := by
    simpa [askedB, n1, n2] using hq
  exact (sameLineSavedB_iff hp h_ok hf0 h0 hc hta hq' n1 n2 hl ha).1 (h sc path)

open L4YAML.Proofs.StreamAccum L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.DirectiveReplay
open L4YAML.Proofs L4YAML.CharPredicates
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- A COPY of the library's `noColon_saved` at a content character that is no property and no block scalar, on its line: its one new arm, a `:` behind a node on its line, is `FreshNodeArm`. Owed back to the library by the item that moves this chain. -/
lemma noColon_saved_content {input : String} {s p t : ScannerState} {c : Char} (path : ScanPrefix input s)
    (h0 : s.flowLevel = 0) (h_ok : scanNextToken s = .ok (some t)) (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hc : ContentStep p t c) (n1 : c ≠ '&') (n2 : c ≠ '!') (n3 : c ≠ '|') (n4 : c ≠ '>') (hln : t.line = p.line) (ha : p.simpleKeyAllowed = true)
    (hbare : scanNextToken_checkBareDocument p = .ok ()) (hK : KeyOwed ⟨input.toList, 0⟩ s p t c) :
    NoColon p := by
  have hB := bundle_of_prefix path
  have hf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have hd := (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp).symm.trans hc.1
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hp hB.base
  have hm := L4YAML.Proofs.IndentStackMono.preprocess_mono hp hB.mono
  have hle := (L4YAML.Proofs.ColFloor.preprocess_colfloor hp hB.cf hB.base).floor
    (L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ hp hf)
  have hko := preprocess_saved_key_offset_post ha hf hp
  have hkc := (preprocess_saved_key_post ha hf hp).2.2
  have hst := stand path h0 hd
  have tab : ∀ {a b}, ScannerSurfCorr p b → GStar SSWhite a b → a.chars <:+ p.input.toList →
      (∀ ws, a.chars = ws ++ b.chars → '\t' ∈ ws) → NoColon p := fun h₂ hw hs ht =>
    .inr (.inr (.inr (by rw [hko]; exact tabLoop_of_whites h₂ hw hs ht)))
  -- a landing on the top level's column
  have lev : (p.col : Int) ≤ p.currentIndent →
      NoColon p ∨ (∃ ks, levelsOf p = FrameLevel.map p.col :: ks) ∨ SeqTop p := fun hl => by
    have hsz : 1 < p.indents.size := Classical.byContradiction fun h => by
      have := hb.currentIndent_of_size_le_one (by omega); omega
    have hbk : p.indents.back? = some p.indents[p.indents.size - 1] := by
      rw [Array.back?_eq_getElem?, Array.getElem?_eq_getElem]
    have he := L4YAML.Proofs.IndentStackMono.currentIndent_eq_last (s := p) (by omega)
    obtain ⟨ks, hk⟩ := levelsOf_top hsz hbk
    generalize p.indents[p.indents.size - 1] = e at hbk he hk
    have hec : e.column = (p.col : Int) := by omega
    cases hq : e.isSequence with
    | true => exact .inl (.inr (.inr (.inl (by unfold StreamAccum.SeqTopKey; rw [hbk]; simp [hq, hec, hkc]))))
    | false =>
      unfold frameOf at hk
      split at hk
      · exact .inr (.inr ⟨ks, by rw [hk]; simp [FrameLevel.ofEntry, hq, hec]⟩)
      · exact .inr (.inl ⟨ks, by rw [hk]; simp [FrameLevel.ofEntry, hq, hec]⟩)
  -- white space from the park
  have run : KeyWhiteRun s p → (CompactGuard s p ∨ (p.col : Int) ≤ p.currentIndent) → NoColon p := by
    rintro ⟨a, b, l, h₁, h₂, hwh, ⟨rfl, hz⟩ | ⟨-, hsf, sa, sb, w1, ht, hh, w2⟩⟩ hg
    rotate_left
    · refine tab h₂ hwh (hsf.trans ?_) fun ws hws => ?_
      · obtain ⟨pre, h, -⟩ := h₁.input_prefix
        exact ⟨pre, by rw [hin, h]⟩
      · obtain ⟨u1, e1, -, -⟩ := whites_bytes w1
        obtain ⟨u2, e2, -, -⟩ := whites_bytes w2
        have e3 : sa.chars = '\t' :: sb.chars := by
          cases ht with
          | space => simp at hh
          | tab => rfl
        obtain rfl : ws = u1 ++ '\t' :: u2 := List.append_cancel_right (bs := b.chars) (by rw [← hws, e1, e3, e2]; simp)
        simp
    have hl := line_of_whites h₁ h₂ hin hwh
    have hpk := StreamAccum.preprocess_some_peek hp
    have hhd := LineOpenGuard.head_of_peek h₂ hpk
    have hcg := preprocess_col_ge_of_line_eq hp hl
    rcases hst with ⟨hN, -⟩ | ⟨r, pr, -, hr0, q, d, hq, hs, hdc⟩ | ⟨-, -, ⟨h1, h2, h⟩ | ⟨-, h⟩ | ⟨-, h⟩⟩
    · obtain ⟨hw', h'⟩ := LineOpenGuard.dispatchContent_ok_charFacts hc.2.2
      have := h' (((nodeRest_of_prefix path h0 hN h₁).resolve_left hz).across_whites hwh hhd hw')
      subst this
      exact PKeyAsked.freshNodeArm_of_nodeLineKeyOn (PKeyAsked.nodeLineKeyOn input) s p t path h0 h_ok hp hc hln ha hbare hK hN hl
        (by rw [← h₁.col_eq]; exact hz)
    · obtain ⟨k1, k2, -, k4⟩ := prop_step hr0 hq hs hdc
      have k5 := (preprocess_of_line_eq hp hl).2 k4
      obtain ⟨m1, m2, m3⟩ := preprocess_saved_key_post ha hf hp
      have k6 := LineOpenGuard.dispatchContent_props_col_lt hdc
        ((adOf_peek q).trans (StreamAccum.preprocess_some_peek hq)) hs.2.2
      have k7 : (adOf q).col = q.col := by unfold adOf; split <;> rfl
      have k8 := (ColFloor.preprocess_colfloor hq (bundle_of_prefix pr).cf (base_of_prefix pr)).key
      rw [← k1, ← k5] at k8
      rcases k8 m1 with h | h <;> omega
    · have hn : ¬ (p.col : Int) ≤ p.currentIndent := fun h => by
        have := PreprocessIndentStable.currentIndent_of_indents_eq ((preprocess_of_line_eq hp hl).1 (by omega)); omega
      rcases h with h | ⟨hE, had⟩
      · exact .inl (by rw [StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp, h, hl])
      · rcases hg.resolve_right hn had hE (fun ⟨_, h⟩ => hn (by have := levelsOf_head_width hb hm h; simp at this; omega)) with h | h
        · omega
        · obtain ⟨pre, ws, rest, hi, hb1, hb2, htb⟩ := h
          obtain ⟨q1, e1, o1⟩ := h₁.input_prefix
          obtain ⟨q2, e2, o2⟩ := h₂.input_prefix
          refine tab h₂ hwh ⟨q1, by rw [hin, e1]⟩ fun v hv => ?_
          obtain rfl := CursorReplay.prefix_unique ((List.append_assoc ..).symm.trans (hi.symm.trans e1)) (hb1.trans o1.symm)
          have e3 := CursorReplay.prefix_unique (hi.symm.trans ((congrArg String.toList hin.symm).trans e2)) (hb2.trans o2.symm)
          obtain rfl : ws = v := List.append_cancel_left (as := pre) (List.append_cancel_right (bs := b.chars) (by
            rw [e3, ← e2, hin, e1, hv, List.append_assoc]))
          exact htb
    · exact .inr (.inl (by rw [StreamAccum.preprocess_preserves_docStartLine _ _ _ hp, h, hl]))
    · exact (((h _ h₁).resolve_left hz).no_content_across_whites hwh hhd (LineOpenGuard.dispatchContent_ok_charFacts hc.2.2).1
        (ColFloor.preprocess_not_break hp) (contentStep_ne_hash hc)).elim
  -- behind a node, a level's column
  have node : NodeLast s → (p.col : Int) ≤ p.currentIndent := fun hN => by
    cases hx : p.indents.any fun e => e.column == (p.col : Int) with
    | true =>
      obtain ⟨i, hi, h⟩ := Array.any_eq_true.mp hx
      have := hm.le_currentIndent _ (Array.getElem_mem hi)
      simp at h; omega
    | false => exact (StreamAccum.bareDocument_refutes_landing hbare hp
        (StreamAccum.notBoundary_of_col0 hc.not_boundary) hf ha hB.base hx hN.completedTail.1).elim
  have top : ∀ {l ks}, levelsOf p = l :: ks → l.width = p.col → (p.col : Int) ≤ p.currentIndent := fun h h' => by
    have := levelsOf_head_width hb hm h; omega

  rcases hK with h | h | ⟨-, h | ⟨-, ⟨⟨_, h⟩, hw⟩ | ⟨hnm, hns, h⟩ | ⟨⟨_, h⟩, hw⟩⟩⟩
  · exact absurd h n3
  · exact absurd h n4
  · exact absurd hln h
  · exact run hw (.inr (top h rfl))
  · have lev' := fun h => (lev h).resolve_right (fun h => h.elim hnm hns)
    rcases h with (⟨_, _, _, _, _, _, hN | hS⟩ | ⟨a, hca, hz, had⟩ | ⟨hw, hg⟩ | ⟨-, -, h⟩) | h
    · exact lev' (node hN)
    · have := dangling_check_of_step h_ok hp
      unfold scanNextToken_checkDanglingNode at this
      rw [ha] at this
      cases hx : danglingNodePos? s with
      | none => exact absurd hx hS.2.1
      | some _ => rw [hx] at this; cases this
    · rcases hst with ⟨hN, -⟩ | ⟨r, -, -, hr0, q, d, hq, hs, hdc⟩ | ⟨-, -, h | h | h⟩
      · exact lev' (node hN)
      · have := L4YAML.Proofs.LineOpenGuard.dispatchContent_props_col_lt hdc
          ((adOf_peek q).trans (L4YAML.Proofs.StreamAccum.preprocess_some_peek hq)) hs.2.2
        rw [← hca.col_eq, hz] at this; omega
      · rw [← hca.col_eq] at h; omega
      · rw [← hca.col_eq] at h; omega
      · rw [had] at h; cases h.1
    · exact run hw (.inl hg)
    · exact absurd h hnm
    · exact lev' h
  · exact run hw (.inr (top h rfl))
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
  have h := noColon_saved_content path hf0 h_ok hp hc n1 n2 n3 n4 hln ha (content_step_parts h_ok hp hG hb).1 hK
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

/-- The library lemmas whose call-site `native_decide` axioms `sideKey` inherits. -/
def sideKeyNative : List Lean.Name := [``L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ,
  ``L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline, ``L4YAML.Proofs.ScannerPlainContent.getLast_append_space,
  ``L4YAML.Proofs.ScannerPlainContent.head_space, ``L4YAML.Proofs.ScannerPlainContent.noColonSpaceProp_space,
  ``L4YAML.Proofs.ScannerPlainContent.noFlowIndicatorsProp_space, ``L4YAML.Proofs.ScannerPlainContent.noSpaceHashProp_space,
  ``L4YAML.Proofs.ScannerPlainScalar.canStart_not_linebreak, ``L4YAML.Proofs.ScannerPlainScalar.canStart_not_whitespace,
  ``L4YAML.Proofs.ScannerProofs.isFlowIndicator_implies_isIndicator]
run_cmd Lean.Elab.Command.liftCoreM do
  for n in [``propLineBody, ``noColon_saved_content, ``sameLineSaved, ``sideKey] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a || sideKeyNative.any (fun n => ((toString a).splitOn (toString n ++ "._native.native_decide")).length > 1) do
        throwError "{n} depends on {a}"

end Tests.AdversarialInstantiation.PKeyAsked
