/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedStepFacts
public import L4YAML.Proofs.Scanner.DirectiveReplay
public import L4YAML.Proofs.Coupling.ScannerCoupling

/-!
# Four bridges between the cursor's reading of a state and the scanner's (item 909)

Item 906 left three readings swept and not proved; the restated `cursor_alias` needs a fourth.  Along
`ScanPrefix`:

* `topWidth_eq`: the top level's width is `currentIndent`;
* `park_last`: a state with no property in front that is parked behind `:`, `-` or `?` has that token last;
* `surf_preprocess`: the state a step preprocesses to at a `*` stands where the separations in front of the
  cursor end, so `alias_levels` and `alias_key_saved` speak of `(skipSep (surf i s)).col`;
* `doc_levels`: no level is open at a state with no property in front that is parked at the stream's start,
  a `---`, a `...` or a directive (`cursor_alias`'s `hD`), off `levels_at_doc` on the token array.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedStepFacts
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix levelsOf adOf frameOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs StepFacts
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.DirectiveReplay (allowRun allowStep dpRun dpStep)
open L4YAML.Proofs.DirectiveRuns (vals toks isDirTok)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf

/-- **The first bridge**: the top level's width is the scanner's `currentIndent`. -/
lemma topWidth_eq {i : String} {s : ScannerState} (path : ScanPrefix i s) :
    topWidth s = s.currentIndent.toNat := by
  have hk := (L4YAML.Proofs.IndentReplay.indentReplay_of_prefix path).1.1
  unfold topWidth levelsOf ScannerState.currentIndent
  rw [← Array.getLast?_toList]
  rcases List.eq_nil_or_concat (s.indents.toList.drop 1) with h | ⟨l, e, h⟩
  · rw [h]
    rcases hl : s.indents.toList with _ | ⟨a, r⟩
    · simp
    · rw [hl] at h hk; simp at h hk; subst h; simp [hk.1]
  · have hl : s.indents.toList.getLast? = some e := by
      have := congrArg List.getLast? h
      rw [List.getLast?_drop] at this
      split at this <;> simp_all
    rw [h, hl]
    simp only [List.concat_eq_append, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.flatMap_cons]
    unfold frameOf; split <;> simp [FrameLevel.ofEntry]

/-- The token a park of an indicator names. -/
def parkTok : Park → Option YamlToken
  | .value => some .value | .blockEntry => some .blockEntry | .key => some .key | _ => none

/-- Where a directive may stand, the last token that is no key's slot is no block indicator. -/
lemma allow_real (b : Bool) : ∀ (R : List PT), allowRun b (R.reverse.map (·.val)) = true →
    ∀ t ∈ (R.filter (·.val != .placeholder)).head?, blockInd t.val = false
  | [], _ => by simp
  | x :: R, h => by
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, allowRun, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at h
    by_cases hx : x.val = .placeholder
    · rw [hx] at h
      simpa [List.filter_cons, hx] using allow_real b R h
    · intro t ht
      simp only [List.filter_cons, bne_iff_ne, ne_eq, hx, not_false_eq_true, ↓reduceIte, List.head?_cons,
        Option.mem_def, Option.some.injEq] at ht
      subst ht
      cases hv : x.val <;> simp_all [allowStep, blockInd]

/-- **The second bridge**: with no property in front, a park of `:`, `-` or `?` is the last token. -/
lemma park_last {i : String} {s : ScannerState} (path : ScanPrefix i s) (hp : propsOf s = []) {k : Park}
    {t : YamlToken} (hk : parkTok k = some t) (h : parkOf s = k) :
    ∃ L₀ v, s.tokens.toList = L₀ ++ [v] ∧ v.val = t := by
  have hdp := L4YAML.Proofs.DirectiveReplay.dpReplay_of_prefix path
  have hal := L4YAML.Proofs.DirectiveReplay.allowReplay_of_prefix path
  have had := (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.dirInv_of_prefix path).2.dpAD
  -- the park names the first token from the back that is no slot
  have named : ∀ x ∈ ((s.tokens.toList.reverse.dropWhile fun t => t.val.isNodeProperty ||
      (t.val == .placeholder && !(propsOf s).isEmpty)).filter (·.val != .placeholder)).head?, x.val = t := by
    intro x hx
    have no : ∀ (c : Prop) [Decidable c], parkTok (if c then Park.directive else Park.other) = some t → False := by
      intro c _ h; split at h <;> cases h
    have go : ∀ (c : Prop) [Decidable c] (q : Park), parkTok (if c then Park.directive else q) = some t →
        parkTok q = some t := by
      intro c _ q h; split at h
      · cases h
      · exact h
    subst h
    unfold parkOf at hk
    simp only [Option.mem_def] at hx
    simp only [hx, Option.map_some, Option.getD_some] at hk
    cases hv : x.val <;> simp only [hv, isDirective, finished] at hk <;> (try split at hk) <;>
      first
        | contradiction
        | exact absurd trivial ‹_›
        | exact (no _ hk).elim
        | (have hk' := go _ _ hk
           first | (rw [hv]; simpa [parkTok] using hk') | (cases hk'; try rfl))
  rcases List.eq_nil_or_concat s.tokens.toList with h0 | ⟨L₀, v, h0⟩
  · subst h; unfold parkOf at hk; simp [h0, parkTok] at hk
  refine ⟨L₀, v, by simpa using h0, ?_⟩
  have hrev : s.tokens.toList.reverse = v :: L₀.reverse := by rw [h0]; simp
  have hnp : v.val.isNodeProperty = false := by
    cases hc : v.val.isNodeProperty with
    | false => rfl
    | true => unfold propsOf at hp; rw [hrev, List.takeWhile_cons] at hp; simp [hc] at hp
  by_cases hph : v.val = .placeholder
  · exfalso
    have hd : s.directivesPresent = true := by
      rw [hdp]; simp [dpRun, vals, toks, h0, List.foldl_append, hph, dpStep]
    have ha := had hd
    rw [hal] at ha
    have hb := allow_real false s.tokens.toList.reverse (by simpa [vals, toks] using ha)
    rw [hrev] at named
    simp only [hp, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.or_false, List.dropWhile_cons, hnp,
      Bool.false_eq_true, ↓reduceIte] at named
    rw [hrev] at hb
    cases hh : ((v :: L₀.reverse).filter (·.val != .placeholder)).head? with
    | none =>
      subst h; unfold parkOf at hk
      simp [hrev, hp, hnp, hh, parkTok] at hk
    | some x =>
      have h1 := named x hh
      have h2 := hb x hh
      rw [h1] at h2
      cases k <;> simp [parkTok] at hk <;> subst hk <;> simp [blockInd] at h2
  · exact named v (by
      rw [hrev]
      simp [hp, hnp, hph])

/-- `consumeNewline_corr`, with the break it reads. -/
lemma consumeNewline_break {sc : ScannerState} {sp : SurfPos} {c : Char} (hcorr : ScannerSurfCorr sc sp)
    (hpeek : sc.peek? = some c) (hlb : isLineBreakBool c = true) :
    ∃ sp', SBBreak sp sp' ∧ ScannerSurfCorr (consumeNewline sc) sp' := by
  have hmore := peek_some_hasMore sc c hpeek
  obtain ⟨rest, hchars⟩ := peek_some_chars sc sp c hcorr hpeek
  have hcol := hcorr.col_eq
  have hsp_eq : sp = ⟨c :: rest, sc.col⟩ := by
    cases sp with | mk cs cl => simp only [] at hchars hcol; subst hchars; subst hcol; rfl
  subst hsp_eq
  simp [isLineBreakBool, isLineFeedBool, isCarriageReturnBool, Bool.or_eq_true, beq_iff_eq] at hlb
  unfold consumeNewline
  rcases hlb with rfl | rfl
  · simp only [hpeek]
    exact ⟨⟨rest, 0⟩, .lf _ _, corr_of_needIndentCheck_update true (advance_newline_corr sc rest hcorr hmore)⟩
  · simp only [hpeek]
    have hpk := advance_peek_of_corr sc '\r' rest sc.col hcorr hmore
    split
    · rename_i hpeek2
      rw [hpeek2] at hpk
      obtain ⟨rest2, rfl⟩ : ∃ rest2, rest = '\n' :: rest2 := by
        cases rest with
        | nil => simp at hpk
        | cons d r => exact ⟨r, by simp at hpk; rw [hpk]⟩
      exact ⟨⟨rest2, 0⟩, .crLf _ _, corr_of_needIndentCheck_update true (advance_crlf_corr sc rest2 hcorr hmore)⟩
    · rename_i hpeek2
      exact ⟨⟨rest, 0⟩, .cr _ _,
        corr_of_needIndentCheck_update true (advance_cr_corr sc rest hcorr hmore (by rw [← hpk]; exact hpeek2))⟩

/-- `skipToContentLoop_ok_corr`, with what it skipped: separations, unless it ends at the input's end. -/
lemma skipToContentLoop_skip (sc : ScannerState) (sp : SurfPos) (fuel : Nat) (s_result : ScannerState)
    (hcorr : ScannerSurfCorr sc sp) (hfuel : fuel ≥ sc.inputEnd - sc.offset + 1)
    (hok : skipToContentLoop sc fuel = .ok s_result) :
    ∃ sp', ScannerSurfCorr s_result sp' ∧ (skipSep sp' = skipSep sp ∨ s_result.peek? = none ∨ s_result.peek? = some '#') := by
  induction fuel generalizing sc sp s_result with
  | zero => omega
  | succ fuel' ih =>
    unfold skipToContentLoop at hok
    dsimp only [] at hok
    split at hok
    · simp at hok
    · rename_i s1 hok_ws
      obtain ⟨sp1, hw, hcorr1⟩ := skipToContentWs_ok_corr sc sp s1 hcorr hok_ws
      obtain ⟨sp2, hc, hcorr2, -⟩ := skipToContentComment_corr s1 sp1 hcorr1
      have hw' := gstar_sswhite_skip hw
      split at hok
      · rename_i c hpeek2
        split at hok
        · rename_i hlb
          obtain ⟨sp3, hbr, hcorr3⟩ := consumeNewline_break hcorr2 hpeek2 hlb
          have h3 : skipSep sp3 = skipSep sp := (optText_comment_skip hc (.break _ _ hbr)).symm.trans hw'.symm
          have ⟨h_ws_off, h_ws_end⟩ := skipToContentWs_offset_mono sc s1 hok_ws
          have ⟨h_sc_off, h_sc_end⟩ := skipToContentComment_offset_mono s1
          have ⟨h_cn_off, h_cn_end⟩ := consumeNewline_offset_advance (skipToContentComment s1) c hpeek2 hlb
          have h_cn_inputEnd : (consumeNewline (skipToContentComment s1)).inputEnd = sc.inputEnd := by
            rw [h_cn_end, h_sc_end, h_ws_end]
          have hscc_more := peek_some_hasMore (skipToContentComment s1) c hpeek2
          have hscc_end_eq : (skipToContentComment s1).inputEnd = sc.inputEnd := by rw [h_sc_end, h_ws_end]
          rw [hscc_end_eq] at hscc_more
          have hfuel' : fuel' ≥ (consumeNewline (skipToContentComment s1)).inputEnd -
              (consumeNewline (skipToContentComment s1)).offset + 1 := by rw [h_cn_inputEnd]; omega
          split at hok
          · obtain ⟨q, hq, h⟩ := ih _ sp3 s_result (corr_of_simpleKeyAllowed_update true hcorr3) hfuel' hok
            exact ⟨q, hq, h.imp_left (·.trans h3)⟩
          · obtain ⟨q, hq, h⟩ := ih _ sp3 s_result hcorr3 hfuel' hok
            exact ⟨q, hq, h.imp_left (·.trans h3)⟩
        · have hinj := Except.ok.inj hok; subst hinj
          refine ⟨sp2, hcorr2, ?_⟩
          rcases L4YAML.Proofs.ColFloor.skipToContentComment_peek s1 with hp | ⟨-, hn | ⟨d, hd, hdb⟩⟩
          · cases hc with
            | none => exact .inl hw'.symm
            | some _ h =>
              obtain ⟨r, hr⟩ := peek_some_chars s1 sp1 c hcorr1 (hp ▸ hpeek2)
              cases h; cases hr; exact .inr (.inr hpeek2)
          · rw [hn] at hpeek2; cases hpeek2
          · rw [hd] at hpeek2; cases hpeek2; rename_i hnb; exact absurd hdb hnb
      · have hinj := Except.ok.inj hok; subst hinj
        exact ⟨sp2, hcorr2, .inr (.inl (by assumption))⟩

/-- **The third bridge**: the state a step preprocesses to at a `*` stands where the separations in front of
the cursor end. -/
lemma surf_preprocess {i : String} {s p : ScannerState} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '*'))) :
    surf i p = skipSep (surf i s) := by
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  obtain ⟨u, k, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s _ _ hpre
  obtain ⟨q, hq, hs⟩ := skipToContentLoop_skip s sp _ k hcorr (Nat.le_refl _) hsk
  have hki : k.input = i := (L4YAML.Proofs.TabIndentBridge.skipToContent_input s k hsk).trans hi
  have huk : u.peek? = k.peek? ∧ u.offset = k.offset ∧ u.col = k.col := by
    rcases hu with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨L4YAML.Proofs.ColFloor.unwindIndents_peek _ _,
        L4YAML.Proofs.ScannerCorrectness.unwindIndents_offset_eq _ _, L4YAML.Proofs.ColFloor.unwindIndents_col _ _⟩
  rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,
    L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek, huk.1] at hpk
  have h1 : surf i (closeStaleExplicitKey (saveSimpleKey u)) = surf i k := by
    simp [surf, huk.2.1, huk.2.2]
  rw [h1, L4YAML.Tests.Guards.OwedHere.surf_of_corr hki hq, L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcorr]
  rcases hs with hs | hn | hh
  · obtain ⟨r, hr⟩ := peek_some_chars k q _ hq hpk
    rw [← hs]
    exact (skipSep_stop (by unfold SepStop; rw [hr]; exact ⟨by decide, by decide, by decide⟩)).symm
  · rw [hn] at hpk; cases hpk
  · rw [hh] at hpk; cases hpk

/-- The last token that is no placeholder and no directive is the stream's start or a document marker. -/
def docTop (L : List YamlToken) : Bool :=
  match (L.reverse.dropWhile fun t => t == .placeholder || isDirTok (some t)).head? with
  | some .streamStart | some .documentStart | some .documentEnd => true
  | _ => false

lemma docTop_snoc (L : List YamlToken) (t : YamlToken) : docTop (L ++ [t]) =
    if (t == .placeholder || isDirTok (some t)) = true then docTop L
    else (t == .streamStart || t == .documentStart || t == .documentEnd) := by
  unfold docTop
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
  by_cases hc : (t == .placeholder || isDirTok (some t)) = true
  · simp [hc]
  · simp only [hc]; cases t <;> rfl

lemma docTop_last {L : List YamlToken} {t : YamlToken} (h : docTop (L ++ [t]) = true)
    (ht : (t == .placeholder || isDirTok (some t) || t == .streamStart || t == .documentStart ||
      t == .documentEnd) = false) : False := by
  rw [docTop_snoc] at h; cases t <;> simp_all [isDirTok]

lemma docTop_app {L E : List YamlToken} (hE : ∀ t ∈ E, t = .blockEnd) (h : docTop (L ++ E) = true) : E = [] := by
  rcases List.eq_nil_or_concat E with rfl | ⟨E', e, rfl⟩
  · rfl
  · obtain rfl := hE e (by simp)
    rw [List.concat_eq_append, ← List.append_assoc] at h; exact (docTop_last h rfl).elim

/-- **The fourth bridge, on the stack**: no level is open where the last token that is no placeholder and no
directive is the stream's start or a document marker. -/
lemma levels_at_doc {i : String} {s : ScannerState} (path : ScanPrefix i s) (h : docTop (vals s) = true) :
    levelsOf s = [] := by
  induction path with
  | seed =>
    rw [L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_eq_nil_iff]
    unfold L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed; split <;> simp [L4YAML.Proofs.DirectiveRuns.consumeBOM_indents, ScannerState.mk']
  | @step s t q hs ih =>
    have hB := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix q
    obtain ⟨p, c, hpre, hk⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.step_kind hs
    have last : ∀ {l : List YamlToken} {v : YamlToken}, vals t = l ++ [v] → (v == .placeholder ||
        isDirTok (some v) || v == .streamStart || v == .documentStart || v == .documentEnd) = false → False :=
      fun hl hv => docTop_last (hl ▸ h) hv
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
    · have hp : docTop (vals p) = true := by
        rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p t hd).1 with h1 | ⟨d, h1, hd'⟩
        · rwa [h1] at h
        · rw [h1, docTop_snoc] at h; cases d <;> simp_all [isDirTok]
      obtain ⟨E, P, he, hE, hP⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_preExt hpre
      have hs' : docTop (vals s ++ E) = true := by
        rcases hP with rfl | rfl
        · simpa [he] using hp
        · rw [he, show vals s ++ E ++ [YamlToken.placeholder, .placeholder] =
            (vals s ++ E ++ [.placeholder]) ++ [.placeholder] by simp, docTop_snoc, docTop_snoc] at hp
          simpa using hp
      obtain rfl := docTop_app hE hs'
      have h0 := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_eq_nil_iff.1 (ih (by simpa using hs'))
      rw [L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_eq_nil_iff,
        L4YAML.Proofs.IndentStackBase.scanDirective_preserves_indents hd,
        L4YAML.Proofs.StreamAccum.preprocess_indents_of_size_le_one (by
          have := congrArg List.length h0; simp at this; omega) hpre]
      exact h0
    · exact L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_marker hm
        (L4YAML.Proofs.IndentStackBase.preprocess_base hpre hB.base)
        (L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hB.mono)
    · exfalso
      rcases OwedStepSplit.flow_elim hf with h1 | h1 | h1 | h1 | h1
      · obtain ⟨l, hl⟩ := arm_last (a := .seqStart) (c := c) h1 rfl; exact last hl rfl
      · exact last (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _) rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .mapStart) (c := c) h1 rfl; exact last hl rfl
      · exact last (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _) rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .flowEntry) (c := c) h1 rfl; exact last hl rfl
    · exfalso
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
      · obtain ⟨l, hl⟩ := arm_last (a := .blockEntry) h1 rfl; exact last hl rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .key) h1 rfl; exact last hl rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .value) h1 rfl; exact last hl rfl
    · exfalso
      obtain ⟨v, hv, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hc
      exact last (v := v) (by rw [vals, hn, toks, Array.toList_push, List.map_append, List.map_singleton])
        (by cases v <;> simp_all [YamlToken.isNodeBody, YamlToken.isNodeProperty, isDirTok])

lemma head_real (L : List PT) : ((L.filter (·.val != .placeholder)).dropWhile (isDirective ·.val)).head? =
    (L.dropWhile fun t => t.val == .placeholder || isDirective t.val).head? := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases h1 : x.val = .placeholder
    · simp [h1, ih]
    · by_cases h2 : isDirective x.val = true
      · simpa [h1, h2] using ih
      · simp [h1, h2]

/-- **The fourth bridge**: no level is open at a state with no property in front that is parked at the stream's
start, a `---`, a `...` or a directive. -/
lemma doc_levels {i : String} {s : ScannerState} (path : ScanPrefix i s) (hp : (propsOf s).isEmpty = true)
    (hk : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive) :
    levelsOf s = [] := by
  refine levels_at_doc path ?_
  have hd : ∀ t : YamlToken, isDirTok (some t) = isDirective t := fun t => by cases t <;> rfl
  have hb : (s.tokens.toList.reverse.dropWhile fun t => t.val.isNodeProperty) = s.tokens.toList.reverse := by
    rcases hl : s.tokens.toList.reverse with _ | ⟨x, r⟩
    · rfl
    · by_cases hx : x.val.isNodeProperty = true
      · simp [propsOf, hl, hx] at hp
      · simp [hx]
  have key : docTop (vals s) = match ((s.tokens.toList.reverse.dropWhile fun t => t.val == .placeholder || isDirective t.val).head?.map (·.val)) with
      | some .streamStart | some .documentStart | some .documentEnd => true
      | _ => false := by
    simp only [docTop, vals, toks, ← List.map_reverse, List.dropWhile_map, List.head?_map, hd]; rfl
  rw [key, ← head_real]
  unfold parkOf at hk
  simp only [hp, Bool.not_true, Bool.and_false, Bool.or_false, hb] at hk
  generalize s.tokens.toList.reverse.filter (fun x => x.val != YamlToken.placeholder) = R at hk ⊢
  rcases R with _ | ⟨x, R'⟩
  · simp at hk
  · by_cases hx : isDirective x.val = true
    · simp only [List.head?_cons, Option.map_some, Option.getD_some, hx, ↓reduceIte] at hk
      generalize (((x :: R').dropWhile fun x => isDirective x.val).head?.map fun x => x.val) = X at hk ⊢
      rcases X with _ | v
      · simp at hk
      · cases v <;> simp_all <;> (try (split at hk <;> simp_all)) <;> (try (split at hk <;> simp_all))
    · simp only [List.dropWhile_cons, hx, List.head?_cons, Option.map_some, Option.getD_some] at hk ⊢
      cases hv : x.val <;> simp_all <;> (try (split at hk <;> simp_all)) <;> (try (split at hk <;> simp_all))
end L4YAML.Tests.Guards.OwedStepFacts
