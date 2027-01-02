module
public import L4YAML.Proofs.GrammarEquivalence.DirectiveSites

@[expose] public section

/-!
# `directiveWithoutDocument` at a string of the language (item 905)

A directive is pending at each of its three sites (`DirectiveSites.site_of_error`), so the prolog's reading
(`PrologReading.reading_of_prefix`) puts the cursor, comments skipped, on a further directive or on `---` at a
line start.  The sites read a `...`, a character the marker and directive dispatch refused, or the end of
input.  So a string of the language is not refused with it: `member_13`.
-/

namespace L4YAML.Tests.Guards.DirectiveWithoutDocument
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.PreprocessProduction
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed corr_of_prefix)
open L4YAML.Tests.Guards.PrologReading L4YAML.Tests.Guards.DirectiveSites

/-- With a directive pending, the cursor, comments skipped, is at a line start on a `%` or a `---` marker. -/
lemma pending_head {i : String} {s : ScannerState} {sp : SurfPos} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s)
    (hd : s.directivesPresent = true) (hs : ScannerSurfCorr s sp) :
    (∃ r, skipSep sp = ⟨'%' :: r, 0⟩) ∨ ∃ r, skipSep sp = ⟨'-' :: '-' :: '-' :: r, 0⟩ ∧ isMarkerFollower r := by
  obtain ⟨a, b, m', f, e₁, e₂, ev, h0, hr, he, hb, -⟩ := (reading_of_prefix m path (allow_of_present path hd) hs).2 hd
  generalize skipSep sp = q at h0 hr
  cases hr.star with
  | nil =>
    cases he with
    | mk r => exact .inr ⟨r, rfl, sepHead_follower (body_sepHead hb (by simp)) (by simp)⟩
  | cons _ _ _ _ _ h _ =>
    obtain ⟨_, r, col, rfl, rfl⟩ := directive_head h.1
    exact .inl ⟨r, by simp only at h0; rw [h0]⟩

/-! ## The preprocess does not land on a comment -/

lemma comment_hash {u : ScannerState} (h : (skipToContentComment u).peek? = some '#') :
    skipToContentComment u = u ∧ ¬ CommentOk u := by
  have hp : u.peek? = some '#' := (L4YAML.Proofs.ColFloor.skipToContentComment_peek u).elim (·.symm.trans h) (·.1)
  have hcp := L4YAML.Proofs.ColFloor.collectCommentTextLoop_peek (u.advance.inputEnd - u.advance.offset) u.advance ""
    (Nat.le_refl _)
  have no : ∀ t : ScannerState, (t.peek? = none ∨ ∃ c, t.peek? = some c ∧ isLineBreakBool c = true) → t.peek? ≠ some '#' := by
    rintro t (h | ⟨c, h, hb⟩) h' <;> rw [h] at h' <;> cases h'
    exact absurd hb (by decide)
  unfold skipToContentComment at h ⊢
  rw [hp] at h ⊢
  unfold CommentOk
  dsimp only at h ⊢
  split at h
  · split at h <;> split at h
    all_goals first
      | exact (no _ hcp h).elim
      | (rename_i hb hc; simp_all)
  · rename_i hn; exact (hn rfl).elim

/-- The walk stops on no blank and no break, and on a `#` with no blank and no line start in front of it only. -/
lemma loop_stop {c : Char} : ∀ (fuel : Nat) (s t : ScannerState), s.inputEnd - s.offset < fuel →
    skipToContentLoop s fuel = .ok t → t.peek? = some c →
    isWhiteSpaceBool c = false ∧ isLineBreakBool c = false ∧ (c = '#' → ¬ CommentOk t)
  | 0, _, _, hf, _, _ => by omega
  | fuel + 1, s, t, hf, h, hp => by
    unfold skipToContentLoop at h
    dsimp only at h
    split at h
    · cases h
    rename_i s1 hws
    split at h
    · rename_i c' hc
      split at h
      · rename_i hb
        have h1 := skipToContentWs_offset_mono s s1 hws
        have h2 := skipToContentComment_offset_mono s1
        have h3 := consumeNewline_offset_advance (skipToContentComment s1) c' hc hb
        have h4 := peek_some_hasMore _ _ hc
        split at h
        · exact loop_stop fuel { consumeNewline (skipToContentComment s1) with simpleKeyAllowed := true } t
            (by show (consumeNewline (skipToContentComment s1)).inputEnd - (consumeNewline (skipToContentComment s1)).offset < fuel; omega) h hp
        · exact loop_stop fuel _ t (by omega) h hp
      · rename_i hb
        obtain rfl := Except.ok.inj h
        obtain rfl : c' = c := Option.some.inj (hc.symm.trans hp)
        refine ⟨?_, by simpa using hb, fun hh => ?_⟩
        · rcases L4YAML.Proofs.ColFloor.skipToContentComment_peek s1 with h' | ⟨-, h' | ⟨d, h', hd⟩⟩
          · rw [h', L4YAML.Proofs.ColFloor.skipToContentWs_ok_eq hws] at hc
            exact L4YAML.Proofs.ColFloor.skipWhitespace_peek_not_ws hc
          · cases h'.symm.trans hc
          · cases h'.symm.trans hc; exact absurd hd hb
        · subst hh; obtain ⟨he, hn⟩ := comment_hash hp
          rwa [he]
    · rename_i hc
      obtain rfl := Except.ok.inj h
      rw [hc] at hp; cases hp

/-- A state with a directive pending is behind a directive's line, at its break or the end. -/
lemma line_end {i : String} {s : ScannerState} {sp : SurfPos} (path : ScanPrefix i s) (hd : s.directivesPresent = true)
    (hs : ScannerSurfCorr s sp) : sp.chars.head? ≠ some '#' := by
  have ha := allow_of_present path hd
  cases path with
  | seed => rw [seed_down] at hd; cases hd
  | @step r _ path h =>
    obtain ⟨p, c, hpre, ⟨-, he⟩ | ⟨rfl, he⟩⟩ := step_up h ha
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDocumentEnd_result_dp he] at hd; cases hd
    · obtain ⟨sp0, h0⟩ := corr_of_prefix path
      obtain ⟨q, hq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr r sp0 h0 p _ hpre
      obtain ⟨d, -, hdc, hb, -⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDirective_trace p q hq
        (L4YAML.Proofs.StreamAccum.preprocess_some_peek hpre) s he
      obtain rfl := ScannerSurfCorr_unique hs hdc
      rcases hb with h | ⟨ch, r, h, hb⟩ <;> rw [h] <;> intro hh <;> cases hh
      exact absurd hb (by decide)

/-- From a cursor on no `#` the preprocess lands on no blank, break or `#`. -/
lemma landing_stop {s p : ScannerState} {c : Char} {sp : SurfPos} (hs : ScannerSurfCorr s sp)
    (hstop : sp.chars.head? ≠ some '#') (hpre : scanNextToken_preprocess s = .ok (some (p, c))) :
    isWhiteSpaceBool c = false ∧ isLineBreakBool c = false ∧ c ≠ '#' := by
  have hpk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hpre
  obtain ⟨u, t, ht, hp, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have e : p.input = t.input ∧ p.inputEnd = t.inputEnd ∧ p.offset = t.offset ∧ p.col = t.col := by
    have hu' := fun u k => And.intro (L4YAML.Proofs.ScannerCorrectness.unwindIndents_offset_eq u k) (L4YAML.Proofs.ColFloor.unwindIndents_col u k)
    rcases hu with rfl | rfl <;>
      simp [hp, hu', L4YAML.Proofs.ScannerCorrectness.unwindIndents_input_eq, L4YAML.Proofs.ScannerCorrectness.unwindIndents_inputEnd_eq]
  obtain ⟨e1, e2, e3, e4⟩ := e
  obtain ⟨hw', hb', hn⟩ := loop_stop _ s t (Nat.lt_succ_self _) ht (by
    unfold ScannerState.peek? at hpk ⊢; rwa [e1, e2, e3] at hpk)
  obtain ⟨m, w, q, h1, hw, -, hq, h2, -⟩ := L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p _ hs hpre
  obtain rfl : q = w := h2.resolve_right (by rw [hpk]; simp)
  refine ⟨hw', hb', ?_⟩
  rintro rfl
  suffices h : CommentOk p by
    refine hn rfl ?_
    unfold CommentOk ScannerState.peekBack? at h ⊢
    rwa [e4, e1, e3] at h
  have hm : m.chars <:+ sp.chars := h1.elim (fun h => L4YAML.Proofs.StreamAccum.sslCommentsFrom_suffix h.1)
    fun h => h.1 ▸ List.suffix_refl _
  cases hw with
  | nil =>
    rcases h1 with ⟨-, h0, -⟩ | ⟨rfl, -⟩
    · exact .inl (hq.col_eq ▸ h0)
    · obtain ⟨r, rfl⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hq hpk
      exact (hstop rfl).elim
  | cons _ x _ hw1 hw2 =>
    obtain ⟨w, hw1, hww⟩ : ∃ w, m.chars = w :: x.chars ∧ isWhiteSpaceBool w = true := by
      cases hw1 <;> exact ⟨_, rfl, by decide⟩
    obtain ⟨ws, hws, hall⟩ := DocBridge.gstar_sswhite_chars hw2
    obtain ⟨Z, hZ⟩ := hm
    obtain ⟨pre, hpre', -⟩ := hs.input_prefix
    obtain ⟨pre₁, h1', hoff⟩ := hq.input_prefix
    have hpq : pre₁ = pre ++ Z ++ (w :: ws) := List.append_cancel_right (h1'.symm.trans (by
      rw [L4YAML.Proofs.TabIndentBridge.preprocess_input hpre, hpre', ← hZ, hw1, hws]; simp))
    have hne : pre₁ ≠ [] := by rw [hpq]; simp
    refine .inr (.inr ⟨_, peekBack_eq_last_prefix h1' hoff hne, ?_⟩)
    have : isWhiteSpaceBool (pre₁.getLast hne) = true := by
      refine (by simpa [hww] using hall : ∀ c ∈ w :: ws, isWhiteSpaceBool c = true) _ ?_
      subst hpq; rw [List.getLast_append_of_ne_nil _ (by simp)]; exact List.getLast_mem _
    rw [this]; rfl

/-! ## The three sites -/

/-- `scanDocumentEnd` raises 13 with a directive pending only. -/
lemma docEnd_pending {p : ScannerState} {e : ScanError} (h : scanDocumentEnd p = .error e) (h13 : e.ctorIdx = 13) :
    p.directivesPresent = true := by
  unfold scanDocumentEnd at h
  cases hd : p.directivesPresent with
  | true => rfl
  | false =>
    simp only [hd, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Bool.false_eq_true, ↓reduceIte] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; cases h13; done) | (rename_i hr; cases h; cases hr; cases h13)

lemma directive_ne_13 {p : ScannerState} {e : ScanError} (h : scanDirective p = .error e) : e.ctorIdx ≠ 13 := by
  intro h13
  unfold scanDirective scanYamlDirective scanTagDirective at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done) | (cases h; cases h13; done)
    | (rename_i hr; cases h; (repeat' split at hr) <;> first | (cases hr; done) | (cases hr; cases h13))

/-- The landing of a state with a directive pending is a `%` at column 0 or a `---` marker. -/
lemma landing {i : String} (m : ∃ ev, TraceOf i ev) {s p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hd : s.directivesPresent = true) :
    ∃ r, ScannerSurfCorr p ⟨c :: r, 0⟩ ∧ (c = '%' ∨ ∃ r', c :: r = '-' :: '-' :: '-' :: r' ∧ isMarkerFollower r') := by
  obtain ⟨sp, hs⟩ := corr_of_prefix path
  obtain ⟨q, hq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hs p c hpre
  obtain ⟨hsk, r, rfl⟩ := landing_skip hs hpre hq
  obtain ⟨hw, hb, hc⟩ := landing_stop hs (line_end path hd hs) hpre
  have hst : skipSep (⟨c :: r, p.col⟩ : SurfPos) = ⟨c :: r, p.col⟩ := skipSep_stop
    ⟨by simpa [isWhiteSpaceBool, isSpaceBool, isTabBool] using hw, by rintro (rfl | rfl) <;> revert hb <;> decide, hc⟩
  rw [hst] at hsk
  rcases pending_head m path hd hs with ⟨r', h⟩ | ⟨r', h, hf⟩ <;> rw [hsk] at h <;> injection h with h h0 <;> rw [h0] at hq
  · exact ⟨r, hq, .inl (List.cons.inj h).1⟩
  · exact ⟨r, hq, .inr ⟨r', h, hf⟩⟩

lemma keep {s p : ScannerState} {c : Char} (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hd : p.directivesPresent = true) : s.directivesPresent = true :=
  (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hpre).symm.trans hd

/-- **A string of the language is at none of the two sites with a directive pending**: its refusal on the
directive path is raised by `scanDirective` at a `%` in column 0, or by `scanDocumentEnd` at a `...`. -/
lemma member_site {i : String} {e : ScanError} (m : ∃ ev, TraceOf i ev) (st : Site i e) :
    (∃ s p, ScanPrefix i s ∧ scanNextToken_preprocess s = .ok (some (p, '%')) ∧ p.col = 0 ∧ scanDirective p = .error e) ∨
      ∃ s p c, ScanPrefix i s ∧ scanNextToken_preprocess s = .ok (some (p, c)) ∧ atDocumentEnd p = true ∧
        scanDocumentEnd p = .error e := by
  cases st with
  | directive s p path hpre h0 hr => exact .inl ⟨s, p, path, hpre, h0, hr⟩
  | docEnd s p c path hpre hat hr => exact .inr ⟨s, p, c, path, hpre, hat, hr⟩
  | content s p c path hpre hst hd =>
    obtain ⟨r, hq, hc⟩ := landing m path hpre (keep hpre hd)
    have h0 : p.col = 0 := hq.col_eq.symm
    have hf : p.inFlow = false := by
      have := ((L4YAML.Proofs.DirectiveReplay.inv_of_prefix path).arm (allow_of_present path (keep hpre hd))).1
      unfold ScannerState.inFlow at this ⊢
      rwa [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p c hpre]
    exfalso
    unfold scanNextToken_dispatchStructural at hst
    simp only [bind, Except.bind, pure, Except.pure, h0, hf] at hst
    rcases hc with rfl | ⟨r', hc, hfol⟩
    · repeat' split at hst
      all_goals first | (cases hst; done) | simp_all
    · have hds : atDocumentStart p = true := by
        have hk := fun k => peekAt_of_corr hq k
        rw [hc] at hk
        cases r' with
        | nil => simp [atDocumentStart, h0, hk]
        | cons d r' =>
          have hfol : isWhiteSpaceProp d ∨ isLineBreakProp d := hfol
          simpa [atDocumentStart, h0, hk, isBlankBool, isWhiteSpace_iff, isLineBreak_iff] using hfol
      simp [hds] at hst
  | done s path hn hd =>
    obtain ⟨sp, hs⟩ := corr_of_prefix path
    have he := end_skip hs (StreamBridge.preprocess_none_of_scan_none hn)
    rcases pending_head m path hd hs with ⟨r, h⟩ | ⟨r, h, -⟩ <;> rw [h] at he <;> cases he

/-- **A string of the language is not refused with `directiveWithoutDocument`** (`scans.13`). -/
lemma member_13 {i : String} {e : ScanError} (m : ∃ ev, TraceOf i ev) (h : scan i = .error e) : e.ctorIdx ≠ 13 := by
  intro h13
  have hw : ¬ Away e := by cases e <;> first | cases h13; done | exact id
  rcases member_site m (site_of_error h hw) with ⟨s, p, -, -, -, hr⟩ | ⟨s, p, c, path, hpre, hat, hr⟩
  · exact directive_ne_13 hr h13
  · obtain ⟨r, hq, hc⟩ := landing m path hpre (keep hpre (docEnd_pending hr h13))
    obtain ⟨rest, hch, -⟩ := atDocumentEnd_chars p _ hq hat
    rcases hc with rfl | ⟨r', hc, -⟩
    · cases hch
    · rw [hc] at hch; cases hch

end L4YAML.Tests.Guards.DirectiveWithoutDocument
