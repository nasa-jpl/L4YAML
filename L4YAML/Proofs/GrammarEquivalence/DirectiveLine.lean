module
public import L4YAML.Proofs.GrammarEquivalence.DirectiveWithoutDocument
public import L4YAML.Proofs.GrammarEquivalence.ScanMarker

@[expose] public section

/-!
# The directive line at a string of the language (item 908)

Where the scan of a string of the language reads a directive in the prolog, the grammar reads an `l-directive`
from the same position (`line_at`, off `PrologReading.reading_of_prefix`).  The scanner's cut of the line (the
name's run, the blanks, the handle's run) is the grammar's, each run being maximal on both sides, so the line is
not refused with `invalidTagHandle`: `member_37`.  Nor with `directiveTrailingContent` (`member_9`: the version's
runs, the prefix's and the comments behind them), nor, at the line, with `malformedUriEscape` (`line_38`; that leaf
has a second site, a tag at a node).  Capstone 7.7, the `scans` leaves of the directive line.
-/

namespace L4YAML.Tests.Guards.DirectiveLine
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StructureProduction
open L4YAML.Proofs.ScannerCoupling (skipWhitespace_corr)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix corr_of_prefix)
open L4YAML.Tests.Guards.PrologReading L4YAML.Tests.Guards.DirectiveSites L4YAML.Tests.Guards.DirectiveWithoutDocument

/-- the characters of a handle's run -/
abbrev HandleCh (c : Char) : Prop := isWordCharProp c ∨ c = '!'

/-! ## Maximal runs -/

/-- Two maximal runs of a one-valued step from one position end at one position. -/
lemma star_unique {P : SurfPos → SurfPos → Prop} {a b c : SurfPos} (h₁ : GStar P a b) (n₁ : GNot P b)
    (h₂ : GStar P a c) (n₂ : GNot P c) (det : ∀ a b c, P a b → P a c → b = c) : b = c := by
  induction h₁ with
  | nil => cases h₂ with
    | nil => rfl
    | cons _ _ _ h _ => exact (n₁ _ h).elim
  | cons _ _ _ h _ ih => cases h₂ with
    | nil => exact (n₂ _ h).elim
    | cons _ _ _ h' t => obtain rfl := det _ _ _ h h'; exact ih n₁ t

lemma char_det {P : Char → Prop} {a b c : SurfPos} (h : GChar P a b) (h' : GChar P a c) : b = c := by
  cases h; cases h'; rfl

lemma white_det {a b c : SurfPos} (h : SSWhite a b) (h' : SSWhite a c) : b = c := by
  cases h <;> cases h' <;> rfl

/-- A handle's run starts with `!`, which is no blank. -/
lemma handle_bang {a b : SurfPos} (h : TagHandleRun a b) : GNot SSWhite a := by
  obtain ⟨ca, cola⟩ := a
  obtain ⟨run, h, hr⟩ := h
  simp only at h
  intro x hx
  rcases hr with rfl | rfl | ⟨w, -, -, rfl⟩ <;> subst h <;> cases hx

/-! ## The line the grammar reads where the scanner reads a directive -/

/-- **The directive line**: where the scan of a string of the language lands on a `%` with a directive allowed,
the grammar reads a directive from it. -/
lemma line_at {i : String} {s p : ScannerState} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '%'))) (ha : p.allowDirectives = true) :
    ∃ r z, ScannerSurfCorr p ⟨'%' :: r, p.col⟩ ∧ SLDirective ⟨'%' :: r, p.col⟩ z := by
  obtain ⟨sp, hs⟩ := corr_of_prefix path
  obtain ⟨q, hq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hs p _ hpre
  obtain ⟨hsk, r, rfl⟩ := landing_skip hs hpre hq
  have hhd : Hd (fun ch _ => ch = '%') (⟨'%' :: r, p.col⟩ : SurfPos) := ⟨_, _, _, rfl, rfl⟩
  have hq1 := hsk.trans (pct_dash_stop ⟨_, _, _, rfl, .inl rfl⟩)
  have hR := reading_of_prefix m path
    ((L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives s p _ hpre).symm.trans ha) hs
  obtain ⟨a, b, e, hst, he⟩ : ∃ a b e, TStar TLDirective ⟨'%' :: r, p.col⟩ a e ∧ SCDirectivesEnd a b := by
    cases hd : s.directivesPresent with
    | true =>
      obtain ⟨a, b, _, _, e₁, _, _, -, hr, he, -⟩ := hR.2 hd
      exact ⟨a, b, e₁, by rw [← hq1]; exact hr.star, he⟩
    | false =>
      obtain ⟨-, m', f, ev, hf, hch, hm⟩ := hR.1 hd
      have H := chain_head docDet hch hf
      rw [← hm, hq1] at H
      cases H with
      | done hp _ => exact (hhd.ne_nil hp).elim
      | suffix _ _ _ hs => exact (hhd.clash (suffix_hd hs).2 fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
      | explicit _ _ _ hs => exact (hhd.clash (explicit_hd hs).2 fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
      | bare _ _ _ _ _ _ _ _ _ hh => exact (hhd.clash hh fun _ _ p q => q.2 p).elim
      | directive _ _ _ hs _ _ =>
        cases hs with
        | mk _ a b _ eD _ hr hd _ => exact ⟨a, b, eD, (run_star hr).1, hd⟩
  cases hst with
  | nil => exact (hhd.clash (dashes he) fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
  | cons _ z _ _ _ h _ => exact ⟨r, z, hq, h.1⟩

/-- `scanDirective`'s cut of a line it refuses: the name's run, the blanks behind it, the directive that refused. -/
lemma directive_cut {p : ScannerState} {rest : List Char} {e : ScanError}
    (hq : ScannerSurfCorr p ⟨'%' :: rest, p.col⟩) (ha : p.allowDirectives = true) (h : scanDirective p = .error e) :
    ∃ nm tail sw ws, rest = nm ++ tail ∧ GNot (GChar isNsChar) ⟨tail, p.col + 1 + nm.length⟩ ∧
      GStar SSWhite ⟨tail, p.col + 1 + nm.length⟩ sw ∧ GNot SSWhite sw ∧ ScannerSurfCorr ws sw ∧
      ws.inputEnd = p.inputEnd ∧ ((nm = ['Y', 'A', 'M', 'L'] ∧ scanYamlDirective p ws p.currentPos = .error e) ∨
        (nm = ['T', 'A', 'G'] ∧ scanTagDirective p ws p.currentPos = .error e)) := by
  have hmore := corr_nonempty_has_more hq
  have hpct := advance_non_newline_corr p '%' rest hq hmore (by decide) (by decide)
  obtain ⟨nm, ⟨tail, tcol⟩, hch, hcol, -, hname, hnot, hcn⟩ := collectDirectiveNameLoop_prod p.advance ⟨rest, p.col + 1⟩
    hpct "" (p.inputEnd - p.advance.offset) (Nat.le_of_eq (by rw [advance_inputEnd]))
  simp only [String.toList_empty, List.nil_append] at hname hch hcol
  subst hch hcol
  obtain ⟨sw, hw, hcw⟩ := skipWhitespace_corr _ _ hcn
  refine ⟨nm, tail, sw, _, rfl, hnot, hw, gnot_white_of_skipWhitespace hcw, hcw,
    by rw [L4YAML.Proofs.ScalarProduction.skipWhitespace_inputEnd', collectDirectiveNameLoop_inputEnd, advance_inputEnd], ?_⟩
  have name : ∀ {l : String}, ((collectDirectiveNameLoop p.advance "" (p.inputEnd - p.advance.offset)).1 == l) = true →
      nm = l.toList := fun hl => by rw [← hname, eq_of_beq hl]
  unfold scanDirective at h
  simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · split at h
    · cases h
    · rename_i hy _ _ hr
      obtain rfl := Except.error.inj h
      exact .inl ⟨name hy, hr⟩
  · split at h
    · split at h
      · cases h
      · rename_i ht _ _ hr
        obtain rfl := Except.error.inj h
        exact .inr ⟨name ht, hr⟩
    · cases h

/-- A line the scanner names `TAG` is the grammar's `%TAG` line, its handle's run behind the scanner's blanks. -/
lemma tag_line {tail : List Char} {col : Nat} {z sw : SurfPos}
    (hl : SLDirective ⟨'%' :: 'T' :: 'A' :: 'G' :: tail, col⟩ z) (hn : GNot (GChar isNsChar) ⟨tail, col + 4⟩)
    (hw : GStar SSWhite ⟨tail, col + 4⟩ sw) (hnw : GNot SSWhite sw) :
    ∃ s₂ s₃ s₄, GStar (GChar HandleCh) sw s₂ ∧ GNot (GChar HandleCh) s₂ ∧ TagHandleRun sw s₂ ∧ GStar SSWhite s₂ s₃ ∧
      GNot SSWhite s₃ ∧ GStar (GChar isUriCharProp) s₃ s₄ ∧ GNot (GChar isUriCharProp) s₄ ∧
      UriEscapes s₃.chars s₄.chars ∧ SSLComments s₄ z ∧ s₄.col ≠ 0 := by
  cases hl with
  | tag _ _ s₁ s₂ s₃ s₄ _ _ hw' hh hhn hrun hw₂ hu hc hesc hnw₃ hnu =>
    obtain rfl := star_unique hw' (handle_bang hrun) hw hnw fun _ _ _ => white_det
    have a1 : s₁.col ≥ col + 4 := L4YAML.Proofs.PreprocessProduction.gstar_sswhite_col_ge _ _ hw
    have a2 := gstar_gchar_col_le hh
    have a3 := L4YAML.Proofs.PreprocessProduction.gstar_sswhite_col_ge _ _ hw₂
    have a4 := gstar_gchar_col_le hu
    exact ⟨s₂, s₃, s₄, hh, hhn, hrun, hw₂, hnw₃, hu, hnu, hesc, hc, by omega⟩
  | reserved _ _ s₀ _ _ hs hsn _ ht _ _ =>
    have h3 : GStar (GChar isNsChar) ⟨'T' :: 'A' :: 'G' :: tail, col + 1⟩ ⟨tail, col + 4⟩ :=
      L4YAML.Proofs.StructureProduction.gstar_gchar_of_all ['T', 'A', 'G'] tail (col + 1) fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> exact DocBridge.isNsChar_of_bool _ (by decide)
    obtain rfl := star_unique hs hsn h3 hn fun _ _ _ => char_det
    exact (ht rfl).elim

/-! ## The handle -/

/-- `TagHandleRun`'s three shapes are `isTagHandleShaped`'s. -/
lemma shaped_of_run {h : String} {a b : SurfPos} {run : List Char} (hr : TagHandleRun a b)
    (ha : a.chars = run ++ b.chars) (hh : h.toList = run) : isTagHandleShaped h = true := by
  obtain ⟨run', h', hs⟩ := hr
  obtain rfl : run' = run := List.append_cancel_right (h'.symm.trans ha)
  unfold isTagHandleShaped
  rcases hs with rfl | rfl | ⟨w, hw, hall, rfl⟩
  · obtain rfl : h = "!" := String.ext hh
    simp
  · obtain rfl : h = "!!" := String.ext hh
    simp
  · have h1 : 1 ≤ w.length := List.length_pos_iff.mpr hw
    have h2 : ∀ c ∈ w, isWordCharBool c = true := fun c hc => (isWordChar_iff c).mpr (hall c hc)
    rw [hh]
    simpa [h1] using .inr h2

/-- Behind the grammar's handle run `scanTagDirective` raises no `invalidTagHandle`. -/
lemma tag_shaped {p ws : ScannerState} {sw s₂ : SurfPos} {pos : YamlPos} {e : ScanError} (hc : ScannerSurfCorr ws sw)
    (hend : ws.inputEnd = p.inputEnd) (hh : GStar (GChar HandleCh) sw s₂) (hn : GNot (GChar HandleCh) s₂)
    (hr : TagHandleRun sw s₂) (h : scanTagDirective p ws pos = .error e) : e.ctorIdx ≠ 37 := by
  obtain ⟨run, s', hch, hacc, -, -, hg, hgn, -⟩ :=
    collectTagHandleDirectiveLoop_chars (p.inputEnd - ws.offset) ws sw "" hc (Nat.le_of_eq (by rw [hend]))
  obtain rfl := star_unique hg hgn hh hn fun _ _ _ => char_det
  have hs := shaped_of_run hr hch (by simpa using hacc)
  intro h37
  unfold scanTagDirective at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; cases h37)

/-- `scanYamlDirective` raises 9 and 10 only. -/
lemma yaml_ctor {p ws : ScannerState} {pos : YamlPos} {e : ScanError} (h : scanYamlDirective p ws pos = .error e) :
    e.ctorIdx = 9 ∨ e.ctorIdx = 10 := by
  unfold scanYamlDirective at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; first | exact .inl rfl | exact .inr rfl)

/-- `scanDocumentEnd` raises 13 and 15 only. -/
lemma docEnd_ctor {p : ScannerState} {e : ScanError} (h : scanDocumentEnd p = .error e) :
    e.ctorIdx = 13 ∨ e.ctorIdx = 15 := by
  unfold scanDocumentEnd at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first
    | (cases h; done) | (cases h; first | exact .inl rfl | exact .inr rfl)
    | (rename_i hr; cases h; cases hr; first | exact .inl rfl | exact .inr rfl)

/-- A line refused in the prolog of a string of the language, by its cut and the grammar's line. -/
lemma line_refused {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '%'))) (h : scanDirective p = .error e) (h12 : e.ctorIdx ≠ 12) :
    ∃ nm tail sw ws z, SLDirective ⟨'%' :: (nm ++ tail), p.col⟩ z ∧ GNot (GChar isNsChar) ⟨tail, p.col + 1 + nm.length⟩ ∧
      GStar SSWhite ⟨tail, p.col + 1 + nm.length⟩ sw ∧ GNot SSWhite sw ∧ ScannerSurfCorr ws sw ∧
      ws.inputEnd = p.inputEnd ∧ ((nm = ['Y', 'A', 'M', 'L'] ∧ scanYamlDirective p ws p.currentPos = .error e) ∨
        (nm = ['T', 'A', 'G'] ∧ scanTagDirective p ws p.currentPos = .error e)) := by
  have ha : p.allowDirectives = true := by
    cases hp : p.allowDirectives with
    | true => rfl
    | false =>
      unfold scanDirective at h
      simp only [hp, Bool.not_false, ↓reduceIte, Except.error.injEq] at h
      subst h; exact (h12 rfl).elim
  obtain ⟨r, z, hq, hl⟩ := line_at m path hpre ha
  obtain ⟨nm, tail, sw, ws, rfl, hk⟩ := directive_cut hq ha h
  exact ⟨nm, tail, sw, ws, z, hl, hk⟩

/-- **A directive line of a string of the language is not refused with `invalidTagHandle`.** -/
lemma line_37 {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '%'))) (h : scanDirective p = .error e) : e.ctorIdx ≠ 37 := by
  intro h37
  obtain ⟨nm, tail, sw, ws, z, hl, hn, hw, hnw, hcw, hend, ⟨rfl, hy⟩ | ⟨rfl, ht⟩⟩ :=
    line_refused m path hpre h (by rw [h37]; decide)
  · rcases yaml_ctor hy with h' | h' <;> omega
  · obtain ⟨s₂, _, _, hh, hhn, hrun, -⟩ := tag_line hl hn hw hnw
    exact tag_shaped hcw hend hh hhn hrun ht h37

/-- **A string of the language is not refused with `invalidTagHandle`** (`scans.37`). -/
lemma member_37 {i : String} {e : ScanError} (m : ∃ ev, TraceOf i ev) (h : scan i = .error e) : e.ctorIdx ≠ 37 := by
  intro h37
  have hw : ¬ Away e := by cases e <;> first | cases h37; done | exact id
  rcases member_site m (site_of_error h hw) with ⟨s, p, path, hpre, -, hr⟩ | ⟨-, p, -, -, -, -, hr⟩
  · exact line_37 m path hpre hr h37
  · rcases docEnd_ctor hr with h' | h' <;> omega


/-! ## The tails of `%YAML` and `%TAG` -/

lemma plus_split {P : Char → Prop} {a b : SurfPos} (h : GPlus (GChar P) a b) :
    ∃ c pre, a.chars = c :: pre ++ b.chars ∧ (∀ x ∈ c :: pre, P x) ∧ GStar (GChar P) a b ∧
      b.col = a.col + (c :: pre).length := by
  cases h
  rename_i hg hs
  obtain ⟨pre, hc, hcol, hp⟩ := gstar_gchar_split hs
  cases hg with
  | mk c rest col hc' =>
    exact ⟨c, pre, by simpa using hc, by simpa using ⟨hc', hp⟩, .cons _ _ _ (.mk c rest col hc') hs, by simp at hcol ⊢; omega⟩

lemma digit_ne {c : Char} (h : isNsDecDigit c) : c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '.' ∧ c ≠ ' ' ∧ c ≠ '\t' := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h; unfold isNsDecDigit; decide)

/-- `s-l-comments` off a line's start begins with a blank, a break or the end. -/
lemma comments_head {a z : SurfPos} (h : SSLComments a z) (h0 : a.col ≠ 0) :
    ∀ c, a.chars.head? = some c → c = ' ' ∨ c = '\t' ∨ c = '\n' ∨ c = '\r' := by
  cases h with
  | startOfLine => exact (h0 rfl).elim
  | withComment _ _ _ hsb _ =>
    intro c hc
    cases hsb
    · rename_i hsep _ _
      cases hsep
      · rename_i hp; cases hp; rename_i hw _; cases hw <;> (simp at hc; simp [← hc])
      · exact (h0 rfl).elim
    · rename_i hb
      cases hb
      · rename_i hb; cases hb <;> (simp at hc; simp [← hc])
      · simp at hc

/-- Behind a maximal run of blanks: the text with its blanks dropped, at the same column with none only. -/
lemma whites_drop {a v : SurfPos} (hw : GStar SSWhite a v) (hn : GNot SSWhite v) :
    v.chars = a.chars.dropWhile ScanMarker.blank ∧ (v.col = a.col → v = a) := by
  induction hw with
  | nil s =>
    obtain ⟨cs, col⟩ := s
    refine ⟨?_, fun _ => rfl⟩
    cases cs with
    | nil => rfl
    | cons c r =>
      by_cases hb : ScanMarker.blank c = true
      · rcases (by simpa [ScanMarker.blank] using hb : c = ' ' ∨ c = '\t') with rfl | rfl
        · exact (hn _ (.space r col)).elim
        · exact (hn _ (.tab r col)).elim
      · simp [List.dropWhile, hb]
  | cons _ _ _ h t ih =>
    have hge := L4YAML.Proofs.PreprocessProduction.gstar_sswhite_col_ge _ _ t
    cases h <;> exact ⟨by simpa [List.dropWhile, ScanMarker.blank] using (ih hn).1, fun hc => by simp only at hge hc; omega⟩

/-- The trailing check of a directive passes behind a run the grammar closes with `s-l-comments`. -/
lemma tail_pass {t : ScannerState} {a z : SurfPos} (hc : ScannerSurfCorr t a) (hl : SSLComments a z) (h0 : a.col ≠ 0) :
    (skipWhitespace t).peek? = none ∨ (skipWhitespace t).peek? = some '\n' ∨ (skipWhitespace t).peek? = some '\r' ∨
      ((skipWhitespace t).peek? = some '#' ∧ ((skipWhitespace t).col == t.col) = false) := by
  obtain ⟨v, hw, hcv⟩ := skipWhitespace_corr t a hc
  obtain ⟨hd, hcol⟩ := whites_drop hw (gnot_white_of_skipWhitespace hcv)
  have hst : ScanMarker.Stops a.chars := by
    cases hl with
    | startOfLine => exact (h0 rfl).elim
    | withComment _ _ _ hsb _ => exact ScanMarker.stops_comment hsb
  rw [peek_eq_head_of_corr hcv, hd]
  cases hh : (a.chars.dropWhile ScanMarker.blank).head? with
  | none => exact .inl rfl
  | some c =>
    rcases hst c hh with rfl | rfl | rfl
    · refine .inr (.inr (.inr ⟨rfl, ?_⟩))
      rw [beq_eq_false_iff_ne, ← hcv.col_eq, ← hc.col_eq]
      intro he
      obtain rfl := hcol he
      rw [← hd] at hh
      simpa using comments_head hl h0 '#' hh
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))

/-- The major loop behind digits and a `.`: the digits, and the state behind the `.`. -/
lemma major_run : ∀ (ds : List Char) (t : ScannerState) (acc : String) (r : List Char) (col fuel : Nat),
    (∀ c ∈ ds, isNsDecDigit c) → ScannerSurfCorr t ⟨ds ++ '.' :: r, col⟩ → t.inputEnd - t.offset ≤ fuel →
    (collectVersionMajorLoop t acc fuel).1.toList = acc.toList ++ ds ∧
      ScannerSurfCorr (collectVersionMajorLoop t acc fuel).2 ⟨r, col + ds.length + 1⟩
  | ds, t, acc, r, col, 0, _, hc, hf => by
    have := peek_eq_head_of_corr hc
    rw [peek_none_of_fuel_zero hf] at this
    cases ds <;> cases this
  | [], t, acc, r, col, fuel + 1, _, hc, _ => by
    obtain rfl : col = t.col := hc.col_eq
    have hp : t.peek? = some '.' := peek_eq_head_of_corr hc
    unfold collectVersionMajorLoop
    simp only [hp]
    exact ⟨by simp, advance_non_newline_corr t '.' r hc (corr_nonempty_has_more hc) (by decide) (by decide)⟩
  | d :: ds, t, acc, r, col, fuel + 1, hd, hc, hf => by
    obtain rfl : col = t.col := hc.col_eq
    have hp : t.peek? = some d := peek_eq_head_of_corr hc
    have hdig := hd d (by simp)
    have hmore := corr_nonempty_has_more hc
    have ha := advance_non_newline_corr t d (ds ++ '.' :: r) hc hmore (digit_ne hdig).1 (digit_ne hdig).2.1
    obtain ⟨h1, h2⟩ := major_run ds t.advance (acc.push d) r _ fuel (fun c hc => hd c (by simp [hc])) ha
      (by have := L4YAML.Proofs.ScannerProgress.advance_offset_lt t hmore; rw [advance_inputEnd]; omega)
    have hdd : d.isDigit = true := by
      simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hdig.1, hdig.2⟩
    unfold collectVersionMajorLoop
    rw [hp]
    split
    · rename_i h; cases h; exact absurd rfl (digit_ne hdig).2.2.1
    · rename_i h; cases h
      simp only [hdd, ↓reduceIte]
      exact ⟨by rw [h1]; simp, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2⟩
    · rename_i h; cases h

/-- A line the scanner names `YAML` is the grammar's `%YAML` line, its version behind the scanner's blanks. -/
lemma yaml_line {tail : List Char} {col : Nat} {z sw : SurfPos}
    (hl : SLDirective ⟨'%' :: 'Y' :: 'A' :: 'M' :: 'L' :: tail, col⟩ z) (hn : GNot (GChar isNsChar) ⟨tail, col + 5⟩)
    (hw : GStar SSWhite ⟨tail, col + 5⟩ sw) (hnw : GNot SSWhite sw) :
    ∃ s₂ s₃ s₄, GPlus (GChar isNsDecDigit) sw s₂ ∧ GLit '.' s₂ s₃ ∧ GPlus (GChar isNsDecDigit) s₃ s₄ ∧
      SSLComments s₄ z ∧ s₄.col ≠ 0 := by
  cases hl with
  | yaml _ _ s₁ s₂ s₃ s₄ _ _ hw' h1 hdot h2 hc =>
    have hd : GNot SSWhite s₁ := fun x hx => by
      obtain ⟨c, _, hch, hds, -, -⟩ := plus_split h1
      have := digit_ne (hds c (by simp))
      obtain ⟨cs, cl⟩ := s₁
      simp only at hch; subst hch
      cases hx <;> simp_all
    obtain rfl := star_unique hw' hd hw hnw fun _ _ _ => white_det
    have a1 : s₁.col ≥ col + 5 := L4YAML.Proofs.PreprocessProduction.gstar_sswhite_col_ge _ _ hw
    obtain ⟨_, _, -, -, -, a2⟩ := plus_split h1
    obtain ⟨_, _, -, -, -, a3⟩ := plus_split h2
    exact ⟨s₂, s₃, s₄, h1, hdot, h2, hc, by cases hdot; simp only at a1 a2 a3; omega⟩
  | reserved _ _ s₀ _ _ hs hsn hy _ _ _ =>
    have h3 : GStar (GChar isNsChar) ⟨'Y' :: 'A' :: 'M' :: 'L' :: tail, col + 1⟩ ⟨tail, col + 5⟩ :=
      L4YAML.Proofs.StructureProduction.gstar_gchar_of_all ['Y', 'A', 'M', 'L'] tail (col + 1) fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> exact DocBridge.isNsChar_of_bool _ (by decide)
    obtain rfl := star_unique hs hsn h3 hn fun _ _ _ => char_det
    exact (hy rfl).elim

/-- Behind the grammar's version and comments `scanYamlDirective` raises no `directiveTrailingContent`. -/
lemma yaml_tail {p ws : ScannerState} {s₁ s₂ s₃ s₄ z : SurfPos} {pos : YamlPos} {e : ScanError}
    (hc : ScannerSurfCorr ws s₁) (hend : ws.inputEnd = p.inputEnd) (h1 : GPlus (GChar isNsDecDigit) s₁ s₂)
    (hdot : GLit '.' s₂ s₃) (h2 : GPlus (GChar isNsDecDigit) s₃ s₄) (hl : SSLComments s₄ z) (h0 : s₄.col ≠ 0)
    (h : scanYamlDirective p ws pos = .error e) : e.ctorIdx ≠ 9 := by
  obtain ⟨c, pre, hch, hds, -, hcl⟩ := plus_split h1
  obtain ⟨cs₁, col₁⟩ := s₁
  cases hdot with
  | mk r col =>
    simp only at hch hcl; subst hch hcl
    obtain ⟨hM, hcM⟩ := major_run (c :: pre) ws "" r col₁ (p.inputEnd - ws.offset) hds hc (by rw [hend]; exact Nat.le_refl _)
    obtain ⟨ds', sp₁, hm, hrun, hnd, hcm⟩ := collectVersionMinorLoop_prod _ _ hcM "" (p.inputEnd -
      (collectVersionMajorLoop ws "" (p.inputEnd - ws.offset)).2.offset) (Nat.le_of_eq (by rw [collectVersionMajorLoop_inputEnd, hend]))
    obtain ⟨c₂, pre₂, hch₂, hds₂, hs₂, -⟩ := plus_split h2
    have hne : ds' ≠ [] ∧ sp₁ = s₄ := by
      rcases hrun with ⟨-, rfl⟩ | ⟨hne, hp⟩
      · cases hs₂ with
        | nil => exact absurd (congrArg List.length hch₂) (by simp; omega)
        | cons _ _ _ hg _ => exact (hnd _ hg).elim
      · obtain ⟨-, -, -, -, hs', -⟩ := plus_split hp
        exact ⟨hne, star_unique hs' hnd hs₂ (fun x hx => by
          cases hx with | mk d _ _ hd => have := digit_ne hd; rcases comments_head hl h0 d rfl with rfl | rfl | rfl | rfl <;> simp_all)
          fun _ _ _ => char_det⟩
    obtain ⟨hne, rfl⟩ := hne
    have e1 : (collectVersionMajorLoop ws "" (p.inputEnd - ws.offset)).1.isEmpty = false := by
      rw [Bool.eq_false_iff]; intro he; rw [String.isEmpty_iff] at he; rw [he] at hM; simp at hM
    have e2 : (collectVersionMinorLoop (collectVersionMajorLoop ws "" (p.inputEnd - ws.offset)).2 "" (p.inputEnd -
        (collectVersionMajorLoop ws "" (p.inputEnd - ws.offset)).2.offset)).1.isEmpty = false := by
      rw [Bool.eq_false_iff]; intro he; rw [String.isEmpty_iff] at he; rw [he] at hm; exact hne (by simpa using hm.symm)
    intro h9
    unfold scanYamlDirective at h
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    split at h
    · cases h; cases h9
    · rcases tail_pass hcm hl h0 with hp | hp | hp | ⟨hp, hcol⟩
      · simp [hp, e1, e2] at h
      · simp [hp, e1, e2, isLineBreakBool, isLineFeedBool] at h
      · simp [hp, e1, e2, isLineBreakBool, isLineFeedBool, isCarriageReturnBool] at h
      · simp [hp, hcol, e1, e2] at h

/-- The scanner's cut of a `%TAG` line is the grammar's: the states behind the blanks and behind the prefix. -/
lemma tag_cut {p ws : ScannerState} {sw s₂ s₃ s₄ : SurfPos} (hc : ScannerSurfCorr ws sw) (hend : ws.inputEnd = p.inputEnd)
    (hh : GStar (GChar HandleCh) sw s₂) (hn : GNot (GChar HandleCh) s₂) (hw : GStar SSWhite s₂ s₃) (hnw : GNot SSWhite s₃)
    (hu : GStar (GChar isUriCharProp) s₃ s₄) (hnu : GNot (GChar isUriCharProp) s₄) :
    ScannerSurfCorr (skipWhitespace (collectTagHandleDirectiveLoop ws "" (p.inputEnd - ws.offset)).2) s₃ ∧
      ScannerSurfCorr (collectTagPrefixLoop (skipWhitespace (collectTagHandleDirectiveLoop ws "" (p.inputEnd - ws.offset)).2) ""
        (p.inputEnd - (skipWhitespace (collectTagHandleDirectiveLoop ws "" (p.inputEnd - ws.offset)).2).offset)).2 s₄ := by
  obtain ⟨-, s', -, -, -, -, hg, hgn, hc₁⟩ :=
    collectTagHandleDirectiveLoop_chars (p.inputEnd - ws.offset) ws sw "" hc (Nat.le_of_eq (by rw [hend]))
  obtain rfl := star_unique hg hgn hh hn fun _ _ _ => char_det
  obtain ⟨x, hx, hc₂⟩ := skipWhitespace_corr _ _ hc₁
  obtain rfl := star_unique hx (gnot_white_of_skipWhitespace hc₂) hw hnw fun _ _ _ => white_det
  obtain ⟨y, hy, hc₃⟩ := collectTagPrefixLoop_prod _ _ hc₂ "" (p.inputEnd -
    (skipWhitespace (collectTagHandleDirectiveLoop ws "" (p.inputEnd - ws.offset)).2).offset)
  obtain rfl := star_unique hy (gnot_uri_of_collectTagPrefixLoop (by
    rw [L4YAML.Proofs.ScalarProduction.skipWhitespace_inputEnd', collectTagHandleDirectiveLoop_inputEnd, hend]; exact Nat.le_refl _) hc₃)
    hu hnu fun _ _ _ => char_det
  exact ⟨hc₂, hc₃⟩

/-- Behind the grammar's prefix and comments `scanTagDirective` raises no `directiveTrailingContent`. -/
lemma tag_tail {p ws : ScannerState} {sw s₂ s₃ s₄ z : SurfPos} {pos : YamlPos} {e : ScanError} (hc : ScannerSurfCorr ws sw)
    (hend : ws.inputEnd = p.inputEnd) (hh : GStar (GChar HandleCh) sw s₂) (hn : GNot (GChar HandleCh) s₂)
    (hw : GStar SSWhite s₂ s₃) (hnw : GNot SSWhite s₃) (hu : GStar (GChar isUriCharProp) s₃ s₄)
    (hnu : GNot (GChar isUriCharProp) s₄) (hl : SSLComments s₄ z) (h0 : s₄.col ≠ 0)
    (h : scanTagDirective p ws pos = .error e) : e.ctorIdx ≠ 9 := by
  have ht := tail_pass (tag_cut hc hend hh hn hw hnw hu hnu).2 hl h0
  intro h9
  unfold scanTagDirective at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h; cases h9
  split at h
  · cases h; cases h9
  rcases ht with hp | hp | hp | ⟨hp, hcol⟩
  · simp [hp] at h
  · simp [hp, isLineBreakBool, isLineFeedBool] at h
  · simp [hp, isLineBreakBool, isLineFeedBool, isCarriageReturnBool] at h
  · simp [hp, hcol] at h

/-- **A directive line of a string of the language is not refused with `directiveTrailingContent`.** -/
lemma line_9 {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '%'))) (h : scanDirective p = .error e) : e.ctorIdx ≠ 9 := by
  intro h9
  obtain ⟨nm, tail, sw, ws, z, hl, hn, hw, hnw, hcw, hend, ⟨rfl, hy⟩ | ⟨rfl, ht⟩⟩ :=
    line_refused m path hpre h (by rw [h9]; decide)
  · obtain ⟨s₂, s₃, s₄, h1, hdot, h2, hc, h0⟩ := yaml_line hl hn hw hnw
    exact yaml_tail hcw hend h1 hdot h2 hc h0 hy h9
  · obtain ⟨s₂, s₃, s₄, hh, hhn, -, hw₂, hnw₃, hu, hnu, -, hc, h0⟩ := tag_line hl hn hw hnw
    exact tag_tail hcw hend hh hhn hw₂ hnw₃ hu hnu hc h0 ht h9

/-- **A string of the language is not refused with `directiveTrailingContent`** (`scans.9`). -/
lemma member_9 {i : String} {e : ScanError} (m : ∃ ev, TraceOf i ev) (h : scan i = .error e) : e.ctorIdx ≠ 9 := by
  intro h9
  have hw : ¬ Away e := by cases e <;> first | cases h9; done | exact id
  rcases member_site m (site_of_error h hw) with ⟨s, p, path, hpre, -, hr⟩ | ⟨-, p, -, -, -, -, hr⟩
  · exact line_9 m path hpre hr h9
  · rcases docEnd_ctor hr with h' | h' <;> omega

/-! ## The prefix of `%TAG` and its escapes -/

/-- Behind the grammar's prefix run, its escapes whole, `scanTagDirective` raises no `malformedUriEscape`. -/
lemma tag_escapes {p ws : ScannerState} {sw s₂ s₃ s₄ : SurfPos} {pos : YamlPos} {e : ScanError} (hc : ScannerSurfCorr ws sw)
    (hend : ws.inputEnd = p.inputEnd) (hh : GStar (GChar HandleCh) sw s₂) (hn : GNot (GChar HandleCh) s₂)
    (hw : GStar SSWhite s₂ s₃) (hnw : GNot SSWhite s₃) (hu : GStar (GChar isUriCharProp) s₃ s₄)
    (hnu : GNot (GChar isUriCharProp) s₄) (hesc : UriEscapes s₃.chars s₄.chars)
    (h : scanTagDirective p ws pos = .error e) : e.ctorIdx ≠ 38 := by
  obtain ⟨hc₂, hc₃⟩ := tag_cut hc hend hh hn hw hnw hu hnu
  obtain ⟨sp', L, hc', hL, hacc⟩ := collectTagPrefixLoop_run (p.inputEnd -
    (skipWhitespace (collectTagHandleDirectiveLoop ws "" (p.inputEnd - ws.offset)).2).offset) _ _ "" hc₂
  obtain ⟨run, hrun, hok⟩ := hesc
  have he : sp'.chars = s₄.chars := CharsFromOffset_unique hc'.chars_from hc₃.chars_from
  obtain rfl : L = run := List.append_cancel_right (by rw [← hL, he, ← hrun])
  have hs : uriEscapesOk (collectTagPrefixLoop (skipWhitespace (collectTagHandleDirectiveLoop ws "" (p.inputEnd - ws.offset)).2) ""
      (p.inputEnd - (skipWhitespace (collectTagHandleDirectiveLoop ws "" (p.inputEnd - ws.offset)).2).offset)).1.toList = true := by
    rw [hacc]; simpa using hok
  intro h38
  unfold scanTagDirective at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; cases h38)

/-- **A directive line of a string of the language is not refused with `malformedUriEscape`**: the `%TAG` site of
`scans.38`.  The leaf's other site is a tag at a node (`scanTag`, `scanVerbatimTag`) and is not shown here. -/
lemma line_38 {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '%'))) (h : scanDirective p = .error e) : e.ctorIdx ≠ 38 := by
  intro h38
  obtain ⟨nm, tail, sw, ws, z, hl, hn, hw, hnw, hcw, hend, ⟨rfl, hy⟩ | ⟨rfl, ht⟩⟩ :=
    line_refused m path hpre h (by rw [h38]; decide)
  · rcases yaml_ctor hy with h' | h' <;> omega
  · obtain ⟨s₂, s₃, s₄, hh, hhn, -, hw₂, hnw₃, hu, hnu, hesc, -⟩ := tag_line hl hn hw hnw
    exact tag_escapes hcw hend hh hhn hw₂ hnw₃ hu hnu hesc ht h38

/-- **At a string of the language the structural dispatch raises no `malformedUriEscape`**: a step refused with 38
is refused behind it, at a tag of a node.  The consumer of `scans.38`'s payment. -/
lemma structural_38 {i : String} {s p : ScannerState} {c : Char} {e : ScanError} (m : ∃ ev, TraceOf i ev)
    (path : ScanPrefix i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (h : scanNextToken_dispatchStructural p c = .error e) : e.ctorIdx ≠ 38 := by
  rcases structural_site h with ⟨rfl, -, hd⟩ | hne
  · exact line_38 m path hpre hd
  · exact hne

end L4YAML.Tests.Guards.DirectiveLine
