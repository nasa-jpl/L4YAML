import Tests.Guards.Proofs.DirectiveWithoutDocument

/-!
# The directive line at a string of the language (item 908)

Where the scan of a string of the language reads a directive in the prolog, the grammar reads an `l-directive`
from the same position (`line_at`, off `PrologReading.reading_of_prefix`).  The scanner's cut of the line (the
name's run, the blanks, the handle's run) is the grammar's, each run being maximal on both sides, so the line is
not refused with `invalidTagHandle`: `member_37`.  Capstone 7.7, the `scans` leaves of the directive line.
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
      UriEscapes s₃.chars s₄.chars ∧ SSLComments s₄ z := by
  cases hl with
  | tag _ _ s₁ s₂ s₃ s₄ _ _ hw' hh hhn hrun hw₂ hu hc hesc hnw₃ hnu =>
    obtain rfl := star_unique hw' (handle_bang hrun) hw hnw fun _ _ _ => white_det
    exact ⟨s₂, s₃, s₄, hh, hhn, hrun, hw₂, hnw₃, hu, hnu, hesc, hc⟩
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
  rcases site_line m (site_of_error h hw) with ⟨s, p, path, hpre, -, hr⟩ | ⟨p, -, hr⟩
  · exact line_37 m path hpre hr h37
  · rcases docEnd_ctor hr with h' | h' <;> omega

end L4YAML.Tests.Guards.DirectiveLine
