/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.OwedHere
public import L4YAML.Proofs.Scanner.DirectiveReplay

/-!
# The prolog's reading (item 905)

While `allowDirectives` is up the scan has read, since the stream's start or the last `...`, comments and
directive lines only.  `Reading` says what a derivation of the input holds from there: with no directive
pending, a chain that may start with any document; with one pending, the rest of its directive run, then
`---` and the document.  Capstone 7.7, the `scans` leaves raised in the prolog (13; then 10, 37, 9, 38).
-/

@[expose] public section

namespace L4YAML.Tests.Guards.PrologReading
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed dirInv_of_prefix corr_of_prefix)

/-- The rest of a directive run, `y` saying a `%YAML` was read: none further if so, at most one if not. -/
def RunRest (y : Bool) (x a : SurfPos) (e : List Event) : Prop :=
  TStar TLOtherDirective x a e ∨ (y = false ∧ TLDirectiveRun x a e)

/-- No directive pending: the text at the cursor, comments skipped, starts a chain to the input's end. -/
def Fresh (sp : SurfPos) : Prop :=
  ∃ m f ev, f.chars = [] ∧ Chain true m f ev ∧ skipSep sp = skipSep m

/-- A directive pending: comments skipped, the cursor stands at a line start, in front of the rest of the
run and its `---`. -/
def Pending (y : Bool) (sp : SurfPos) : Prop :=
  ∃ a b m f e₁ e₂ ev, (skipSep sp).col = 0 ∧ RunRest y (skipSep sp) a e₁ ∧ SCDirectivesEnd a b ∧
    TLExplicitBody b m e₂ ∧ Chain false m f ev ∧ f.chars = []

/-- The prolog's reading at a scanner state, on two of its flags and its cursor. -/
def Reading (s : ScannerState) (sp : SurfPos) : Prop :=
  (s.directivesPresent = false → s.seenYamlDirective = false ∧ Fresh sp) ∧
    (s.directivesPresent = true → Pending s.seenYamlDirective sp)

/-! ## The two flags along a scan -/

/-- **A directive pending has `allowDirectives` up**, at every state of a scan (`DirInv.dpAD`). -/
lemma allow_of_present {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (h : s.directivesPresent = true) : s.allowDirectives = true := (dirInv_of_prefix path).2.dpAD h

lemma seen_down {i : String} {s : ScannerState} (path : ScanPrefix i s)
    (h : s.directivesPresent = false) : s.seenYamlDirective = false :=
  (L4YAML.Proofs.DirectiveReplay.seenReplay_of_prefix path).trans
    (L4YAML.Proofs.DirectiveReplay.seen_of_closed _ ((dirInv_of_prefix path).2.closed h))

/-! ## Comments skipped on both sides -/

lemma from_skip {a b : SurfPos} (h : L4YAML.Proofs.PreprocessProduction.SSLCommentsFrom a b) :
    skipSep a = skipSep b := by
  rcases h with h | ⟨-, _, _, ht, hb, hg⟩
  · exact sslComments_skip h
  · exact (optText_comment_skip (.some _ _ ht) hb).trans (gstar_slComment_skip hg)

/-- The preprocess crosses comments, breaks and blanks only, and lands on `c`. -/
lemma landing_skip {s p : ScannerState} {c : Char} {sp q : SurfPos} (hs : ScannerSurfCorr s sp)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hq : ScannerSurfCorr p q) :
    skipSep sp = skipSep q ∧ ∃ r, q = ⟨c :: r, p.col⟩ := by
  have hpk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hpre
  refine ⟨?_, (L4YAML.Proofs.ScalarProduction.peek_some_sp hq hpk)⟩
  obtain ⟨m, w, q', h1, hw, -, hq', h2, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p c hs hpre
  obtain rfl := ScannerSurfCorr_unique hq hq'
  have hm : skipSep sp = skipSep m := by
    rcases h1 with ⟨h, -⟩ | ⟨rfl, -⟩
    · exact from_skip h
    · rfl
  rcases h2 with rfl | h2
  · exact hm.trans (gstar_sswhite_skip hw)
  · rw [hpk] at h2; cases h2

/-- A preprocess that finds nothing left crossed comments, breaks and blanks to the end. -/
lemma end_skip {s : ScannerState} {sp : SurfPos} (hs : ScannerSurfCorr s sp)
    (hpre : scanNextToken_preprocess s = .ok none) : (skipSep sp).chars = [] := by
  obtain ⟨⟨cs, col⟩, h, he, -⟩ := L4YAML.Proofs.StreamAccum.preprocess_none_ssl_comments s sp hs hpre
  simp only at he; subst he; rw [from_skip h]; rfl

/-! ## One directive line -/

lemma directive_shape {s x : SurfPos} (h : SLDirective s x) : EndShape x := by
  cases h <;> exact sslComments_end ‹SSLComments _ _›

/-- The scanner's directive step ends where any reading of the line does, comments skipped. -/
lemma directive_step {p s' : ScannerState} {q sp x : SurfPos} (hq : ScannerSurfCorr p q)
    (hpk : p.peek? = some '%') (h : scanDirective p = .ok s') (hs : ScannerSurfCorr s' sp)
    (hx : SLDirective q x) : skipSep sp = skipSep x := by
  obtain ⟨d, hsd, hd, hbrk, -⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDirective_trace p q hq hpk s' h
  obtain rfl := ScannerSurfCorr_unique hs hd
  obtain ⟨z, hz⟩ : ∃ z, SBComment sp z := by
    obtain ⟨cs, col⟩ := sp
    rcases hbrk with h | ⟨ch, r, h, hb⟩ <;> simp only at h <;> subst h
    · exact ⟨_, .eof col⟩
    · rcases (by simpa [isLineBreak_iff, isLineBreakProp, isLineFeedProp, isCarriageReturnProp] using hb : ch = '\n' ∨ ch = '\r') with rfl | rfl
      · exact ⟨_, .break _ _ (.lf r col)⟩
      · exact ⟨_, .break _ _ (.cr r col)⟩
  have hc : SSLComments sp z := .withComment _ _ _ (.noSep _ _ hz) (.nil _)
  rw [directive_end hx, ← directive_end (L4YAML.Proofs.StreamAccum.scannedDirective_toSL hsd hbrk hc), sslComments_skip hc]

lemma RunRest.star {y : Bool} {x a : SurfPos} {e : List Event} (h : RunRest y x a e) :
    TStar TLDirective x a e := by
  rcases h with h | ⟨-, h⟩
  · exact tstar_map (fun _ _ _ h => h.1) h
  · exact (run_star h).1

/-- One line off the rest of a run, `y'` the `%YAML` flag behind it. -/
lemma RunRest.uncons {y y' : Bool} {x a : SurfPos} {e : List Event} (h : RunRest y x a e)
    (hx : Hd (fun ch _ => ch = '%') x) (ha : Hd (fun ch _ => ch = '-') a)
    (hy : (YamlHead x → y = false ∧ y' = true) ∧ (¬ YamlHead x → y' = y)) :
    ∃ z e', SLDirective x z ∧ RunRest y' z a e' ∧ skipSep z = z ∧ z.col = 0 := by
  have k : ∃ z e', SLDirective x z ∧ RunRest y' z a e' := by
    rcases h with h | ⟨rfl, h⟩
    · cases h with
      | nil => exact (hx.clash ha fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
      | cons _ z _ _ e' h t => exact ⟨z, e', h.1.1, .inl t⟩
    · cases h with
      | plain _ _ _ h => cases h with | mk _ z _ _ e' h t => exact ⟨z, e', h.1.1, .inl t⟩
      | yaml _ b z _ e₁ e₂ e₃ h₁ h₂ h₃ =>
        cases h₁ with
        | nil => exact ⟨z, e₃, h₂.1.1, .inl h₃⟩
        | cons _ w _ _ e' h t =>
          exact ⟨w, _, h.1.1, .inr ⟨hy.2 h.2, .yaml _ _ _ _ _ _ _ t h₂ h₃⟩⟩
  obtain ⟨z, e', hd, hr⟩ := k
  have hh := dirs_head hr.star ha
  refine ⟨z, e', hd, hr, pct_dash_stop hh, (directive_shape hd).resolve_right fun hn => ?_⟩
  obtain ⟨ch, r, col, rfl, h⟩ := hh
  exact hn _ (.mk _ _ _ (by rcases h with rfl | rfl <;> (unfold isNbChar; decide)))

lemma dashes {a b : SurfPos} (h : SCDirectivesEnd a b) : Hd (fun ch _ => ch = '-') a := by
  cases h; exact ⟨_, _, _, rfl, rfl⟩

/-- A directive read by the scanner from the prolog, on the derivation: the run's rest behind it. -/
lemma pending_step {s p s' : ScannerState} {sp q sq : SurfPos} (hr : Reading s sp) (hq : skipSep sp = q)
    (hsy : p.seenYamlDirective = s.seenYamlDirective)
    (hcq : ScannerSurfCorr p q) (hpk : p.peek? = some '%') (h : scanDirective p = .ok s')
    (hs : ScannerSurfCorr s' sq) : Pending s'.seenYamlDirective sq := by
  obtain ⟨r, hr0⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hcq hpk
  have hhd : Hd (fun ch _ => ch = '%') q := ⟨_, _, _, hr0, rfl⟩
  have hy := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDirective_yamlFlag p q hcq hpk s' h
  rw [hsy] at hy
  obtain ⟨a, b, m, f, e₁, e₂, ev, hrun, hd, hb, hch, hf⟩ : ∃ a b m f e₁ e₂ ev,
      RunRest s.seenYamlDirective q a e₁ ∧ SCDirectivesEnd a b ∧ TLExplicitBody b m e₂ ∧ Chain false m f ev ∧ f.chars = [] := by
    cases hd : s.directivesPresent with
    | true =>
      obtain ⟨a, b, m, f, e₁, e₂, ev, -, h⟩ := hr.2 hd
      exact ⟨a, b, m, f, e₁, e₂, ev, hq ▸ h⟩
    | false =>
      obtain ⟨hy0, m, f, ev, hf, hch, hm⟩ := hr.1 hd
      have H := chain_head docDet hch hf
      rw [← hm, hq] at H
      cases H with
      | done hp _ => exact (hhd.ne_nil hp).elim
      | suffix _ _ _ hs => exact (hhd.clash (suffix_hd hs).2 fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
      | explicit _ _ _ hs => exact (hhd.clash (explicit_hd hs).2 fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
      | bare _ _ _ _ _ _ _ _ _ hh => exact (hhd.clash hh fun _ _ p q => q.2 p).elim
      | directive m' _ ev' hs ht _ =>
        cases hs with
        | mk _ a b _ eD eB hr hd hb => exact ⟨a, b, m', f, eD, eB, ev', .inr ⟨hy0, hr⟩, hd, hb, ht, hf⟩
  obtain ⟨z, e', hdz, hrz, hz, h0⟩ := hrun.uncons hhd (dashes hd) hy
  have hsk := (directive_step hcq hpk h hs hdz).trans hz
  exact ⟨a, b, m, f, e', e₂, ev, by rw [hsk]; exact h0, by rw [hsk]; exact hrz, hd, hb, hch, hf⟩

/-! ## The seed, a `...`, and the induction -/

lemma seed_down (i : String) : (scanSeed i).directivesPresent = false := by
  unfold scanSeed; split <;> simp [ScannerState.consumeBOM, ScannerState.advance, ScannerState.emit, ScannerState.mk'] <;> (repeat' split) <;> rfl

lemma seed_fresh {i : String} {sp : SurfPos} (m : ∃ ev, TraceOf i ev) (hs : ScannerSurfCorr (scanSeed i) sp) :
    Fresh sp := by
  obtain ⟨ev, col, h⟩ := m
  obtain ⟨s₀, hpre, k⟩ := stream_chain h
  have hch := k (.nil false _)
  refine ⟨s₀, _, _, rfl, hch, ?_⟩
  have h0 : ScannerSurfCorr ((ScannerState.mk' i).emit .streamStart) ⟨i.toList, 0⟩ := by
    have h := initial_corr i i.toList (chars_from_zero_toList i)
    exact ⟨h.chars_from, h.col_eq, h.end_eq, h.input_prefix, h.indent_cols_nonneg, h.line_col⟩
  unfold scanSeed at hs
  split at hs
  · rename_i hpk
    have hmore := L4YAML.Proofs.ScannerCoupling.peek_some_hasMore _ _ hpk
    obtain ⟨rest, hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars _ _ '\uFEFF' h0 hpk
    simp only at hr
    rw [hr] at h0 hpre
    obtain ⟨sp', hc, hcol⟩ := L4YAML.Proofs.ScalarCoupling.consumeBOM_corr _ rest h0 hmore hr
    have ha := advance_non_newline_corr _ '\uFEFF' rest h0 hmore (by decide) (by decide)
    obtain rfl := ScannerSurfCorr_unique hs hc
    have hrest : sp.chars = rest := CharsFromOffset_unique hc.chars_from ha.chars_from
    obtain ⟨cs, cl⟩ := sp
    simp only at hrest hcol; subst hrest hcol
    cases hpre with
    | bom _ _ _ hg => exact gstar_slComment_skip hg
    | comments _ _ hg =>
      refine (chain_noBom docDet hch rfl ?_).elim
      rw [← gstar_slComment_skip hg]; exact ⟨'\uFEFF', cs, 0, by simp +decide [skipSep, skip], rfl⟩
  · rename_i hpk
    obtain rfl := ScannerSurfCorr_unique hs h0
    generalize i.toList = cs at h0 hpre
    cases hpre with
    | comments _ _ hg => exact gstar_slComment_skip hg
    | bom rest _ _ hg => exact absurd (L4YAML.Proofs.Acceptance.peek_of_corr h0).1 hpk

/-- A step that leaves `allowDirectives` up is a `...` or a directive. -/
lemma step_up {s t : ScannerState} (h : scanNextToken s = .ok (some t)) (ha : t.allowDirectives = true) :
    ∃ p c, scanNextToken_preprocess s = .ok (some (p, c)) ∧
      ((atDocumentEnd p = true ∧ scanDocumentEnd p = .ok t) ∨ (c = '%' ∧ scanDirective p = .ok t)) := by
  obtain ⟨p, c, hpre, harm⟩ := L4YAML.Tests.Guards.PositionalStepProofs.step_arms h
  refine ⟨p, c, hpre, ?_⟩
  have hlow : (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf p).allowDirectives = false := by
    unfold L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf; split <;> simp_all
  rcases harm with h | hf | hb | ⟨-, hc⟩
  · unfold scanNextToken_dispatchStructural at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals first | (cases h; done) | simp only [Except.ok.injEq, Option.some.injEq] at h; subst h
    · rw [(L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p).2.2.1] at ha; cases ha
    · exact .inl ⟨by simp_all, ‹_›⟩
    · exact .inr ⟨by simp_all, ‹_›⟩
  · rw [L4YAML.Proofs.ScannerAllowDirectives.dispatchFlowIndicators_preserves_allowDirectives hf, hlow] at ha; cases ha
  · rw [L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives hb, hlow] at ha; cases ha
  · rw [L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ hc, hlow] at ha; cases ha

/-- **The prolog's reading**: at every state of a scan of a string of the language where a directive may
stand, the derivation read from the cursor. -/
lemma reading_of_prefix {i : String} {s : ScannerState} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s)
    (ha : s.allowDirectives = true) {sp : SurfPos} (hs : ScannerSurfCorr s sp) : Reading s sp := by
  induction path generalizing sp with
  | seed =>
    exact ⟨fun hd => ⟨seen_down .seed hd, seed_fresh m hs⟩, fun h => by rw [seed_down] at h; cases h⟩
  | @step s t path h ih =>
    obtain ⟨p, c, hpre, harm⟩ := step_up h ha
    obtain ⟨sp0, h0⟩ := corr_of_prefix path
    obtain ⟨q, hq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp0 h0 p c hpre
    rcases harm with ⟨hat, he⟩ | ⟨rfl, hd⟩
    · have hdp := L4YAML.Proofs.ScanStrictCoupling.scanDocumentEnd_result_dp he
      refine ⟨fun hd => ⟨seen_down (path.step h) hd, ?_⟩, fun hd => by rw [hdp] at hd; cases hd⟩
      have hin : p.input = i :=
        (L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (L4YAML.Tests.Guards.OwedHere.input_of_prefix path)
      obtain ⟨rest, hch, hc0⟩ := atDocumentEnd_chars p q hq hat
      obtain ⟨pre, hpq, -⟩ := hq.input_prefix
      have hfol : isMarkerFollower rest := by
        have h3 := L4YAML.Proofs.StreamAccum.atDocumentEnd_follower hat
        rw [peekAt_of_corr hq 3, hch] at h3
        cases rest with
        | nil => trivial
        | cons c r =>
          exact (by simpa [isBlankBool, isWhiteSpace_iff, isLineBreak_iff] using h3 : isWhiteSpaceProp c ∨ isLineBreakProp c)
      obtain ⟨f, hf, hmk⟩ := L4YAML.Tests.Guards.OwedHere.traceOf_marker m (hin ▸ hpq)
        ((hq.line_col pre hpq).2.2.1 (hq.col_eq ▸ hc0)) (by rw [hch]; exact .documentEnd rest hfol)
      obtain ⟨sr, hde, hcr⟩ := L4YAML.Proofs.StructureProduction.scanDocumentEnd_prod p q hq rest hch hc0 t he
      obtain rfl := ScannerSurfCorr_unique hs hcr
      cases hde with
      | mk r =>
        rcases hmk with ⟨_, _, _, _, h, -⟩ | ⟨r', m', _, h, hsl, hch⟩
        · cases h
        · simp only [List.cons.injEq, true_and] at h; subst h
          exact ⟨m', f, _, hf, hch, sslComments_skip hsl⟩
    · have hp : p.allowDirectives = true := L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hd
      have hdt := L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd
      obtain ⟨hsk, r, hr⟩ := landing_skip h0 hpre hq
      have hq1 : skipSep q = q := pct_dash_stop ⟨_, _, _, hr, .inl rfl⟩
      have hR := ih ((L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives s p _ hpre).symm.trans hp) h0
      refine ⟨fun hn => absurd (hdt.symm.trans hn) (by decide), fun _ => pending_step hR (hsk.trans hq1)
        (L4YAML.Proofs.ScanStrictCoupling.preprocess_some_seenYamlDirective hpre) hq
        (L4YAML.Proofs.StreamAccum.preprocess_some_peek hpre) hd hs⟩

end L4YAML.Tests.Guards.PrologReading
