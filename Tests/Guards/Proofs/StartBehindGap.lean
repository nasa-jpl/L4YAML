module

public import Tests.Guards.Proofs.StartCursor

/-!
# Item 1053 — the scanner half of the cursor at the line start (`gap`), on one named premise

Capstone: `parse_iff_grammar`, through `Owed.start` (`StartBehindNode`).  At a content step behind a scalar or an
alias outside flow, `Done` reads from the cursor to the start of the step's line, that line is no comment line,
and its start replays to column 0.  `gap` is CONDITIONAL on `CommentBlank` (a `def … : Prop`: at `#` off column 0
with the comment gate open, a blank stands behind the cursor), which item 1056 owns.  Nothing is paid here.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.StartBehindGap
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Grammar
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.PreprocessProduction (SSLCommentsFrom)
open L4YAML.Proofs.ScannerCoupling (CommentOk)
open L4YAML.Proofs.CouplingBridge (ScannerSurfCorr)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.StartRestSplit L4YAML.Tests.Guards.StartBehindNode
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)

/-- The start of `p`'s line. -/
def lineStart (i : String) (p : ScannerState) : SurfPos := surfAt i (p.offset - p.col) 0

/-- A line that is no comment line. -/
def StopLine (L : SurfPos) : Prop := L.chars ≠ [] ∧ L.col = 0 ∧ ∀ y, ¬ SLComment L y

/-- The head's `blank`. -/
def blankOf (i : String) (s : ScannerState) : Bool := (charBefore i s.offset).any fun c => c == ' ' || c == '\t'

/-- A: preprocessing keeps the skip's byte, column and line. -/
lemma pre_surf {s p : ScannerState} {c : Char} (hpre : scanNextToken_preprocess s = .ok (some (p, c))) :
    ∃ k, skipToContent s = .ok k ∧ p.offset = k.offset ∧ p.col = k.col ∧ p.line = k.line ∧ k.peek? = some c := by
  obtain ⟨u, k, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have hpp := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hpre
  have huk : u.peek? = k.peek? ∧ u.offset = k.offset ∧ u.col = k.col ∧ u.line = k.line := by
    rcases hu with rfl | rfl
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨L4YAML.Proofs.ColFloor.unwindIndents_peek _ _,
        L4YAML.Proofs.ScannerCorrectness.unwindIndents_offset_eq _ _, L4YAML.Proofs.ColFloor.unwindIndents_col _ _,
        L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _⟩
  rw [L4YAML.Proofs.PendingKeySound.closeStaleExplicitKey_peek,
    L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek, huk.1] at hpp
  refine ⟨k, hsk, ?_, ?_, ?_, hpp⟩
  · rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_offset,
      L4YAML.Proofs.ScannerProgress.saveSimpleKey_offset]; exact huk.2.1
  · rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_col,
      L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_col]; exact huk.2.2.1
  · rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]; exact huk.2.2.2

/-- I: a comment run stops inside what it started on. -/
lemma star_suffix {P : SurfPos → SurfPos → Prop} (hP : ∀ a b, P a b → b.chars <:+ a.chars) {a b : SurfPos}
    (h : GStar P a b) : b.chars <:+ a.chars := by
  induction h with
  | nil => exact List.suffix_refl _
  | cons _ _ _ h1 _ ih => exact ih.trans (hP _ _ h1)

lemma break_strict {a b : SurfPos} (h : SBBreak a b) : b.chars <:+ a.chars ∧ b.chars.length < a.chars.length := by
  cases h
  · exact ⟨⟨['\r', '\n'], rfl⟩, by simp; omega⟩
  · exact ⟨⟨['\r'], rfl⟩, by simp⟩
  · exact ⟨⟨['\n'], rfl⟩, by simp⟩

lemma bcomment_suffix {a b : SurfPos} (h : SBComment a b) : b.chars <:+ a.chars ∧ (b ≠ a ∨ a.chars = []) := by
  cases h with
  | «break» _ _ h =>
    exact ⟨(break_strict h).1, .inl fun e => by have := (break_strict h).2; rw [e] at this; omega⟩
  | eof => exact ⟨List.suffix_refl _, .inr rfl⟩

lemma text_strict {a b : SurfPos} (h : SCNbCommentText a b) : b.chars <:+ a.chars ∧ b.chars.length < a.chars.length := by
  cases h with
  | mk rest col _ h =>
    have := star_suffix (P := SCommentChar) (fun a b h => by cases h; exact ⟨[_], rfl⟩) h
    exact ⟨this.trans ⟨['#'], rfl⟩, by have := this.length_le; simp at this ⊢; omega⟩

lemma lcomment_suffix {a b : SurfPos} (h : SLComment a b) : b.chars <:+ a.chars := by
  cases h with
  | mk _ _ _ h1 h2 h3 =>
    refine (bcomment_suffix h3).1.trans (List.IsSuffix.trans ?_ (L4YAML.Proofs.Serialization.TraceOf.ContentBridge.SSeparateInLine_suffix h1))
    cases h2 with
    | none => exact List.suffix_refl _
    | some _ h => exact (text_strict h).1

/-- I, H: a comment run stops inside what it started on, and moves unless it started at a line start or the end. -/
lemma from_suffix {a b : SurfPos} (h : SSLCommentsFrom a b) :
    b.chars <:+ a.chars ∧ (b ≠ a ∨ a.chars = [] ∨ a.col = 0) := by
  have hs := fun {x y : SurfPos} (h : GStar SLComment x y) => star_suffix (fun _ _ => lcomment_suffix) h
  have hlt : ∀ {x : SurfPos}, b.chars <:+ x.chars → x.chars.length < a.chars.length → b ≠ a := fun h1 h2 e => by
    have := h1.length_le; rw [e] at this; omega
  rcases h with h | ⟨-, x, y, h1, h2, h3⟩
  · cases h with
    | withComment _ s₁ _ h1 h2 =>
      cases h1 with
      | withSep x y _ g1 g2 g3 =>
        have e1 := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.SSeparateInLine_suffix g1
        have e2 : y.chars <:+ x.chars := by
          cases g2 with
          | none => exact List.suffix_refl _
          | some _ h => exact (text_strict h).1
        refine ⟨(hs h2).trans ((bcomment_suffix g3).1.trans (e2.trans e1)), ?_⟩
        cases g3 with
        | «break» _ _ g =>
          exact .inl (hlt (hs h2) (by have := (break_strict g).2; have := e2.length_le; have := e1.length_le; omega))
        | eof =>
          by_cases ha : a.chars = []
          · exact .inr (.inl ha)
          · refine .inl fun e => ha ?_
            have := (hs h2).length_le
            rw [e] at this
            exact List.length_eq_zero_iff.mp (by simpa using this)
      | noSep _ g =>
        refine ⟨(hs h2).trans (bcomment_suffix g).1, ?_⟩
        cases g with
        | «break» _ _ g => exact .inl (hlt (hs h2) (break_strict g).2)
        | eof => exact .inr (.inl rfl)
    | startOfLine _ _ h => exact ⟨hs h, .inr (.inr rfl)⟩
  · exact ⟨(hs h3).trans ((bcomment_suffix h2).1.trans (text_strict h1).1),
      .inl (hlt ((hs h3).trans (bcomment_suffix h2).1) (text_strict h1).2)⟩

lemma lineBreaks_whites (pre : List Char) : ∀ ws : List Char, (∀ x ∈ ws, isWhiteSpaceBool x = true) →
    L4YAML.Proofs.CouplingBridge.lineBreaks (pre ++ ws) = L4YAML.Proofs.CouplingBridge.lineBreaks pre := by
  refine L4YAML.Proofs.CouplingBridge.chars_snoc_induction (by simp) fun L c ih hall => ?_
  have hc : c = ' ' ∨ c = '\t' := by
    simpa [isWhiteSpaceBool, CharPredicates.isSpaceBool, CharPredicates.isTabBool] using hall c (by simp)
  rw [← List.append_assoc, L4YAML.Proofs.CouplingBridge.lineBreaks_snoc, ih fun x hx => hall x (by simp [hx])]
  rcases hc with rfl | rfl <;> simp

/-- B: the skip, read by the grammar, where it stops at no comment. -/
lemma skip_gram {i : String} {s k : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hk : skipToContent s = .ok k) (hpk : k.peek? = some c) :
    ∃ mid, ((SSLCommentsFrom (surf i s) mid ∧ mid.col = 0 ∧ (SSLComments (surf i s) mid ∨ CommentOk s)) ∨
        (mid = surf i s ∧ k.line = s.line)) ∧ GStar SSWhite mid (surf i k) ∧ mid.chars <:+ (surf i s).chars := by
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  have hki : k.input = i := (L4YAML.Proofs.TabIndentBridge.skipToContent_input s k hk).trans hi
  obtain ⟨mid, ws, sp', hm, hw, hopt, hc', hstop, -⟩ :=
    L4YAML.Proofs.PreprocessProduction.skipToContent_anyCol_prod s sp k hcorr hk
  obtain rfl := L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcorr
  obtain rfl := L4YAML.Tests.Guards.OwedHere.surf_of_corr hki hc'
  have hws : surf i k = ws := by
    rcases hstop with h | h
    · exact h
    · rw [hpk] at h; cases h
  rw [hws]
  rcases hm with ⟨h1, h2, h3, -, -⟩ | ⟨rfl, hn, -⟩
  · exact ⟨mid, .inl ⟨h1, h2, h3⟩, hw, (from_suffix h1).1⟩
  · refine ⟨_, .inr ⟨rfl, ?_⟩, hw, List.suffix_refl _⟩
    obtain ⟨w, hw1, hw2, -⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.GStar_SSWhite_chars' hw
    obtain ⟨ps, hps, -⟩ := hcorr.input_prefix
    have hks : k.input = s.input := hki.trans hi.symm
    have h1 := (hcorr.line_col ps hps).2.2.2.1
    have h2 := (hc'.line_col (ps ++ w) (by rw [hks, hps, hw1, hws]; simp)).2.2.2.1
    rw [h1, h2]; exact lineBreaks_whites ps w hw2

/-- C: blanks from column 0 up to the cursor start at the cursor's line start. -/
lemma white_lineStart {i : String} {s k : ScannerState} (path : ScanPrefix i s) (hk : skipToContent s = .ok k)
    {mid : SurfPos} (h : GStar SSWhite mid (surf i k)) (hm : mid.col = 0)
    (hsuf : mid.chars <:+ (surf i s).chars) : mid = lineStart i k := by
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  have hki : k.input = i := (L4YAML.Proofs.TabIndentBridge.skipToContent_input s k hk).trans hi
  obtain ⟨_, _, sp', -, -, -, hc', -, -⟩ :=
    L4YAML.Proofs.PreprocessProduction.skipToContent_anyCol_prod s sp k hcorr hk
  obtain rfl := L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcorr
  obtain rfl := L4YAML.Tests.Guards.OwedHere.surf_of_corr hki hc'
  obtain ⟨ws, hws, hall, hcol⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.GStar_SSWhite_chars' h
  obtain ⟨ps, hps, -⟩ := hcorr.input_prefix
  obtain ⟨pk, hpk, hpo⟩ := hc'.input_prefix
  obtain ⟨X, hX⟩ := hsuf
  rw [hi] at hps; rw [hki] at hpk
  have hpre : pk = ps ++ X ++ ws := by
    have : pk ++ (surf i k).chars = (ps ++ X ++ ws) ++ (surf i k).chars := by
      rw [← hpk, hps, ← hX, hws]; simp
    exact List.append_cancel_right this
  have hbytes : L4YAML.Proofs.CouplingBridge.listByteSize ws = ws.length := by
    clear hws hcol hpre
    induction ws with
    | nil => rfl
    | cons c r ih =>
      have hc := hall c (by simp)
      have hr := ih (fun x hx => hall x (by simp [hx]))
      have h1 : c.utf8Size = 1 := by
        have : c = ' ' ∨ c = '\t' := by
          simpa [isWhiteSpaceBool, CharPredicates.isSpaceBool, CharPredicates.isTabBool] using hc
        rcases this with rfl | rfl <;> rfl
      simp [L4YAML.Proofs.CouplingBridge.listByteSize, h1, hr] at *
      omega
  have hkc : k.col = ws.length := by
    have := hc'.col_eq; rw [hm] at hcol; omega
  have hoff : k.offset - k.col = L4YAML.Proofs.CouplingBridge.listByteSize (ps ++ X) := by
    rw [← hpo, hpre, L4YAML.Proofs.CouplingBridge.listByteSize_append, hbytes, hkc]; omega
  obtain ⟨mc, mcol⟩ := mid
  simp only at hm hws
  subst hm
  simp only [lineStart, surfAt, hoff]
  congr 1
  rw [hpk, hpre, hws]
  simpa using (L4YAML.Tests.Guards.OwedHere.dropBytes_append (ws ++ (surf i k).chars) (ps ++ X)).symm

/-- Blanks and then `c`. -/
def Lead (c : Char) (l : List Char) : Prop := ∃ ws r, l = ws ++ c :: r ∧ ∀ x ∈ ws, x = ' ' ∨ x = '\t'

lemma lead_white {c : Char} (hc : ¬(c = ' ' ∨ c = '\t')) {a b : SurfPos} (h : SSWhite a b) (hl : Lead c a.chars) :
    Lead c b.chars := by
  obtain ⟨ws, r, e, hall⟩ := hl
  cases ws with
  | nil => cases h <;> simp at e <;> exact (hc (by simp [← e.1])).elim
  | cons x xs =>
    refine ⟨xs, r, ?_, fun y hy => hall y (by simp [hy])⟩
    cases h <;> simp at e <;> exact e.2

lemma lead_whites {c : Char} (hc : ¬(c = ' ' ∨ c = '\t')) {a b : SurfPos} (h : GStar SSWhite a b) (hl : Lead c a.chars) :
    Lead c b.chars := by
  induction h with
  | nil => exact hl
  | cons _ _ _ h1 _ ih => exact ih (lead_white hc h1 hl)

/-- D: blanks and then a character that is no blank, break or `#` make no comment line. -/
lemma stop_line {mid q : SurfPos} {c : Char} (h : GStar SSWhite mid q) (hm : mid.col = 0)
    (hq : q.chars.head? = some c) (hc : ¬(c = ' ' ∨ c = '\t') ∧ ¬(c = '\n' ∨ c = '\r') ∧ c ≠ '#') : StopLine mid := by
  obtain ⟨ws, hws, hall⟩ := (let ⟨w, a, b, _⟩ := L4YAML.Proofs.Serialization.TraceOf.ContentBridge.GStar_SSWhite_chars' h; (⟨w, a, b⟩ : ∃ ws : List Char, mid.chars = ws ++ q.chars ∧ ∀ c ∈ ws, isWhiteSpaceBool c = true))
  obtain ⟨r, hr⟩ : ∃ r, q.chars = c :: r := by
    cases hq' : q.chars with
    | nil => rw [hq'] at hq; cases hq
    | cons x r => rw [hq'] at hq; simp at hq; exact ⟨r, by rw [hq]⟩
  have hl : Lead c mid.chars := ⟨ws, r, by rw [hws, hr], fun x hx => by
    simpa [isWhiteSpaceBool, CharPredicates.isSpaceBool, CharPredicates.isTabBool] using hall x hx⟩
  refine ⟨by obtain ⟨ws, r, e, -⟩ := hl; rw [e]; simp, hm, fun y hy => ?_⟩
  cases hy with
  | mk s₁ s₂ _ hsep hopt hb =>
    have h1 : Lead c s₁.chars := by
      cases hsep with
      | whites _ _ hp => exact (by cases hp with | mk _ _ h1 h2 => exact lead_whites hc.1 (.cons _ _ _ h1 h2) hl)
      | startOfLine => exact hl
    obtain ⟨ws', r', e, hall'⟩ := h1
    have hhead : ∀ x, s₁.chars.head? = some x → x ≠ '#' ∧ x ≠ '\n' ∧ x ≠ '\r' := fun x hx => by
      cases ws' with
      | nil =>
        have : x = c := by rw [e] at hx; simpa using hx.symm
        subst this
        exact ⟨hc.2.2, fun h => hc.2.1 (.inl h), fun h => hc.2.1 (.inr h)⟩
      | cons w _ =>
        have : x = w := by rw [e] at hx; simpa using hx.symm
        subst this
        rcases hall' x (by simp) with rfl | rfl <;> decide
    have h2 : s₂ = s₁ := by
      cases hopt with
      | none => rfl
      | some _ hcm => cases hcm; exact ((hhead '#' rfl).1 rfl).elim
    subst h2
    cases hb with
    | «break» _ _ hbr =>
      cases hbr
      · exact (hhead '\r' rfl).2.2 rfl
      · exact (hhead '\r' rfl).2.2 rfl
      · exact (hhead '\n' rfl).2.1 rfl
    | eof => simp at e

/-- E: the scanner's comment gate off a line start is the head's `blank`. -/
lemma text_head {a b : SurfPos} (h : SCNbCommentText a b) : a.chars.head? = some '#' := by cases h; rfl

def CommentBlank : Prop := ∀ (i : String) (s : ScannerState) (L₀ : List PT) (v : PT), ScanPrefix i s →
  s.tokens.toList = L₀ ++ [v] → v.val.isNodeBody = true → s.flowLevel = 0 →
  (surf i s).chars.head? = some '#' → CommentOk s → 0 < s.col → blankOf i s = true

/-- F (1052's invariant, one conjunct more): a content step on the line of a state behind a body starts at column 0. -/
lemma same_col {i : String} {s p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) {L₀ : List PT} {v : PT}
    (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val.isNodeBody = true) (hf : s.flowLevel = 0)
    {a : Arm} {s' : ScannerState} (hm : a ∈ OwedStart.content) (hstep : scanNextToken s = .ok (some s')) (ha : a.At p c s')
    (hline : p.line = s.line) : s.col = 0 :=
  (L4YAML.Tests.Guards.StartBehindLine.behind_body hm path hstep hpre ha hl hv hf).2 hline

/-- G: the peeked character is the surface's head. -/
lemma peek_surf {i : String} {s k : ScannerState} {c : Char} (path : ScanPrefix i s) (hk : skipToContent s = .ok k)
    (hpk : k.peek? = some c) : (surf i k).chars.head? = some c := by
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  have hki : k.input = i := (L4YAML.Proofs.TabIndentBridge.skipToContent_input s k hk).trans hi
  obtain ⟨_, _, sp', -, -, -, hc', -, -⟩ :=
    L4YAML.Proofs.PreprocessProduction.skipToContent_anyCol_prod s sp k hcorr hk
  rw [L4YAML.Tests.Guards.OwedHere.surf_of_corr hki hc', ← L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hc']
  exact hpk

/-- D2 (scanner): preprocessing crossed the rest of the node's line and whole comment lines only, and stopped on a
line that is none. -/
lemma gap (hE : CommentBlank) {i : String} {s p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) {L₀ : List PT} {v : PT}
    (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val.isNodeBody = true) (hf : s.flowLevel = 0)
    (hc : ¬(c = ' ' ∨ c = '\t') ∧ ¬(c = '\n' ∨ c = '\r') ∧ c ≠ '#') {a : Arm} {s' : ScannerState} (hm : a ∈ OwedStart.content) (hstep : scanNextToken s = .ok (some s')) (ha : a.At p c s') :
    Done (blankOf i s) (surf i s) (lineStart i p) [] ∧ StopLine (lineStart i p) ∧
      (cursorOf i (p.offset - p.col)).2 = 0 := by
  obtain ⟨k, hk, ho, hcl, hln, hpk⟩ := pre_surf hpre
  obtain ⟨mid, hm, hw, hsuf⟩ := skip_gram path hk hpk
  have hLp : lineStart i p = lineStart i k := by simp [lineStart, ho, hcl]
  rw [hLp, ho, hcl]
  rcases hm with ⟨hfrom, hm0, hgate⟩ | ⟨rfl, hsame⟩
  · have hcz := L4YAML.Tests.Guards.StartCursor.white_col path hk hw hm0 hsuf
    obtain rfl := white_lineStart path hk hw hm0 hsuf
    refine ⟨⟨rfl, ?_, ?_⟩, stop_line hw hm0 (peek_surf path hk hpk) hc, hcz⟩
    · rcases hfrom with h | ⟨hpos, a, b, h1, h2, h3⟩
      · exact .inr (.inl h)
      · rcases hgate with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr ⟨hE i s L₀ v path hl hv hf (text_head h1) h (by simpa [surf, surfAt] using hpos), _, h1, _, h2, h3⟩)
    · exact (from_suffix hfrom).2
  · have h0 : (surf i s).col = 0 := by
      simpa [surf, surfAt] using same_col path hpre hl hv hf hm hstep ha (hln.trans hsame)
    have hcz := L4YAML.Tests.Guards.StartCursor.white_col path hk hw h0 hsuf
    obtain h := white_lineStart path hk hw h0 hsuf
    rw [← h]
    exact ⟨⟨rfl, .inl rfl, .inr (.inr h0)⟩, stop_line hw h0 (peek_surf path hk hpk) hc, hcz⟩

/-- info: 'L4YAML.Tests.Guards.StartBehindGap.gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ._native.native_decide.ax_1_2,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ._native.native_decide.ax_1_3,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline._native.native_decide.ax_1_1,
 _private.L4YAML.Proofs.Production.ScalarProduction.0.L4YAML.Proofs.ScalarProduction.isPlainSafe_not_newline._native.native_decide.ax_1_2] -/
#guard_msgs in
#print axioms gap

end L4YAML.Tests.Guards.StartBehindGap
