module
public import L4YAML.Proofs.GrammarEquivalence.ScanRaised
public import L4YAML.Proofs.GrammarEquivalence.OwedHere

@[expose] public section

/-!
# `trailingContentAfterDocEnd` at a string of the language (item 899)

`scanDocumentEnd` alone raises `trailingContentAfterDocEnd` (`ScanRaised`, the walk at `false`), at a `...`
at column 0 whose line holds, behind its blanks, a character that is neither `#` nor a break.  The grammar
reads that `...` as a document end marker (`OwedHere.traceOf_marker`) and `s-l-comments` behind it, which
starts with blanks and then a `#`, a break or the end.  So a string of the language is not refused with
it: `member_15`, off the scan's path, the marker's reading and no invariant of the scan.
-/

namespace L4YAML.Tests.Guards.ScanMarker
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed)
open L4YAML.Tests.Guards.ScanRaised L4YAML.Tests.Guards.ScanKeyUp L4YAML.Proofs.FlowSync

/-- a blank: what `skipDocEndWhitespace` passes -/
def blank (c : Char) : Bool := c == ' ' || c == '\t'

/-- What a line may hold behind its blanks in front of a comment's end: nothing, a `#`, a break. -/
def Stops (l : List Char) : Prop := ∀ c, (l.dropWhile blank).head? = some c → c = '#' ∨ c = '\n' ∨ c = '\r'

lemma stops_break {s s' : SurfPos} (h : SBComment s s') : Stops s.chars := by
  cases h with
  | «break» _ _ h => cases h <;> (intro c hc; simp [blank, List.dropWhile] at hc; simp [← hc])
  | eof => intro c hc; simp at hc

lemma stops_white {s s' : SurfPos} (h : SSWhite s s') (hs : Stops s'.chars) : Stops s.chars := by
  cases h <;> (intro c hc; exact hs c (by simpa [blank, List.dropWhile] using hc))

lemma stops_whites {s s' : SurfPos} (h : GStar SSWhite s s') (hs : Stops s'.chars) : Stops s.chars := by
  induction h with
  | nil => exact hs
  | cons _ _ _ h _ ih => exact stops_white h (ih hs)

lemma stops_text {s s' : SurfPos} (h : SCNbCommentText s s') : Stops s.chars := by
  cases h; intro c hc; simp [List.dropWhile, blank] at hc; simp [← hc]

/-- `s-b-comment` off the line start: blanks, then a `#`, a break or the end. -/
lemma stops_comment {s s' : SurfPos} : SSBComment s s' → Stops s.chars
  | .noSep _ _ hb => stops_break hb
  | .withSep _ s₁ _ _ hsep hc hb =>
    have h1 : Stops s₁.chars := match hc with
      | .none _ => stops_break hb
      | .some _ _ h => stops_text h
    match hsep with
    | .whites _ _ (.mk _ _ _ hw hr) => stops_white hw (stops_whites hr h1)
    | .startOfLine _ => h1

/-- The scanner's skip of the blanks, with fuel for the rest of the input: the first character behind them. -/
lemma skip_peek : ∀ (fuel : Nat) (s : ScannerState) (sp : SurfPos), ScannerSurfCorr s sp →
    s.inputEnd - s.offset < fuel → (skipDocEndWhitespace s fuel).peek? = (sp.chars.dropWhile blank).head?
  | 0, _, _, _, h => by omega
  | fuel + 1, s, ⟨l, col⟩, hc, hf => by
    obtain rfl : col = s.col := hc.col_eq
    have hp := peek_eq_head_of_corr hc
    unfold skipDocEndWhitespace
    cases l with
    | nil => rw [hp]; simpa using hp
    | cons c r =>
      simp only [List.head?_cons] at hp
      rw [hp]
      by_cases hw : (c == ' ' || c == '\t') = true
      · have hm := L4YAML.Proofs.StructureProduction.corr_nonempty_has_more hc
        have ha := advance_non_newline_corr s c r hc hm (by rintro rfl; simp at hw) (by rintro rfl; simp at hw)
        have hlt := L4YAML.Proofs.ScannerProgress.advance_offset_lt s hm
        simp only [hw, ↓reduceIte]
        rw [skip_peek fuel s.advance _ ha (by rw [advance_inputEnd]; omega)]
        simp [List.dropWhile, blank, hw]
      · simp only [hw, Bool.false_eq_true, ↓reduceIte]
        simp [List.dropWhile, blank, hw, hp]

/-- `scanDocumentEnd`'s check reads the marker's line: the first character behind the blanks behind `...`. -/
lemma docEnd_ok {s : ScannerState} {rest : List Char} (hc : ScannerSurfCorr s ⟨'.' :: '.' :: '.' :: rest, 0⟩)
    (hs : Stops rest) : Ok false (scanDocumentEnd s) := by
  have hu := L4YAML.Proofs.StructureCoupling.corr_of_emit .documentEnd (sc := { (unwindIndents s (-1)) with simpleKey := { possible := false } })
    (sp := ⟨'.' :: '.' :: '.' :: rest, 0⟩) (by
      have h := L4YAML.Proofs.StructureCoupling.unwindIndents_corr_exact s _ hc (-1)
      exact ⟨h.chars_from, h.col_eq, h.end_eq, h.input_prefix, h.indent_cols_nonneg, h.line_col⟩)
  have step : ∀ {t : ScannerState} {r : List Char} {n : Nat}, ScannerSurfCorr t ⟨'.' :: r, n⟩ →
      ScannerSurfCorr t.advance ⟨r, n + 1⟩ ∧ t.advance.inputEnd = t.inputEnd ∧ t.offset < t.advance.offset := by
    intro t r n h
    obtain rfl : n = t.col := h.col_eq
    have hm := L4YAML.Proofs.StructureProduction.corr_nonempty_has_more h
    exact ⟨advance_non_newline_corr t '.' r h hm (by decide) (by decide), advance_inputEnd t,
      L4YAML.Proofs.ScannerProgress.advance_offset_lt t hm⟩
  obtain ⟨h1, e1, -⟩ := step hu
  obtain ⟨h2, e2, -⟩ := step h1
  obtain ⟨h3, e3, -⟩ := step h2
  have he := e3.trans (e2.trans (e1.trans (L4YAML.Proofs.ScannerCorrectness.unwindIndents_inputEnd_eq s (-1))))
  refine ⟨fun e h => ?_⟩
  unfold scanDocumentEnd at h
  simp only [bind, Except.bind] at h
  have hp := (fun (t : ScannerState) (h3 : ScannerSurfCorr t ⟨rest, 3⟩) (he : t.inputEnd = s.inputEnd) =>
    skip_peek (s.inputEnd - t.offset + 1)
      { t with simpleKeyAllowed := true, allowDirectives := true, directivesPresent := false, definedAnchors := #[],
               explicitKeyLine := none, explicitKeyCol := -1 } ⟨rest, 3⟩
      ⟨h3.chars_from, h3.col_eq, h3.end_eq, h3.input_prefix, h3.indent_cols_nonneg, h3.line_col⟩
      (by show t.inputEnd - t.offset < _; omega)) _ h3 he
  split at h
  · cases h; trivial
  · split at h
    · cases h
    · cases h
    · split at h
      · cases h
      · rename_i c hne heq hnb
        rcases hs c (hp.symm.trans heq) with rfl | rfl | rfl
        · exact absurd rfl hne
        all_goals exact absurd (by decide) hnb


/-- **A string of the language is not refused with `trailingContentAfterDocEnd`** (`scans.15`). -/
lemma member_15 {i : String} {e : ScanError} (m : ∃ ev, TraceOf i ev) (h : scan i = .error e) :
    e.ctorIdx ≠ 15 := by
  have hok : Ok false (scan i) := by
    refine scan_ok' (I := fun s => ScanPrefix i s) i .seed (fun _ _ hs ht => .step hs ht) fun s p c hs hp hcol hat => ?_
    obtain ⟨sp0, h0⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix hs
    obtain ⟨sp, hc⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp0 h0 p c hp
    have hin : p.input = i :=
      (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (L4YAML.Tests.Guards.OwedHere.input_of_prefix hs)
    obtain ⟨chars, col⟩ := sp
    obtain ⟨rest, rfl, rfl⟩ : ∃ rest, chars = '.' :: '.' :: '.' :: rest ∧ col = 0 := atDocumentEnd_chars p _ hc hat
    obtain ⟨pre, hpre, -⟩ := hc.input_prefix
    have hfol : isMarkerFollower rest := by
      have h3 := L4YAML.Proofs.StreamAccum.atDocumentEnd_follower hat
      rw [peekAt_of_corr hc 3] at h3
      cases rest with
      | nil => trivial
      | cons c r =>
        exact (by simpa [isBlankBool, isWhiteSpace_iff, isLineBreak_iff] using h3 : isWhiteSpaceProp c ∨ isLineBreakProp c)
    obtain ⟨f, -, hm⟩ := L4YAML.Tests.Guards.OwedHere.traceOf_marker m (hin ▸ hpre)
      ((hc.line_col pre hpre).2.2.1 hcol) (.documentEnd rest hfol)
    rcases hm with ⟨_, _, _, _, hq, -, -⟩ | ⟨rest', m', _, hq, hsl, -⟩
    · cases hq
    · obtain rfl : rest = rest' := by simpa using hq
      refine docEnd_ok hc ?_
      cases hsl with
      | withComment _ _ _ hsb _ => exact stops_comment hsb
  intro h15
  have := hok.ok e h
  cases e <;> first | (simp [RaisedBut] at this; done) | cases h15

end L4YAML.Tests.Guards.ScanMarker
