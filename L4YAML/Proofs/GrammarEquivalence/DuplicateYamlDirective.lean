module
public import L4YAML.Proofs.GrammarEquivalence.DirectiveWithoutDocument

@[expose] public section

/-!
# `duplicateYamlDirective` at a string of the language (item 907)

The constructor has one raise, `scanYamlDirective`'s first check: a directive may stand, a `%YAML` was read
and the name the scanner collected is `YAML` (`raise_10`), so the line is a `%YAML` on the grammar's side
(`head_of_name`).  The prolog's reading (`PrologReading.reading_of_prefix`) at that state, the flag up, is
a run of directives that are no `%YAML`, then `---`.  So a string of the language is not refused with it:
`member_10`.
-/

namespace L4YAML.Tests.Guards.DuplicateYamlDirective
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix corr_of_prefix)
open L4YAML.Tests.Guards.PrologReading L4YAML.Tests.Guards.DirectiveSites L4YAML.Tests.Guards.DirectiveWithoutDocument

/-- `scanDirective` raises 10 where a directive may stand, a `%YAML` read, at the name `YAML`. -/
lemma raise_10 {p : ScannerState} {e : ScanError} (h : scanDirective p = .error e) (h10 : e.ctorIdx = 10) :
    p.allowDirectives = true ∧ p.seenYamlDirective = true ∧
      (collectDirectiveNameLoop p.advance "" (p.inputEnd - p.advance.offset)).1 = "YAML" := by
  have k : ∀ P : Prop, (¬ P → e.ctorIdx ≠ 10) → P := fun P f => Classical.byContradiction fun hn => f hn h10
  refine ⟨k _ fun hn => ?_, k _ fun hn => ?_, k _ fun hn => ?_⟩ <;> intro h10 <;>
    unfold scanDirective scanYamlDirective scanTagDirective at h <;>
    simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, hn] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done) | (cases h; cases h10; done) | (simp_all; done)
    | (rename_i hr; cases h; (repeat' split at hr) <;> first | (cases hr; done) | (cases hr; cases h10; done) | (simp_all; done))

lemma docEnd_ne_10 {p : ScannerState} {e : ScanError} (h : scanDocumentEnd p = .error e) : e.ctorIdx ≠ 10 := by
  intro h10
  unfold scanDocumentEnd at h
  simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; cases h10; done) | (rename_i hr; cases h; cases hr; cases h10)

/-- The scanner's name `YAML` at a `%` is the grammar's `%YAML` head. -/
lemma head_of_name {p : ScannerState} {r : List Char} (hq : ScannerSurfCorr p ⟨'%' :: r, p.col⟩)
    (hn : (collectDirectiveNameLoop p.advance "" (p.inputEnd - p.advance.offset)).1 = "YAML") :
    YamlHead ⟨'%' :: r, p.col⟩ := by
  have hc := advance_non_newline_corr p '%' r
    ⟨hq.chars_from, rfl, hq.end_eq, hq.input_prefix, hq.indent_cols_nonneg, hq.line_col⟩
    (L4YAML.Proofs.StructureProduction.corr_nonempty_has_more hq) (by decide) (by decide)
  obtain ⟨nm, x, hch, -, -, hname, hnot, -⟩ := L4YAML.Proofs.StructureProduction.collectDirectiveNameLoop_prod
    p.advance ⟨r, p.col + 1⟩ hc "" (p.inputEnd - p.advance.offset) (Nat.le_of_eq (by rw [advance_inputEnd]))
  simp only [String.toList_empty, List.nil_append] at hname hch
  obtain rfl : nm = ['Y', 'A', 'M', 'L'] := by rw [← hname, hn]; rfl
  refine ⟨x.chars, by rw [hch]; rfl, fun c hc => ?_⟩
  obtain ⟨tl, tc⟩ := x
  cases tl with
  | nil => simp at hc
  | cons d tl' =>
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    subst hc
    exact DocBridge.gnot_gchar_head_not hnot

/-- **A string of the language is not refused with `duplicateYamlDirective`** (`scans.10`). -/
lemma member_10 {i : String} {e : ScanError} (m : ∃ ev, TraceOf i ev) (h : scan i = .error e) : e.ctorIdx ≠ 10 := by
  intro h10
  have hw : ¬ Away e := by cases e <;> first | cases h10; done | exact id
  rcases member_site m (site_of_error h hw) with ⟨s, p, path, hpre, -, hr⟩ | ⟨s, p, c, -, -, -, hr⟩
  · obtain ⟨ha, hy, hn⟩ := raise_10 hr h10
    obtain ⟨sp, hs⟩ := corr_of_prefix path
    obtain ⟨q, hq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hs p _ hpre
    obtain ⟨hsk, r, rfl⟩ := landing_skip hs hpre hq
    have hys : s.seenYamlDirective = true :=
      (L4YAML.Proofs.ScanStrictCoupling.preprocess_some_seenYamlDirective hpre).symm.trans hy
    have hR := reading_of_prefix m path
      ((L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives s p _ hpre).symm.trans ha) hs
    cases hd : s.directivesPresent with
    | false => have := (hR.1 hd).1; rw [hys] at this; cases this
    | true =>
      obtain ⟨a, b, m', f, e₁, e₂, ev, -, hrr, he, -⟩ := hR.2 hd
      rw [hys, hsk, pct_dash_stop ⟨_, _, _, rfl, .inl rfl⟩] at hrr
      rcases hrr with hrr | ⟨hf, -⟩
      · cases hrr with
        | nil => cases he
        | cons _ _ _ _ _ hh _ => exact hh.2 (head_of_name hq hn)
      · cases hf
  · exact docEnd_ne_10 hr h10

end L4YAML.Tests.Guards.DuplicateYamlDirective
