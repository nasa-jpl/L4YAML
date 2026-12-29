/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedStart
public import L4YAML.Proofs.Scanner.StepFacts

/-!
# The scanner facts of item 906, at the premises that asked for them

`L4YAML.Proofs.StepFacts` states three facts of a scanner step along `ScanPrefix`.  Here each is put against
the premise of the test tree it was asked for:

* `start_behind_indicator_of_prefix`: item 900's `start_behind_indicator` without its offset premise;
* `surf_col_behind_indicator`, `surf_col_behind_value`: the cursor's column against the top indentation
  level, the scanner half of `cursor_alias`'s `hi` and `hv` (the levels' top width against `currentIndent`,
  and `parkOf` against the last token, are `OwedAliasBridges`' `topWidth_eq` and `park_last`);
* `alias_levels`, `alias_levels_kept`: the levels behind an alias, `cursor_alias`'s `hL` (item 898's `hN` and
  `hT` asked more and were false);
* `alias_key_saved`: `cursor_alias`'s `hK`, at the preprocessed column (`OwedAliasBridges.surf_preprocess`: the
  column of `skipSep (surf i s)`).
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedStepFacts
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs StepFacts

/-- The two tables of widths agree. -/
lemma indicator_eq (t : YamlToken) : OwedStart.indicator t = StepFacts.indicator t := by
  cases t <;> rfl

/-- **Item 900's `start_behind_indicator`, its offset premise discharged.** -/
lemma start_behind_indicator_of_prefix {a : Arm} (hm : a ∈ OwedStart.content) {i : String}
    {s p s' : ScannerState} {c : Char} (path : ScanPrefix i s) (hO : Owed i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s') {L₀ : List PT} {v : PT} {wd : Nat}
    (hl : s.tokens.toList = L₀ ++ [v]) (hw : OwedStart.indicator v.val = some wd) : Field.start.Holds i s' :=
  OwedStart.start_behind_indicator hm path hO hpre ha hl hw
    (offset_behind_indicator path hl (by rw [← indicator_eq]; exact hw)).1

/-- **`hi`, scanner half**: behind `-` or `?` outside flow the cursor is one past the top indentation level. -/
lemma surf_col_behind_indicator {i : String} {s : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val = .blockEntry ∨ v.val = .key) :
    ((surf i s).col : Int) = s.currentIndent + 1 := by
  have hb : v ∈ s.tokens.back? := by rw [← Array.getLast?_toList, hl]; simp
  have h1 := (offset_behind_indicator path hl (wd := 1) (by rcases hv with h | h <;> rw [h] <;> rfl)).2.2
  have h2 := (atIndent_of_prefix path hf v hb (by rcases hv with h | h <;> rw [h] <;> rfl)).2.2
    (by rcases hv with h | h <;> rw [h] <;> simp)
  show (s.col : Int) = _
  omega

/-- **`hv`, scanner half**: behind `:` outside flow the cursor is past the top indentation level. -/
lemma surf_col_behind_value {i : String} {s : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val = .value) :
    s.currentIndent + 1 ≤ ((surf i s).col : Int) := by
  have hb : v ∈ s.tokens.back? := by rw [← Array.getLast?_toList, hl]; simp
  have h1 := (offset_behind_indicator path hl (wd := 1) (by rw [hv]; rfl)).2.2
  have h2 := (atIndent_of_prefix path hf v hb (by rw [hv]; rfl)).2.1
  show _ ≤ (s.col : Int)
  omega

/-- **`hN` and `hT`, as the scanner has them**: behind an alias outside flow the levels are those in front
no wider than the alias's column. -/
lemma alias_levels {i : String} {s p s' : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') :
    levelsOf s' = cutLevels p.col (levelsOf s) := by
  rw [levels_content_of_prefix path hpre hc, ite_eq_left hf]

/-- **`hN`, repaired**: the levels are kept where none in front is wider than the alias's column. -/
lemma alias_levels_kept {i : String} {s p s' : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s')
    (hw : ∀ l ∈ levelsOf s, l.width ≤ p.col) : levelsOf s' = levelsOf s := by
  rw [alias_levels path hf hpre hc]
  simpa using cutLevels_append (a := []) nofun hw

/-- **`hK`**: behind an alias a key may start, a simple key is saved at its column on its line. -/
lemma alias_key_saved {s p s' : ScannerState} (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hfl : p.flowLevel = 0) (ha : p.simpleKeyAllowed = true)
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') :
    keyOk s' = true ∧ s'.simpleKey.pos.col = p.col := by
  obtain ⟨h1, h2, h3⟩ := keySaved_alias hpre hfl ha hc
  exact ⟨by simp [keyOk, h1, h2], h3⟩

end L4YAML.Tests.Guards.OwedStepFacts
