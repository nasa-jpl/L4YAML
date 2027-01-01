module
public import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc
public import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock
public import L4YAML.Proofs.Production.PreprocessProduction

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.GrammarFlowLayout

/-- All atomic flow lexemes and separators transmit a lower bound on
the physical column. The bound belongs to the *source* outer layout,
not to a scanner state reconstructed from a successful transition. -/
lemma lit_ge {n : Nat} {ch : Char} {s m : SurfPos} (h : GLit ch s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h; simp at hs ⊢; omega

lemma dq_one_ge {n : Nat} {s m : SurfPos} (h : SNbDoubleOneLine s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | nil => exact hs
  | cons _ _ _ hch _ ih => apply ih; cases hch <;> simp_all <;> omega

lemma sq_one_ge {n : Nat} {s m : SurfPos} (h : SNbSingleOneLine s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | nil => exact hs
  | cons _ _ _ hch _ ih => apply ih; cases hch <;> simp_all <;> omega

lemma dq_break_ge {n : Nat} {s m : SurfPos} (h : SSDoubleBreak n s m) : n ≤ m.col := by
  cases h with
  | escaped _ h => cases h; exact flowLinePrefix_col ‹SFlowLinePrefix n _ m›
  | flowFold _ _ _ _ _ h => exact flowLinePrefix_col h

lemma dq_multi_ge {n : Nat} {s m : SurfPos} (h : SNbDoubleMultiLine n s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | single _ _ h => exact dq_one_ge h hs
  | multi _ _ _ _ _ _ hbreak _ ih => exact ih (dq_break_ge hbreak)

lemma sq_multi_ge {n : Nat} {s m : SurfPos} (h : SNbSingleMultiLine n s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | single _ _ h => exact sq_one_ge h hs
  | multi _ _ _ _ _ _ _ _ _ hp _ ih => exact ih (flowLinePrefix_col hp)

lemma dq_ge {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SCDoubleQuoted n c s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h with
  | mk _ _ _ hl ht hr =>
    apply lit_ge hr
    have hs' := lit_ge hl hs
    cases c <;> first | exact dq_multi_ge ht hs' | exact dq_one_ge ht hs'

lemma sq_ge {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SCSingleQuoted n c s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h with
  | mk _ _ _ hl ht hr =>
    apply lit_ge hr
    have hs' := lit_ge hl hs
    cases c <;> first | exact sq_multi_ge ht hs' | exact sq_one_ge ht hs'

lemma plain_ge {n : Nat} {c : YamlContext} {s m : SurfPos} (h : SNsPlain n c s m) (hs : n ≤ s.col) : n ≤ m.col := by
  obtain ⟨a,hfirst,hsteps⟩ := plain_steps h
  apply steps_ge hsteps
  cases hfirst <;> simp_all <;> omega

lemma alias_ge {n : Nat} {s m : SurfPos} (h : SCNsAliasNode s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h
  rename_i hplus hstop
  cases hplus
  rename_i hchar hrest
  have hh := gchar_run_col hrest
  cases hchar
  simp_all
  omega

/-- An actual source path in a *single flow span*: each atom is either a
grammar separator or one exact original significant lexical production.
This is not a parser approximation: the construction below consumes the
original mutually recursive event-annotated derivations. -/
inductive Edge (n : Nat) : SurfPos → SurfPos → Prop where
  | sep {c s m} : SSeparate n c s m → Edge n s m
  | lit {c s m} : GLit c s m → (c='[' ∨ c=']' ∨ c='{' ∨ c='}' ∨ c=',' ∨ c='?' ∨ c=':') → Edge n s m
  | plain {c s m} : SNsPlain n c s m → Edge n s m
  | dq {c s m} : SCDoubleQuoted n c s m → Edge n s m
  | sq {c s m} : SCSingleQuoted n c s m → Edge n s m
  | tag {s m} : SCNsTagProperty s m → Edge n s m
  | anchor {s m} : SCNsAnchorProperty s m → Edge n s m
  | alias {s m} : SCNsAliasNode s m → Edge n s m

lemma Edge.ge {n : Nat} {s m : SurfPos} (h : Edge n s m) (hs : n ≤ s.col) : n ≤ m.col := by
  cases h with
  | sep h => exact sep_ge h hs
  | lit h _ => exact lit_ge h hs
  | plain h => exact plain_ge h hs
  | dq h => exact dq_ge h hs
  | sq h => exact sq_ge h hs
  | tag h => have := tag_col h; omega
  | anchor h => have := anchor_col h; omega
  | alias h => exact alias_ge h hs

def Path (n : Nat) (s m : SurfPos) := GStar (Edge n) s m

lemma path_end {n : Nat} {s m : SurfPos} (h : Path n s m) (hs : n ≤ s.col) : n ≤ m.col := by
  induction h with
  | nil => exact hs
  | cons _ _ _ h _ ih => exact ih (h.ge hs)

lemma atom {n : Nat} {s m : SurfPos} (h : Edge n s m) : Path n s m := .cons _ _ _ h (.nil _)

lemma append {n : Nat} {s m f : SurfPos} (h : Path n s m) (h' : Path n m f) : Path n s f := by
  induction h with
  | nil => exact h'
  | cons _ _ _ he _ ih => exact .cons _ _ _ he (ih h')





/-- A separator has the same logical landing as its far end. Every
other original lexical edge starts on its own significant byte. -/
lemma Edge.start {n : Nat} {s m : SurfPos} (h : Edge n s m) :
    skipSep s=skipSep m ∨ skipSep s=s := by
  cases h with
  | sep h => exact .inl (sep_skip h)
  | lit h hc =>
    right; cases h; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [skipSep,skip]
  | plain h => exact .inr (skipSep_stop (contentHead_sepStop (plain_contentHead h)))
  | dq h => exact .inr (skipSep_stop (contentHead_sepStop (dq_contentHead h)))
  | sq h => exact .inr (skipSep_stop (contentHead_sepStop (sq_contentHead h)))
  | tag h => obtain ⟨_,_,rfl⟩ := tag_head h; exact .inr (by simp [skipSep,skip])
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; exact .inr (by simp [skipSep,skip])
  | alias h => obtain ⟨_,_,rfl⟩ := alias_head h; exact .inr (by simp [skipSep,skip])

/-- The complete remaining flow span gives the first actual lexical edge
with the source floor. This proof is independent of scanner success. -/
lemma path_next {n : Nat} {s f : SurfPos} (h : Path n s f) (hs : n ≤ s.col) :
    skipSep s=skipSep f ∨ ∃ r, n ≤ (skipSep s).col ∧ Edge n (skipSep s) r ∧ Path n r f := by
  induction h with
  | nil => exact .inl rfl
  | cons _ _ _ he _ ih =>
    rcases he.start with heq | heq
    · rw [heq]; exact ih (he.ge hs)
    · exact .inr ⟨_,heq.symm ▸ hs,heq.symm ▸ he,by assumption⟩

lemma flow_landing_ge {n : Nat} {s f : SurfPos} (h : Path n s f) (hs : n ≤ s.col)
    (hn : skipSep s ≠ skipSep f) : n ≤ (skipSep s).col := by
  rcases path_next h hs with hh | ⟨_,hg,_,_⟩
  · contradiction
  · exact hg

lemma Edge.suffix {n : Nat} {s m : SurfPos} (h : Edge n s m) : m.chars <:+ s.chars := by
  cases h with
  | sep h => exact sSeparate_suffix h
  | lit h _ => exact glit_suffix h
  | plain h => exact snsPlain_suffix h
  | dq h => exact scDoubleQuoted_suffix h
  | sq h => exact scSingleQuoted_suffix h
  | tag h => exact scNsTagProperty_suffix h
  | anchor h => exact scNsAnchorProperty_suffix h
  | alias h => exact scNsAliasNode_suffix h

lemma path_suffix {n : Nat} {s m : SurfPos} (h : Path n s m) : m.chars <:+ s.chars :=
  gstar_suffix (fun _ _ h => h.suffix) h






/-- Actual separators retained from the original grammar, including their
context-specific indentation production. A naked hash is never promoted to
trivia merely because skipSep would erase it. -/
abbrev SepPath (n : Nat) := GStar (fun a b => ∃ c, SSeparate n c a b)

lemma path_next_with_sep {n : Nat} {s f : SurfPos} (h : Path n s f) (hs : n ≤ s.col) :
    (skipSep s=skipSep f ∧ SepPath n s f) ∨
      ∃ r, n≤(skipSep s).col ∧ SepPath n s (skipSep s) ∧ Edge n (skipSep s) r ∧ Path n r f := by
  induction h with
  | nil => exact .inl ⟨rfl,.nil _⟩
  | cons a b z he ht ih =>
    cases he with
    | sep h =>
      have heq := sep_skip h
      rcases ih (sep_ge h hs) with ⟨heq',hsep⟩ | ⟨r,hcol,hsep,he,hr⟩
      · exact .inl ⟨heq.trans heq',.cons _ _ _ ⟨_,h⟩ hsep⟩
      · rw [heq]; exact .inr ⟨r,hcol,.cons _ _ _ ⟨_,h⟩ hsep,he,hr⟩
    | lit h hl =>
      have hs' : skipSep a=a := by cases h; rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [skipSep,skip]
      rw [hs']; exact .inr ⟨_,hs,.nil _,.lit h hl,ht⟩
    | plain h =>
      rw [skipSep_stop (contentHead_sepStop (plain_contentHead h))]
      exact .inr ⟨_,hs,.nil _,.plain h,ht⟩
    | dq h =>
      rw [skipSep_stop (contentHead_sepStop (dq_contentHead h))]
      exact .inr ⟨_,hs,.nil _,.dq h,ht⟩
    | sq h =>
      rw [skipSep_stop (contentHead_sepStop (sq_contentHead h))]
      exact .inr ⟨_,hs,.nil _,.sq h,ht⟩
    | tag h =>
      have heq : skipSep a=a := by obtain ⟨_,_,rfl⟩ := tag_head h; simp [skipSep,skip]
      rw [heq]; exact .inr ⟨_,hs,.nil _,.tag h,ht⟩
    | anchor h =>
      have heq : skipSep a=a := by obtain ⟨_,_,rfl⟩ := anchor_head h; simp [skipSep,skip]
      rw [heq]; exact .inr ⟨_,hs,.nil _,.anchor h,ht⟩
    | alias h =>
      have heq : skipSep a=a := by obtain ⟨_,_,rfl⟩ := alias_head h; simp [skipSep,skip]
      rw [heq]; exact .inr ⟨_,hs,.nil _,.alias h,ht⟩

/-- Compose original separators into one optional original flow separation.
This retains the exact indentation spaces, comment lines and inline white
run, rather than relying on the permissive skipSep mirror. -/
lemma sep_path_opt {n : Nat} {a b : SurfPos} (h : SepPath n a b) :
    GOpt (SSeparateLines n) a b := by
  induction h with
  | nil => exact .none _
  | cons a b d h _ ih =>
    obtain ⟨c,h⟩ := h
    have hs : SSeparateLines n a b := by
      cases c <;> first | exact h | exact .inline _ _ _ h
    cases ih with
    | none => exact .some _ _ hs
    | some _ hx => exact .some _ _ (L4YAML.Proofs.PreprocessProduction.SSeparateLines_trans hs hx)

lemma flow_real_separation {n : Nat} {s f : SurfPos} (h : Path n s f) (hs : n≤s.col)
    (hnot : skipSep s ≠ skipSep f) :
    GOpt (SSeparateLines n) s (skipSep s) := by
  rcases path_next_with_sep h hs with ⟨he,_⟩|⟨_,_,hsep,_,_⟩
  · contradiction
  · exact sep_path_opt hsep

end L4YAML.Tests.Guards.GrammarFlowLayout
