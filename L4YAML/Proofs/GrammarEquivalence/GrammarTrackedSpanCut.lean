module
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedSpanTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginLedger

@[expose] public section
open L4YAML L4YAML.Surface
open L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.GrammarTrackedSpanTape
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Fragment)
namespace L4YAML.Tests.Guards.GrammarTrackedSpanCut

/-- One scan can only introduce an origin at the current significant byte
and current collection depth, or discharge an origin at its own colon.
All other live origins remain in the remaining derivation. -/
def Delta (depth : Nat) (q : SurfPos) (role : Role) (before after : List Origin) : Prop :=
  (∀ n ∈ after, n ∈ before ∨ (n.depth = depth ∧ n.start = q ∧ role = .fresh ∧ KeyHead q)) ∧
  (∀ n ∈ before, n ∈ after ∨ (n.depth = depth ∧ n.colon = q))

lemma Delta.same (d : Nat) (q : SurfPos) (role : Role) (xs : List Origin) : Delta d q role xs xs :=
  ⟨fun _ h => .inl h,fun _ h => .inl h⟩
lemma Delta.keep {d q role xs ys} (h : Delta d q role xs ys) (n : Origin) : Delta d q role (n::xs) (n::ys) := by
  constructor <;> intro x hx <;> rcases List.mem_cons.mp hx with rfl | hx
  · exact .inl (by simp)
  · rcases h.1 x hx with h | h
    · exact .inl (by simp [h])
    · exact .inr h
  · exact .inl (by simp)
  · rcases h.2 x hx with h | h
    · exact .inl (by simp [h])
    · exact .inr h
lemma Delta.start {d q role ys} (h : Delta d q role [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.start=q) (hr : role = .fresh) (hh : KeyHead q) : Delta d q role [] (n::ys) := by
  refine ⟨?_,fun _ h => by simp at h⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact .inr ⟨hd,hq,hr,hh⟩
  · exact h.1 x hx
lemma Delta.finish {d q role ys} (h : Delta d q role [] ys) (n : Origin)
    (hd : n.depth=d) (hq : n.colon=q) : Delta d q role [n] ys := by
  refine ⟨?_,?_⟩
  · intro x hx
    rcases h.1 x hx with h | h
    · simp at h
    · exact .inr h
  · intro x hx
    simp at hx
    subst x
    exact .inr ⟨hd,hq⟩

lemma colon_not_idle {k f : SurfPos} (h : GLit ':' k f) : skipSep k ≠ skipSep f := by
  cases h with
  | mk rest col =>
    intro h
    have he := congrArg (fun p : SurfPos => p.chars.length) h
    have hl : (skipSep ⟨rest,col+1⟩).chars.length ≤ rest.length := (skip_suffix _ _ _).length_le
    simp [skipSep,skip] at he hl
    omega




/-- Actual original implicit key heads rule out scanner indicator dispatch
at a fresh key start. They may start with ':' or '?' only as plain text. -/
lemma key_head_no_question {q : SurfPos} (h : KeyHead q)
    (hc : q.chars.head? = some '?') (hb : q.chars[1]?.all L4YAML.CharPredicates.isBlankBool = true) : False := by
  obtain ⟨chars,col⟩ := q
  cases chars with
  | nil => simp at hc
  | cons c rest =>
    simp at hc; subst c
    simp [KeyHead] at h
    obtain ⟨ctx,hctx,h⟩ := h
    simp only [ContentHead] at h
    rcases h with ⟨_,hi⟩ | ⟨_,nx,r,rfl,hs⟩ | h | h | h | h
    · exact hi (by decide)
    · simp at hb
      exact L4YAML.Proofs.StructureProduction.blank_to_not_nsChar hb (plainSafe_nsChar hs)
    all_goals simp at h



lemma no_new_at_indicator {d q role ls ts} (hd : Delta d q role ls ts)
    (h : ¬ KeyHead q) : ∀ n ∈ ts, n ∈ ls := by
  intro n hn
  rcases hd.1 n hn with he | ⟨_,_,_,he⟩
  · exact he
  · exact False.elim (h he)

/-- No key survives a comma at its own depth, because its remaining body
must be quiet there while the comma resets the entry to fresh. -/
lemma no_live_after_comma {a : List Bool} {x : Role} {ps qs : List Bool} {ls : List Origin}
    (h : ∀ n ∈ ls, QuietAt n.depth a a x .fresh ps qs) (hf : x ≠ .fresh) :
    ∀ n ∈ ls, n.depth ≠ a.length := by
  intro n hn he
  exact hf ((h n hn he.symm rfl).2 rfl)


end L4YAML.Tests.Guards.GrammarTrackedSpanCut
