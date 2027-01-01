import L4YAML.Proofs.GrammarEquivalence.DuplicateTagDirectiveRefused

/-!
# A token array passing the state check has unique `%TAG` handles in every directive run (item 1063)

`unique_of_check`: `checkFrom {} (tokenEvents ts) = true` gives `DirectiveHandlesUnique ts i d` at every
`TG ts .directives i d`, for any array, scanned or not.  `tokenEvents` holds a run's handles pending and
declares them at the next `---` or at the end; the checker refuses a handle declared twice (`declare_ok`).
The converse is false: `%TAG !a!`, scalar, `%TAG !a!`, `---`.
-/

namespace L4YAML.Tests.Guards.UniqueOfCheck
open L4YAML L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents

/-- every directive run of the array has distinct `%TAG` handles -/
def HU (ts : Toks) : Prop := ∀ i d, TG ts .directives i d → DirectiveHandlesUnique ts i d

/-- the `%TAG` handles of the directives a list starts with -/
def lead : List (Positioned YamlToken) → List String
  | [] => []
  | t :: l => match t.val with
    | .tagDirective h _ => h :: lead l
    | .versionDirective .. => lead l
    | _ => []

lemma check_tail {env : Env} {e : Event} {l : List Event} (h : checkFrom env (e :: l) = true) :
    ∃ env', checkFrom env' l = true := by
  cases e <;> simp only [checkFrom] at h
  case beginDocument => exact ⟨_, h⟩
  case endDocument => exact ⟨_, h⟩
  case defineAnchor => exact ⟨_, h⟩
  all_goals (split at h <;> first | exact ⟨_, h⟩ | cases h)

/-- behind a token that is neither a `%TAG` nor a `---`, the check goes on with the same pending handles -/
lemma go_other {t : Positioned YamlToken} {l : List (Positioned YamlToken)} {p : List String} {env : Env}
    (h1 : ∀ a b, t.val ≠ .tagDirective a b) (h2 : t.val ≠ .documentStart)
    (h : checkFrom env (go (t :: l) p) = true) : ∃ env', checkFrom env' (go l p) = true := by
  simp only [go] at h
  repeat' split at h
  all_goals first | exact check_tail h | exact ⟨_, h⟩ | exact absurd ‹_› (h1 _ _) | exact absurd ‹_› h2

lemma declare_append {l : List String} : ∀ {env : Env} {r : List Event},
    checkFrom env (l.map .declareTag ++ r) = true →
    (l.Nodup ∧ ∀ x ∈ l, x ∉ env.tagHandles) ∧ ∃ env', checkFrom env' r = true := by
  induction l with
  | nil => intro env r h; exact ⟨⟨List.nodup_nil, by simp⟩, env, h⟩
  | cons a l ih =>
    intro env r h
    by_cases hd : TagHandleDeclared env a
    · simp [checkFrom, hd] at h
    · simp only [List.map_cons, List.cons_append, checkFrom, hd, ↓reduceDIte] at h
      obtain ⟨⟨hn, hm⟩, he⟩ := ih h
      refine ⟨⟨List.nodup_cons.mpr ⟨fun ha => hm a ha List.mem_cons_self, hn⟩, fun x hx hxe => ?_⟩, he⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hd hxe
      · exact hm x hx (List.mem_cons_of_mem _ hxe)

lemma go_pending : ∀ (l : List (Positioned YamlToken)) (p : List String) (env : Env),
    checkFrom env (go l p) = true → (p.reverse ++ lead l).Nodup := by
  intro l
  induction l with
  | nil =>
    intro p env h
    have h' : checkFrom env (p.reverse.map .declareTag ++ []) = true := by simpa [go] using h
    simpa [lead] using (declare_append h').1.1
  | cons t l ih =>
    intro p env h
    cases hv : t.val with
    | tagDirective a b =>
      have := ih (a :: p) env (by simpa [go, hv] using h)
      simpa [lead, hv] using this
    | documentStart =>
      simp only [go, hv, checkFrom] at h
      simpa [lead, hv] using (declare_append h).1.1
    | versionDirective a b =>
      obtain ⟨env', h'⟩ := go_other (by simp [hv]) (by simp [hv]) h
      simpa [lead, hv] using ih p env' h'
    | _ =>
      obtain ⟨env', h'⟩ := go_other (by simp [hv]) (by simp [hv]) h
      simpa [lead, hv] using (List.nodup_append.mp (ih p env' h')).1

lemma go_suffix : ∀ (a l : List (Positioned YamlToken)) (p : List String) (env : Env),
    checkFrom env (go (a ++ l) p) = true → ∃ env' p', checkFrom env' (go l p') = true := by
  intro a
  induction a with
  | nil => intro l p env h; exact ⟨env, p, h⟩
  | cons t a ih =>
    intro l p env h
    rw [List.cons_append] at h
    cases hv : t.val with
    | tagDirective x y => exact ih l _ env (by simpa [go, hv] using h)
    | documentStart =>
      simp only [go, hv, checkFrom] at h
      obtain ⟨env', h'⟩ := (declare_append h).2
      exact ih l _ env' h'
    | _ =>
      obtain ⟨env', h'⟩ := go_other (by simp [hv]) (by simp [hv]) h
      exact ih l _ env' h'

lemma handles_lead {ts : Toks} {s : Sym} {i d : Nat} (h : TG ts s i d) (hs : s = .directives) :
    i ≤ d ∧ directiveHandles ts i d = lead (ts.toList.drop i) := by
  induction h with
  | @directives_nil i hn =>
    refine ⟨Nat.le_refl _, ?_⟩
    simp only [directiveHandles, Nat.sub_self, List.range'_zero, List.filterMap_nil]
    by_cases hi : i < ts.size
    · rw [List.drop_eq_getElem_cons (by simpa using hi)]
      simp only [_root_.L4YAML.Proofs.TokenGrammar.tok, Array.getElem?_eq_getElem hi, Option.map_some, Array.getElem_toList] at hn ⊢
      cases hv : ts[i].val <;> simp_all [lead, isDirective]
    · rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_lt hi)]; rfl
  | @directives_cons i j hy _ ih =>
    obtain ⟨hle, he⟩ := ih rfl
    refine ⟨by omega, ?_⟩
    have hi : i < ts.size := by
      by_cases hi : i < ts.size
      · exact hi
      · simp [_root_.L4YAML.Proofs.TokenGrammar.tok, Array.getElem?_eq_none (Nat.le_of_not_lt hi), isDirective] at hy
    have hr : List.range' i (j - i) = i :: List.range' (i + 1) (j - (i + 1)) := by
      rw [show j - i = (j - (i + 1)) + 1 by omega]; rfl
    rw [List.drop_eq_getElem_cons (by simpa using hi)]
    simp only [directiveHandles] at he ⊢
    rw [hr, List.filterMap_cons, he]
    simp only [_root_.L4YAML.Proofs.TokenGrammar.tok, Array.getElem?_eq_getElem hi, Option.map_some, Array.getElem_toList] at hy ⊢
    cases hv : ts[i].val <;> simp_all [lead, isDirective, tagDirectiveHandle]
  | _ => cases hs

/-- an array passing the state check has distinct `%TAG` handles in every directive run -/
lemma unique_of_check {ts : Toks} (h : checkFrom {} (tokenEvents ts) = true) : HU ts := by
  intro i d hd
  unfold DirectiveHandlesUnique
  rw [(handles_lead hd rfl).2]
  have h' : checkFrom {} (go (ts.toList.take i ++ ts.toList.drop i) []) = true := by
    rw [List.take_append_drop]; exact h
  obtain ⟨env', p', hc⟩ := go_suffix _ _ _ _ h'
  exact (List.nodup_append.mp (go_pending _ _ _ hc)).2.1

/-- info: 'L4YAML.Tests.Guards.UniqueOfCheck.unique_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unique_of_check

end L4YAML.Tests.Guards.UniqueOfCheck
