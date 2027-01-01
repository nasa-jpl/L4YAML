module
import all L4YAML.Proofs.Serialization.TokenEvents
public import L4YAML.Parser.TokenParser
public import L4YAML.Proofs.Serialization.ParseCheckFrom
public import L4YAML.Proofs.GrammarEquivalence.NodeWalk

@[expose] public section

/-!
# A stream refused with `duplicateTagDirective` fails the state check (item 841)

`prepareDocumentState` is the one place the parser raises `duplicateTagDirective` (constructor 11):
the eighteen node functions never return it (`NodeWalk.all_ok` at that constructor).  At the refusal the directive run the parser just read holds one handle twice, so the
checker's pending handles are not `Nodup`, and a pending list that is not `Nodup` never passes
`.declareTag`'s `¬ TagHandleDeclared`, at the next `---` or at the end (`runToks_dup`).  The documents
in front of the refused one were accepted, so the checker reaches the run with nothing pending
(`parseDocument_cf`).  `refused`: `checkFrom {} (tokenEvents ts) = false`.
-/

namespace L4YAML.Tests.Guards.DuplicateTagDirectiveRefused
open L4YAML L4YAML.TokenParser

open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents

lemma nodup_of_reverse {l : List String} (h : l.reverse.Nodup) : l.Nodup := by
  unfold List.Nodup at h ⊢
  rw [List.pairwise_reverse] at h
  exact h.imp fun hab => Ne.symm hab

/-- A run of `.declareTag` the checker passes declares each handle once, and none the `Env` holds. -/
lemma declare_ok (env : Env) (l : List String) (h : checkFrom env (l.map .declareTag) = true) :
    l.Nodup ∧ ∀ x ∈ l, x ∉ env.tagHandles := by
  induction l generalizing env with
  | nil => exact ⟨List.nodup_nil, by simp⟩
  | cons a l ih =>
    by_cases hd : TagHandleDeclared env a
    · simp [checkFrom, hd] at h
    · simp only [List.map_cons, checkFrom, hd, ↓reduceDIte] at h
      obtain ⟨hn, hm⟩ := ih _ h
      refine ⟨List.nodup_cons.mpr ⟨fun ha => hm a ha List.mem_cons_self, hn⟩, fun x hx hxe => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hd hxe
      · exact hm x hx (List.mem_cons_of_mem _ hxe)

/-- One token keeps the pending handles or puts one in front; `---` passes only a `Nodup` list. -/
lemma stepTok_pending {s s₁ : CS} {t : YamlToken} (h : stepTok s t = some s₁) (hd : ¬ s.2.Nodup) :
    s₁.2 = s.2 ∨ ∃ x, s₁.2 = x :: s.2 := by
  cases t
  case documentStart =>
    simp only [stepTok] at h
    split at h
    · rename_i hc
      exact absurd (nodup_of_reverse (declare_ok _ _ hc).1) hd
    · cases h
  all_goals simp only [stepTok] at h
  all_goals first
    | (cases h; exact Or.inl rfl)
    | (cases h; exact Or.inr ⟨_, rfl⟩)
    | (split at h <;> first
        | (cases h; exact Or.inl rfl)
        | (split at h <;> first | (cases h; exact Or.inl rfl) | cases h)
        | cases h)

/-- Pending handles that are not `Nodup` never pass: the checker fails at the next `---` or at the end. -/
lemma runToks_dup (l : List (Positioned YamlToken)) (s s' : CS) (hd : ¬ s.2.Nodup)
    (h : runToks l s = some s') : checkFrom s'.1 (s'.2.reverse.map .declareTag) = false := by
  induction l generalizing s with
  | nil =>
    simp only [runToks, Option.some.injEq] at h
    subst h
    cases hc : checkFrom s.1 (s.2.reverse.map .declareTag) with
    | false => rfl
    | true => exact absurd (nodup_of_reverse (declare_ok _ _ hc).1) hd
  | cons t l ih =>
    simp only [runToks] at h
    cases hst : stepTok s t.val with
    | none => simp [hst] at h
    | some s₁ =>
      rw [hst] at h
      refine ih s₁ ?_ h
      rcases stepTok_pending hst hd with h1 | ⟨x, h1⟩
      · rwa [h1]
      · rw [h1]; exact fun hn => hd (List.nodup_cons.mp hn).2

/-- `parseDocument` returns 11 only out of `prepareDocumentState`. -/
lemma document_refused {ps : ParseState} {e : ScanError} (h : parseDocument ps = .error e)
    (he : e.ctorIdx = 11) : prepareDocumentState ps = .error e := by
  cases hp : prepareDocumentState ps with
  | error e' =>
    unfold parseDocument at h
    simp only [bind, Except.bind, hp] at h
    injection h with h
    rw [h]
  | ok p =>
    exfalso
    obtain ⟨dirs, ps₁⟩ := p
    have hn : ∀ fuel e', parseNode ps₁ fuel = .error e' → e'.ctorIdx ≠ 11 := fun fuel e' h' =>
      ((NodeWalk.all_ok (NodeWalk.validate_free (by decide)) fuel).node ps₁ rfl).err e' h'
    unfold parseDocument at h
    simp only [bind, Except.bind, hp] at h
    split at h
    · exact nomatch h
    · exact nomatch h
    · exact nomatch h
    · split at h
      · rename_i err hm
        injection h with h
        subst h
        exact hn _ _ hm he
      · exact nomatch h

/-- `prepareDocumentState` returns 11 only when the directive run names one handle twice. -/
lemma prepare_refused {ps : ParseState} {e : ScanError} (h : prepareDocumentState ps = .error e)
    (he : e.ctorIdx = 11) : ¬ TagDirectivesUnique (parseDirectives ps).1 := by
  intro hu
  obtain ⟨ts, hts⟩ : ∃ ts, ps.tokens = ts := ⟨_, rfl⟩
  have hd : (parseDirectives ps).2.tokens = ts := (L4YAML.Proofs.ParserWellBehaved.parseDirectives_tokens ps).trans hts
  have hk : NodeWalk.Ok 11 (fun _ => True) (prepareDocumentState ps) := by
    unfold prepareDocumentState
    simp only [hu, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    dokw0 ts
  exact hk.err e h he

/-- The refused document: the checker reaches the directive run with nothing pending, reads the
run's handles, one of them twice, and fails behind it. -/
lemma document_fails {ps : ParseState} {e : ScanError} (h : parseDocument ps = .error e)
    (he : e.ctorIdx = 11) (hsz : ps.pos ≤ ps.tokens.size) (s s' : CS) (hs0 : s.2 = [])
    (hr : runToks (seg ps.tokens ps.pos ps.tokens.size) s = some s') :
    checkFrom s'.1 (s'.2.reverse.map .declareTag) = false := by
  have hu := prepare_refused (document_refused h he) he
  generalize hpd : parseDirectives ps = pr at hu
  obtain ⟨dirs, ps_d⟩ := pr
  obtain ⟨t_d, p1, p2, -, -, -, r⟩ := parseDirectives_cf ps dirs ps_d hpd hsz
  obtain ⟨env, pend⟩ := s
  simp only at hs0
  subst hs0
  obtain ⟨pending', hr1, -, hp⟩ := r env []
  rw [seg_append _ p1 p2, runToks_append, hr1] at hr
  refine runToks_dup _ (env, pending') s' (fun hn => hu ?_) hr
  have := hp rfl
  unfold TagDirectivesUnique
  exact nodup_of_reverse (by rw [this]; exact hn)

/-- The stream loop refused with 11: the documents in front were accepted, so the checker stands at
the refused one with nothing pending. -/
lemma loop_fails (fuel : Nat) : ∀ (ps : ParseState) (docs : Array YamlDocument) (st : StreamState)
    (e : ScanError), parseStreamLoop ps docs st fuel = .error e → e.ctorIdx = 11 →
    ps.pos ≤ ps.tokens.size → ps.declaredAnchors = #[] → DirectivesClosed ps.tokens →
    TagUsesShaped ps.tokens → ∀ s s' : CS, s.2 = [] →
    runToks (seg ps.tokens ps.pos ps.tokens.size) s = some s' →
    checkFrom s'.1 (s'.2.reverse.map .declareTag) = false := by
  induction fuel with
  | zero => intro ps docs st e h; unfold parseStreamLoop at h; cases h
  | succ fuel ih =>
    intro ps docs st e h he hsz hdecl hD hT s s' hs0 hr
    unfold parseStreamLoop at h
    split at h
    · cases h
    · cases h
    · rename_i hpk
      split at h
      rename_i b ps_t htc
      rw [tryConsume_of_peek _ _ hpk] at htc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj htc
      have hlt := pos_lt_of_peek hpk
      have key := ih ps.advance docs .afterDocumentEnd e h he
        (by simp only [ParseState.advance]; omega) hdecl hD hT (s.1.reset, s.2) s' hs0
      simp only [ParseState.advance] at key
      apply key
      obtain ⟨p, hp, hv⟩ := peek_some hpk
      rw [seg_append _ (Nat.le_succ _) (by omega : ps.pos + 1 ≤ ps.tokens.size), runToks_append,
        seg_one _ hp] at hr
      simpa [runToks, hv, stepTok] using hr
    · rename_i t hpk
      split at h
      · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
      · generalize hpd : parseDocument ps = pr at h
        rcases pr with e' | ⟨doc, ps_d⟩
        · injection h with h
          subst h
          exact document_fails hpd he hsz s s' hs0 hr
        · try dsimp only at h
          obtain ⟨t_d, p1, p2, -, r_d⟩ := parseDocument_cf ps doc ps_d hpd hsz hD hT hdecl
          generalize htc : ParseState.tryConsume _ YamlToken.documentEnd = tc at h
          obtain ⟨b, ps_t⟩ := tc
          try dsimp only at h
          obtain ⟨s₁, hr₁, hs1⟩ := r_d s hs0
          rcases tryConsume_eq _ _ _ _ htc with ⟨rfl, rfl, -⟩ | ⟨rfl, hpkR, rfl⟩
          · split at h
            · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
            · have key := ih _ _ _ e h he (by simpa [t_d] using p2) rfl (by simpa [t_d] using hD)
                (by simpa [t_d] using hT) s₁ s' hs1
              simp only [t_d] at key
              apply key
              rw [seg_append _ p1 p2, runToks_append, hr₁] at hr
              exact hr
          · have hlt := pos_lt_of_peek hpkR
            simp only [t_d] at hlt
            split at h
            · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
            · obtain ⟨q, hq, hv⟩ := peek_some hpkR
              simp only [t_d] at hq hv
              have key := ih _ _ _ e h he (by simp only [ParseState.advance, t_d]; omega) rfl
                (by simpa [ParseState.advance, t_d] using hD)
                (by simpa [ParseState.advance, t_d] using hT) (s₁.1.reset, s₁.2) s' hs1
              simp only [ParseState.advance, t_d] at key
              apply key
              rw [seg_append _ p1 p2, runToks_append, hr₁,
                seg_append _ (Nat.le_succ _) (by omega : ps_d.pos + 1 ≤ ps.tokens.size)] at hr
              simp only [Option.bind_some] at hr
              rw [runToks_append, seg_one _ hq] at hr
              simpa [runToks, hv, stepTok] using hr

/-- Item 841: a token array of the scanner's two shapes that `parseStream` refuses with
`duplicateTagDirective` fails the state check. -/
lemma refused {ts : Toks} {e : ScanError} (hT : TagUsesShaped ts) (hD : DirectivesClosed ts)
    (h : parseStream ts = .error e) (he : e.ctorIdx = 11) : checkFrom {} (tokenEvents ts) = false := by
  cases hc : checkFrom {} (tokenEvents ts) with
  | false => rfl
  | true =>
    exfalso
    unfold tokenEvents at hc
    obtain ⟨s', hr, hs'⟩ := (checkFrom_go_iff ts.toList {} []).1 hc
    unfold parseStream at h
    simp only [bind, Except.bind] at h
    generalize hex : ParseState.expect _ YamlToken.streamStart "STREAM-START" = ex at h
    rcases ex with e1 | ps1
    · injection h with h
      subst h
      unfold ParseState.expect at hex
      repeat (split at hex)
      all_goals first
        | (injection hex with hex; subst hex; exact absurd he (Nat.ne_of_beq_eq_false rfl))
        | cases hex
    · try dsimp only at h
      unfold ParseState.expect at hex
      split at hex
      · rename_i t hpk
        split at hex
        · rename_i hb
          have ht : t = .streamStart := eq_of_beq hb
          subst ht
          simp only [Except.ok.injEq] at hex
          subst hex
          have hlt := pos_lt_of_peek hpk
          simp only at hlt
          obtain ⟨p, hp, hv⟩ := peek_some hpk
          simp only at hp hv
          have key := loop_fails ts.size _ #[] .initial e h he
            (by simp only [ParseState.advance]; omega) rfl hD hT ({}, []) s' rfl
          simp only [ParseState.advance] at key
          rw [key] at hs'
          · cases hs'
          · have h0 : ts.toList = seg ts 0 ts.size := by
              simp only [seg, List.drop_zero, Nat.sub_zero]
              exact (List.take_of_length_le (by simp)).symm
            rw [h0, seg_append _ (Nat.zero_le 1) (by omega : 1 ≤ ts.size), runToks_append, seg_one _ hp] at hr
            simpa [runToks, hv, stepTok] using hr
        · cases hex
      · cases hex

end L4YAML.Tests.Guards.DuplicateTagDirectiveRefused
