import L4YAML.Parser.TokenParser
import L4YAML.Proofs.Serialization.ParseCheckFrom

/-!
# A stream refused with `duplicateTagDirective` fails the state check (item 841)

`prepareDocumentState` is the one place the parser raises `duplicateTagDirective` (constructor 11):
the eighteen node functions never return it (`Node.all_ok`, `ParseRaised`'s walk with that constructor
removed).  At the refusal the directive run the parser just read holds one handle twice, so the
checker's pending handles are not `Nodup`, and a pending list that is not `Nodup` never passes
`.declareTag`'s `¬ TagHandleDeclared`, at the next `---` or at the end (`runToks_dup`).  The documents
in front of the refused one were accepted, so the checker reaches the run with nothing pending
(`parseDocument_cf`).  `refused`: `checkFrom {} (tokenEvents ts) = false`.
-/

namespace L4YAML.Tests.Guards.DuplicateTagDirectiveRefused
open L4YAML L4YAML.TokenParser

namespace Node

/-- Any constructor but `duplicateTagDirective`. -/
def Raised : ScanError → Prop
  | .duplicateTagDirective .. => False
  | _ => True

/-- Every error of `r` is `Raised`.  A class, so the walk finds a callee's lemma by instance. -/
class Ok {α : Type} (r : Except ScanError α) : Prop where
  ok : ∀ e, r = .error e → Raised e

lemma ok_ok {α : Type} (a : α) : Ok (Except.ok a : Except ScanError α) := ⟨fun _ h => by cases h⟩
lemma ok_pure {α : Type} (a : α) : Ok (pure a : Except ScanError α) := ok_ok a
lemma ok_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Ok f) (hg : ∀ a, Ok (g a)) : Ok (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a).ok e h
lemma ok_err {α : Type} {e : ScanError} (h : Raised e) : Ok (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => by cases h'; exact h⟩
lemma ok_throw {α : Type} {e : ScanError} (h : Raised e) : Ok (throw e : Except ScanError α) := ok_err h
lemma ok_of_eq {α β : Type} {r : Except ScanError α} {e : ScanError} (h : r = .error e) (hr : Ok r) :
    Ok (Except.error e : Except ScanError β) := ok_err (hr.ok e h)

/-- A `for` over a list: the body's errors are the loop's. -/
lemma ok_forIn_list {α β : Type} (f : α → β → Except ScanError (ForInStep β)) (hf : ∀ a b, Ok (f a b)) :
    ∀ (l : List α) (init : β), Ok (forIn l init f)
  | [], init => by rw [List.forIn_nil]; exact ok_pure _
  | a :: l, init => by
    rw [List.forIn_cons]
    refine ok_bind (hf a init) fun r => ?_
    cases r with
    | done b => exact ok_pure _
    | yield b => exact ok_forIn_list f hf l b

/-- A `for` over a range. -/
lemma ok_forIn {β : Type} {r : Std.Legacy.Range} {init : β} {f : Nat → β → Except ScanError (ForInStep β)}
    (hf : ∀ a b, Ok (f a b)) : Ok (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact ok_forIn_list f hf _ _

open Lean Elab Term Meta in
elab "tdok_type% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[mkAppN (mkConst c) xs])

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "tdok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 2 do throwError "tdok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "tdok_have: no `have`"
  let isJp ← forallTelescope t fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)
  unless isJp do
    return [← g.replaceTargetDefEq (mkApp okf (b.instantiate1 v))]
  let hT ← forallTelescope t fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[(mkAppN v xs).headBeta])
  let g1 ← mkFreshExprSyntheticOpaqueMVar hT
  let newT ← withLocalDeclD n t fun jp => do
    let hjpT ← forallTelescope t fun xs _ => do mkForallFVars xs (← mkAppM ``Ok #[mkAppN jp xs])
    mkForallFVars #[jp] (← mkArrow hjpT (mkApp okf (b.instantiate1 jp)))
  let g2 ← mkFreshExprSyntheticOpaqueMVar newT
  g.assign (mkApp2 g2 v g1)
  return [g1.mvarId!, g2.mvarId!]

/-- One step per shape of the term under `Ok`, to the end: a result, a bind, a loop, a branch, a callee. -/
macro "tdokw" : tactic => `(tactic| (
  repeat' first
    | tdok_have
    | (with_reducible exact ok_ok _)
    | (with_reducible exact ok_pure _)
    | ((with_reducible refine ok_err ?_) <;> exact True.intro)
    | ((with_reducible refine ok_throw ?_) <;> exact True.intro)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply ok_bind)
    | (with_reducible apply ok_forIn)
    | intro _
    | split))

instance expect_ok : tdok_type% ParseState.expect := by
  intros; unfold ParseState.expect; tdokw
instance parseNodeProperties_ok : tdok_type% parseNodeProperties := by
  intros; unfold parseNodeProperties; tdokw
instance validateNodeProps_ok : tdok_type% validateNodeProps := by
  intros; unfold validateNodeProps; tdokw

/-- The claim for the eighteen functions of the `mutual` block at one fuel. -/
structure AllOk (fuel : Nat) : Prop where
  node : ∀ ps, Ok (parseNode ps fuel)
  content : ∀ ps props b, Ok (parseNodeContent ps fuel props b)
  bseq : ∀ ps, Ok (parseBlockSequence ps fuel)
  bseqLoop : ∀ ps items, Ok (parseBlockSequenceLoop ps fuel items)
  iseq : ∀ ps, Ok (parseImplicitBlockSequence ps fuel)
  iseqLoop : ∀ ps items, Ok (parseImplicitBlockSequenceLoop ps fuel items)
  bmap : ∀ ps, Ok (parseBlockMapping ps fuel)
  entryValue : ∀ ps b l c, Ok (parseBlockMappingEntryValue ps fuel b l c)
  keyEntry : ∀ ps i, Ok (handleBlockMappingKeyEntry ps fuel i)
  valueEntry : ∀ ps i, Ok (handleBlockMappingValueEntry ps fuel i)
  bmapLoop : ∀ ps pairs, Ok (parseBlockMappingLoop ps fuel pairs)
  fseq : ∀ ps, Ok (parseFlowSequence ps fuel)
  fseqLoop : ∀ ps items, Ok (parseFlowSequenceLoop ps fuel items)
  fmap : ∀ ps, Ok (parseFlowMapping ps fuel)
  fmapValue : ∀ ps p k, Ok (parseFlowMappingValue ps fuel p k)
  explicitKey : ∀ ps, Ok (parseExplicitKey ps fuel)
  fmapLoop : ∀ ps pairs, Ok (parseFlowMappingLoop ps fuel pairs)
  single : ∀ ps, Ok (parseSinglePairMapping ps fuel)

/-! The six functions that pass their fuel on unchanged: from their callees at the same fuel. -/

lemma content_ok {fuel : Nat} (_ : ∀ ps, Ok (parseBlockSequence ps fuel)) (_ : ∀ ps, Ok (parseBlockMapping ps fuel))
    (_ : ∀ ps, Ok (parseImplicitBlockSequence ps fuel)) (_ : ∀ ps, Ok (parseFlowSequence ps fuel))
    (_ : ∀ ps, Ok (parseFlowMapping ps fuel)) (ps : ParseState) (props : NodeProperties) (b : Bool) :
    Ok (parseNodeContent ps fuel props b) := by
  unfold parseNodeContent; tdokw
lemma entryValue_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) (b : Bool) (l c : Nat) :
    Ok (parseBlockMappingEntryValue ps fuel b l c) := by
  unfold parseBlockMappingEntryValue; tdokw
lemma keyEntry_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel))
    (_ : ∀ ps b l c, Ok (parseBlockMappingEntryValue ps fuel b l c)) (ps : ParseState) (i : Nat) :
    Ok (handleBlockMappingKeyEntry ps fuel i) := by
  unfold handleBlockMappingKeyEntry; tdokw
lemma valueEntry_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) (i : Nat) :
    Ok (handleBlockMappingValueEntry ps fuel i) := by
  unfold handleBlockMappingValueEntry; tdokw
lemma fmapValue_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) (p : YamlPath) (k : String) :
    Ok (parseFlowMappingValue ps fuel p k) := by
  unfold parseFlowMappingValue; tdokw
lemma explicitKey_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) :
    Ok (parseExplicitKey ps fuel) := by
  unfold parseExplicitKey; tdokw

/-- The joint induction on fuel. -/
lemma all_ok : ∀ fuel, AllOk fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have node : ∀ ps, Ok (parseNode ps 0) := by intro ps; unfold parseNode; tdokw
    have bseq : ∀ ps, Ok (parseBlockSequence ps 0) := by intro ps; unfold parseBlockSequence; tdokw
    have iseq : ∀ ps, Ok (parseImplicitBlockSequence ps 0) := by intro ps; unfold parseImplicitBlockSequence; tdokw
    have bmap : ∀ ps, Ok (parseBlockMapping ps 0) := by intro ps; unfold parseBlockMapping; tdokw
    have fseq : ∀ ps, Ok (parseFlowSequence ps 0) := by intro ps; unfold parseFlowSequence; tdokw
    have fmap : ∀ ps, Ok (parseFlowMapping ps 0) := by intro ps; unfold parseFlowMapping; tdokw
    have entryValue := fun ps b l c => entryValue_ok node ps b l c
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok bseq bmap iseq fseq fmap
        bseqLoop := by intros; unfold parseBlockSequenceLoop; tdokw
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; tdokw
        keyEntry := keyEntry_ok node entryValue
        valueEntry := valueEntry_ok node
        bmapLoop := by intros; unfold parseBlockMappingLoop; tdokw
        fseqLoop := by intros; unfold parseFlowSequenceLoop; tdokw
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        fmapLoop := by intros; unfold parseFlowMappingLoop; tdokw
        single := by intros; unfold parseSinglePairMapping; tdokw }
  | succ n ih =>
    have n_node := ih.node
    have n_content := ih.content
    have n_bseqLoop := ih.bseqLoop
    have n_iseqLoop := ih.iseqLoop
    have n_keyEntry := ih.keyEntry
    have n_valueEntry := ih.valueEntry
    have n_bmapLoop := ih.bmapLoop
    have n_fseqLoop := ih.fseqLoop
    have n_fmapValue := ih.fmapValue
    have n_explicitKey := ih.explicitKey
    have n_fmapLoop := ih.fmapLoop
    have n_single := ih.single
    have node : ∀ ps, Ok (parseNode ps (n + 1)) := by intro ps; unfold parseNode; tdokw
    have bseq : ∀ ps, Ok (parseBlockSequence ps (n + 1)) := by intro ps; unfold parseBlockSequence; tdokw
    have iseq : ∀ ps, Ok (parseImplicitBlockSequence ps (n + 1)) := by
      intro ps; unfold parseImplicitBlockSequence; tdokw
    have bmap : ∀ ps, Ok (parseBlockMapping ps (n + 1)) := by intro ps; unfold parseBlockMapping; tdokw
    have fseq : ∀ ps, Ok (parseFlowSequence ps (n + 1)) := by intro ps; unfold parseFlowSequence; tdokw
    have fmap : ∀ ps, Ok (parseFlowMapping ps (n + 1)) := by intro ps; unfold parseFlowMapping; tdokw
    have entryValue := fun ps b l c => entryValue_ok node ps b l c
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok bseq bmap iseq fseq fmap
        bseqLoop := by intros; unfold parseBlockSequenceLoop; tdokw
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; tdokw
        keyEntry := keyEntry_ok node entryValue
        valueEntry := valueEntry_ok node
        bmapLoop := by intros; unfold parseBlockMappingLoop; tdokw
        fseqLoop := by intros; unfold parseFlowSequenceLoop; tdokw
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        fmapLoop := by intros; unfold parseFlowMappingLoop; tdokw
        single := by intros; unfold parseSinglePairMapping; tdokw }

instance parseNode_ok : tdok_type% parseNode := fun ps fuel => (all_ok fuel).node ps

end Node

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
    have hn : ∀ fuel e', parseNode ps₁ fuel = .error e' → e'.ctorIdx ≠ 11 := fun fuel e' h' h11 => by
      have := (Node.parseNode_ok ps₁ fuel).ok e' h'
      cases e' <;> first | exact this.elim | exact absurd h11 (Nat.ne_of_beq_eq_false rfl)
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
  have hk : Node.Ok (prepareDocumentState ps) := by
    unfold prepareDocumentState
    simp only [hu, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    tdokw
  have := hk.ok e h
  revert this he
  cases e <;> intro he this <;> first | exact this.elim | exact absurd he (Nat.ne_of_beq_eq_false rfl)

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
