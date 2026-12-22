import L4YAML.Parser.TokenParser
import L4YAML.Proofs.Serialization.ParseCheckFrom
import L4YAML.Proofs.Parser.TokenGrammar
import L4YAML.Proofs.Parser.ParserWellBehaved

/-!
# `contentOnDocumentStartLine` is raised only at a block start on its `---`'s line (item 861)

`prepareDocumentState` is the one place the parser raises `contentOnDocumentStartLine` (constructor 32):
the eighteen node functions never return it (`Node.all_ok`, a third copy of `ParseRaised`'s walk, with
that constructor removed; items 833 and 841 carry the other two).  At the raise the cursor stood on a
`---`, and the token behind it is a block start on the same line (`prepare_raised`): the token grammar's
`DocStartLineOk` fails there.  The documents in front were accepted, so the array is the one the stream
began with (`parseDocument_cf`).  `raised`: on a token array of the scanner's two shapes,
`parseStream ts = .error e → e.ctorIdx = 32 → ∃ d, L4YAML.Proofs.TokenGrammar.tok ts d = some YamlToken.documentStart ∧ ¬ DocStartLineOk ts d`.
-/

namespace L4YAML.Tests.Guards.ContentOnDocStartLineUnraised
open L4YAML L4YAML.TokenParser

namespace Node

/-- Any constructor but `contentOnDocumentStartLine`. -/
def Raised : ScanError → Prop
  | .contentOnDocumentStartLine .. => False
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
elab "cdok_type% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[mkAppN (mkConst c) xs])

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "cdok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 2 do throwError "cdok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "cdok_have: no `have`"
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
macro "cdokw" : tactic => `(tactic| (
  repeat' first
    | cdok_have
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

instance expect_ok : cdok_type% ParseState.expect := by
  intros; unfold ParseState.expect; cdokw
instance parseNodeProperties_ok : cdok_type% parseNodeProperties := by
  intros; unfold parseNodeProperties; cdokw
instance validateNodeProps_ok : cdok_type% validateNodeProps := by
  intros; unfold validateNodeProps; cdokw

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
  unfold parseNodeContent; cdokw
lemma entryValue_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) (b : Bool) (l c : Nat) :
    Ok (parseBlockMappingEntryValue ps fuel b l c) := by
  unfold parseBlockMappingEntryValue; cdokw
lemma keyEntry_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel))
    (_ : ∀ ps b l c, Ok (parseBlockMappingEntryValue ps fuel b l c)) (ps : ParseState) (i : Nat) :
    Ok (handleBlockMappingKeyEntry ps fuel i) := by
  unfold handleBlockMappingKeyEntry; cdokw
lemma valueEntry_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) (i : Nat) :
    Ok (handleBlockMappingValueEntry ps fuel i) := by
  unfold handleBlockMappingValueEntry; cdokw
lemma fmapValue_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) (p : YamlPath) (k : String) :
    Ok (parseFlowMappingValue ps fuel p k) := by
  unfold parseFlowMappingValue; cdokw
lemma explicitKey_ok {fuel : Nat} (_ : ∀ ps, Ok (parseNode ps fuel)) (ps : ParseState) :
    Ok (parseExplicitKey ps fuel) := by
  unfold parseExplicitKey; cdokw

/-- The joint induction on fuel. -/
lemma all_ok : ∀ fuel, AllOk fuel := by
  intro fuel
  induction fuel with
  | zero =>
    have node : ∀ ps, Ok (parseNode ps 0) := by intro ps; unfold parseNode; cdokw
    have bseq : ∀ ps, Ok (parseBlockSequence ps 0) := by intro ps; unfold parseBlockSequence; cdokw
    have iseq : ∀ ps, Ok (parseImplicitBlockSequence ps 0) := by intro ps; unfold parseImplicitBlockSequence; cdokw
    have bmap : ∀ ps, Ok (parseBlockMapping ps 0) := by intro ps; unfold parseBlockMapping; cdokw
    have fseq : ∀ ps, Ok (parseFlowSequence ps 0) := by intro ps; unfold parseFlowSequence; cdokw
    have fmap : ∀ ps, Ok (parseFlowMapping ps 0) := by intro ps; unfold parseFlowMapping; cdokw
    have entryValue := fun ps b l c => entryValue_ok node ps b l c
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok bseq bmap iseq fseq fmap
        bseqLoop := by intros; unfold parseBlockSequenceLoop; cdokw
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; cdokw
        keyEntry := keyEntry_ok node entryValue
        valueEntry := valueEntry_ok node
        bmapLoop := by intros; unfold parseBlockMappingLoop; cdokw
        fseqLoop := by intros; unfold parseFlowSequenceLoop; cdokw
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        fmapLoop := by intros; unfold parseFlowMappingLoop; cdokw
        single := by intros; unfold parseSinglePairMapping; cdokw }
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
    have node : ∀ ps, Ok (parseNode ps (n + 1)) := by intro ps; unfold parseNode; cdokw
    have bseq : ∀ ps, Ok (parseBlockSequence ps (n + 1)) := by intro ps; unfold parseBlockSequence; cdokw
    have iseq : ∀ ps, Ok (parseImplicitBlockSequence ps (n + 1)) := by
      intro ps; unfold parseImplicitBlockSequence; cdokw
    have bmap : ∀ ps, Ok (parseBlockMapping ps (n + 1)) := by intro ps; unfold parseBlockMapping; cdokw
    have fseq : ∀ ps, Ok (parseFlowSequence ps (n + 1)) := by intro ps; unfold parseFlowSequence; cdokw
    have fmap : ∀ ps, Ok (parseFlowMapping ps (n + 1)) := by intro ps; unfold parseFlowMapping; cdokw
    have entryValue := fun ps b l c => entryValue_ok node ps b l c
    exact
      { node, bseq, iseq, bmap, fseq, fmap, entryValue
        content := content_ok bseq bmap iseq fseq fmap
        bseqLoop := by intros; unfold parseBlockSequenceLoop; cdokw
        iseqLoop := by intros; unfold parseImplicitBlockSequenceLoop; cdokw
        keyEntry := keyEntry_ok node entryValue
        valueEntry := valueEntry_ok node
        bmapLoop := by intros; unfold parseBlockMappingLoop; cdokw
        fseqLoop := by intros; unfold parseFlowSequenceLoop; cdokw
        fmapValue := fmapValue_ok node
        explicitKey := explicitKey_ok node
        fmapLoop := by intros; unfold parseFlowMappingLoop; cdokw
        single := by intros; unfold parseSinglePairMapping; cdokw }

instance parseNode_ok : cdok_type% parseNode := fun ps fuel => (all_ok fuel).node ps

end Node

open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.TokenGrammar (DocStartLineOk isBlockStart lineAt posAt)

lemma not32 {α : Type} {r : Except ScanError α} (hk : Node.Ok r) {e : ScanError} (h : r = .error e) :
    e.ctorIdx ≠ 32 := by
  have := hk.ok e h
  intro he
  revert this he
  cases e <;> intro this he <;> first | exact this.elim | exact absurd he (Nat.ne_of_beq_eq_false rfl)

/-- `parseDocument` returns 32 only out of `prepareDocumentState`. -/
lemma document_raised {ps : ParseState} {e : ScanError} (h : parseDocument ps = .error e)
    (he : e.ctorIdx = 32) : prepareDocumentState ps = .error e := by
  cases hp : prepareDocumentState ps with
  | error e' =>
    unfold parseDocument at h
    simp only [bind, Except.bind, hp] at h
    injection h with h
    rw [h]
  | ok p =>
    exfalso
    obtain ⟨dirs, ps₁⟩ := p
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
        exact not32 (Node.parseNode_ok _ _) hm he
      · exact nomatch h

lemma peekPos_of {ps : ParseState} {p : Positioned YamlToken} (h : ps.tokens[ps.pos]? = some p) :
    ps.peekPos? = some p.pos := by
  obtain ⟨hlt, rfl⟩ := Array.getElem?_eq_some_iff.mp h
  simp [ParseState.peekPos?, hlt]

/-- The claim: a `---` with a block start behind it on its line. -/
def Bad (ts : L4YAML.Proofs.TokenGrammar.Toks) : Prop := ∃ d, L4YAML.Proofs.TokenGrammar.tok ts d = some YamlToken.documentStart ∧ ¬ DocStartLineOk ts d

/-- `prepareDocumentState` returns 32 only at a `---` with a block start behind it on its line. -/
lemma prepare_raised {ps : ParseState} {e : ScanError} (h : prepareDocumentState ps = .error e)
    (he : e.ctorIdx = 32) : Bad ps.tokens := by
  unfold prepareDocumentState at h
  simp only [bind, Except.bind] at h
  split at h
  · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
  generalize hq : ParseState.mk _ _ _ _ _ _ _ _ _ _ = q at h
  have ht : q.tokens = ps.tokens := by
    rw [← hq]; exact L4YAML.Proofs.ParserWellBehaved.parseDirectives_tokens ps
  clear hq
  split at h
  · rename_i dsLine hds
    split at hds
    · rename_i hpk
      have hpk' : q.peek? = some YamlToken.documentStart := eq_of_beq hpk
      obtain ⟨p, hp, hv⟩ := peek_some hpk'
      rw [peekPos_of hp] at hds
      simp only [Option.map_some, Option.some.injEq] at hds
      rw [tryConsume_of_peek _ _ hpk'] at h
      have key : ∀ t, q.advance.peek? = some t → isBlockStart (some t) = true →
          ((q.advance.peekPos?.getD { offset := 0, line := 0, col := 0 }).line == dsLine) = true →
          Bad ps.tokens := fun t h1 h2 h3 => by
        obtain ⟨p', hp', hv'⟩ := peek_some h1
        rw [peekPos_of hp'] at h3
        have hp1 : ps.tokens[q.pos + 1]? = some p' := ht ▸ hp'
        rw [ht] at hp
        refine ⟨q.pos, by simp [L4YAML.Proofs.TokenGrammar.tok, hp, hv], fun hok => ?_⟩
        refine hok (by simp [L4YAML.Proofs.TokenGrammar.tok, hp1, hv', h2]) ?_
        simp only [lineAt, posAt, hp, hp1]
        rw [hds]; exact eq_of_beq h3
      split at h
      · rename_i h1
        split at h
        · rename_i h3; exact key _ h1 rfl h3
        · cases h
      · rename_i h1
        split at h
        · rename_i h3; exact key _ h1 rfl h3
        · cases h
      · cases h
    · cases hds
  · cases h

/-- The stream loop refused with 32: the documents in front were accepted, so the array is unchanged. -/
lemma loop_raised (fuel : Nat) : ∀ (ps : ParseState) (docs : Array YamlDocument) (st : StreamState)
    (e : ScanError), parseStreamLoop ps docs st fuel = .error e → e.ctorIdx = 32 →
    ps.pos ≤ ps.tokens.size → ps.declaredAnchors = #[] → DirectivesClosed ps.tokens →
    TagUsesShaped ps.tokens → Bad ps.tokens := by
  induction fuel with
  | zero => intro ps docs st e h; unfold parseStreamLoop at h; cases h
  | succ fuel ih =>
    intro ps docs st e h he hsz hdecl hD hT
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
      exact ih ps.advance docs .afterDocumentEnd e h he (by simp only [ParseState.advance]; omega) hdecl hD hT
    · rename_i t hpk
      split at h
      · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
      · generalize hpd : parseDocument ps = pr at h
        rcases pr with e' | ⟨doc, ps_d⟩
        · injection h with h
          subst h
          exact prepare_raised (document_raised hpd he) he
        · try dsimp only at h
          obtain ⟨t_d, p1, p2, -, -⟩ := parseDocument_cf ps doc ps_d hpd hsz hD hT hdecl
          generalize htc : ParseState.tryConsume _ YamlToken.documentEnd = tc at h
          obtain ⟨b, ps_t⟩ := tc
          try dsimp only at h
          rcases tryConsume_eq _ _ _ _ htc with ⟨rfl, rfl, -⟩ | ⟨rfl, hpkR, rfl⟩
          · split at h
            · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
            · have key := ih _ _ _ e h he (by simpa [t_d] using p2) rfl (by simpa [t_d] using hD)
                (by simpa [t_d] using hT)
              simpa only [t_d] using key
          · have hlt := pos_lt_of_peek hpkR
            simp only [t_d] at hlt
            split at h
            · injection h with h; subst h; exact absurd he (Nat.ne_of_beq_eq_false rfl)
            · have key := ih _ _ _ e h he (by simp only [ParseState.advance, t_d]; omega) rfl
                (by simpa [ParseState.advance, t_d] using hD)
                (by simpa [ParseState.advance, t_d] using hT)
              simpa only [ParseState.advance, t_d] using key

/-- Item 861: a token array of the scanner's two shapes that `parseStream` refuses with
`contentOnDocumentStartLine` has a `---` with a block start behind it on its line. -/
lemma raised {ts : L4YAML.Proofs.TokenGrammar.Toks} {e : ScanError} (hT : TagUsesShaped ts)
    (hD : DirectivesClosed ts) (h : parseStream ts = .error e) (he : e.ctorIdx = 32) : Bad ts := by
  unfold parseStream at h
  simp only [bind, Except.bind] at h
  generalize hex : ParseState.expect _ YamlToken.streamStart "STREAM-START" = ex at h
  rcases ex with e1 | ps1
  · injection h with h
    subst h
    exact absurd he (not32 (Node.expect_ok _ _ _) hex)
  · try dsimp only at h
    unfold ParseState.expect at hex
    split at hex
    · rename_i t hpk
      split at hex
      · simp only [Except.ok.injEq] at hex
        subst hex
        have hlt := pos_lt_of_peek hpk
        simp only at hlt
        exact loop_raised ts.size _ #[] .initial e h he (by simp only [ParseState.advance]; omega) rfl hD hT
      · cases hex
    · cases hex

end L4YAML.Tests.Guards.ContentOnDocStartLineUnraised
