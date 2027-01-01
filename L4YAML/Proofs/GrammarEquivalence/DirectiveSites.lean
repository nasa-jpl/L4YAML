module
public import L4YAML.Proofs.GrammarEquivalence.FunInduction
public import L4YAML.Proofs.GrammarEquivalence.PrologReading

@[expose] public section

/-!
# Where `scan` raises the constructors of the directive path (item 905)

`directiveTrailingContent` (9), `duplicateYamlDirective` (10), `directiveAfterContent` (12),
`directiveWithoutDocument` (13) and `invalidTagHandle` (37) are raised by `scanDirective`, by
`scanDocumentEnd`, by the check in front of content and by the loop's end, and nowhere else on `scan`'s
path: `site_of_error`.  The walk is `ScanRaised`'s, over the functions outside that path; that module's
statements are left as they are, so its tactic is restated here for the predicate `Away`.
-/

namespace L4YAML.Tests.Guards.DirectiveSites
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed)

/-- Not a constructor of the directive path. -/
def Away : ScanError → Prop
  | .directiveTrailingContent .. | .duplicateYamlDirective .. | .directiveAfterContent ..
  | .directiveWithoutDocument .. | .invalidTagHandle .. => False
  | _ => True

/-- Every error of `r` is `Away`.  A class, so the walk finds a callee's lemma by instance. -/
class Clear {α : Type} (r : Except ScanError α) : Prop where
  ok : ∀ e, r = .error e → Away e

lemma clear_ok {α : Type} (a : α) : Clear (Except.ok a : Except ScanError α) := ⟨fun _ h => by cases h⟩
lemma clear_pure {α : Type} (a : α) : Clear (pure a : Except ScanError α) := clear_ok a
lemma clear_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Clear f) (hg : ∀ a, Clear (g a)) : Clear (f >>= g) := by
  refine ⟨fun e h => ?_⟩
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a).ok e h
lemma clear_err {α : Type} {e : ScanError} (h : Away e) : Clear (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => by cases h'; exact h⟩
lemma clear_throw {α : Type} {e : ScanError} (h : Away e) : Clear (throw e : Except ScanError α) := clear_err h
lemma clear_of_eq {α β : Type} {r : Except ScanError α} {e : ScanError} (h : r = .error e) (hr : Clear r) :
    Clear (Except.error e : Except ScanError β) := clear_err (hr.ok e h)

open Lean Elab Term Meta in
elab "clear_type% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  forallTelescope (← getConstInfo c).type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Clear #[mkAppN (mkConst c) xs])

lemma auto_away {s : ScannerState} {m ie : Nat} {e : ScanError}
    (h : (autoDetectBlockScalarIndent s m ie).2 = some e) : Away e := by
  have loop : ∀ (fuel : Nat) (probe : ScannerState) (a b m ie : Nat) (e : ScanError),
      (autoDetectBlockScalarIndentLoop probe a b m fuel ie).2.2.2 = some e → Away e := by
    intro fuel
    induction fuel with
    | zero => intro probe a b m ie e h; unfold autoDetectBlockScalarIndentLoop at h; split at h <;> cases h
    | succ n ih =>
      intro probe a b m ie e h
      unfold autoDetectBlockScalarIndentLoop at h
      dsimp only at h
      repeat' split at h
      all_goals first | (cases h; done) | (cases h; exact True.intro) | exact ih _ _ _ _ _ _ h
  unfold autoDetectBlockScalarIndent at h
  exact loop _ _ _ _ _ _ _ h

lemma prop_away (c : Char) (s : ScannerState) (r : Except ScanError ScannerState) :
    Away (propertyScanErr c s r) := by
  unfold propertyScanErr; split <;> exact True.intro

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "clear_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Clear 2 do throwError "clear_have: not `Clear`"
  let cf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then return [← g.replaceTargetDefEq (mkApp cf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "clear_have: no `have`"
  unless ← forallTelescope t (fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)) do
    return [← g.replaceTargetDefEq (mkApp cf (b.instantiate1 v))]
  let hT (f : Expr) := forallTelescope t fun xs _ => do mkForallFVars xs (← mkAppM ``Clear #[(mkAppN f xs).headBeta])
  let g1 ← mkFreshExprSyntheticOpaqueMVar (← hT v)
  let g2 ← mkFreshExprSyntheticOpaqueMVar (← withLocalDeclD n t fun jp => do
    mkForallFVars #[jp] (← mkArrow (← hT jp) (mkApp cf (b.instantiate1 jp))))
  g.assign (mkApp2 g2 v g1)
  return [g1.mvarId!, g2.mvarId!]

/-- One step per shape of the term under `Clear`, to the end: a result, a bind, a branch, a callee. -/
macro "clearw" : tactic => `(tactic| (
  repeat' first
    | clear_have
    | (with_reducible exact clear_ok _)
    | (with_reducible exact clear_pure _)
    | ((with_reducible refine clear_err ?_) <;> first | exact True.intro | exact auto_away ‹_› | exact prop_away _ _ _)
    | ((with_reducible refine clear_throw ?_) <;> exact True.intro)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine clear_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply clear_bind)
    | intro _
    | split))

/-- `clear_all f g …`: each function's instance, by the walk of its body. -/
macro "clear_all" fs:(ppSpace ident)* : command => do
  let cs ← fs.mapM fun f => `(command| instance : clear_type% $f := by intros; unfold $f; clearw)
  return ⟨Lean.mkNullNode cs⟩

clear_all skipToContentWs
instance : clear_type% skipToContentLoop := by intros; fun_induction skipToContentLoop <;> clearw
clear_all skipToContent parseHexEscape processEscape foldQuotedNewlines validateTrailingContent
instance : clear_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; clearw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; clearw
clear_all scanDoubleQuoted
instance : clear_type% collectSingleQuotedLoop := by intros; fun_induction collectSingleQuotedLoop <;> clearw
clear_all scanSingleQuoted
instance : clear_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> clearw
  all_goals simp (config := { zetaDelta := true }) only [] at * <;> clearw
clear_all scanPlainScalar scanBlockScalarConsumeNewline
instance : clear_type% scanBlockScalarBody := by
  intros; unfold scanBlockScalarBody; clearw
  all_goals
    refine clear_err ?_
    rename_i h
    split at h
    · cases h
    · exact auto_away (congrArg Prod.snd h)
clear_all scanBlockScalar scanAnchorOrAlias scanVerbatimTag scanTag scanBlockEntryValidate scanBlockEntry
  scanKeyValidate scanKey scanValueValidate scanValueIndentTabCheck scanValueTabCheck scanValue validateFlowClose
  scanFlowEntry scanNextToken_checkFlowAdjacency scanNextToken_preprocess scanNextToken_dispatchFlowIndicators
  scanNextToken_dispatchBlockIndicators validateAliasClose scanNextToken_dispatchContent
  scanNextToken_checkFlowValueIndent scanLoop_checkFlowValueIndent scanNextToken_checkBareDocument
  scanNextToken_checkDanglingNode scanLoop_checkDanglingNode scanNextToken_checkAdjacentValue

/-! ## The sites -/

/-- A state of the scan of `i` at a site of the directive path, with the error raised there. -/
inductive Site (i : String) (e : ScanError) : Prop where
  | directive (s p : ScannerState) : ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, '%')) →
      p.col = 0 → scanDirective p = .error e → Site i e
  | docEnd (s p : ScannerState) (c : Char) : ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) →
      atDocumentEnd p = true → scanDocumentEnd p = .error e → Site i e
  | content (s p : ScannerState) (c : Char) : ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) →
      scanNextToken_dispatchStructural p c = .ok none → p.directivesPresent = true → Site i e
  | done (s : ScannerState) : ScanPrefix i s → scanNextToken s = .ok none → s.directivesPresent = true → Site i e

/-- One step refused with a constructor of the directive path is at a site. -/
lemma site_of_step {i : String} {s : ScannerState} {e : ScanError} (hs : ScanPrefix i s)
    (h : scanNextToken s = .error e) (ha : ¬ Away e) : Site i e := by
  have no : ∀ {α : Type} {r : Except ScanError α} [Clear r] {e' : ScanError}, r = .error e' → e' = e → False :=
    fun hr he => ha (he ▸ Clear.ok _ hr)
  unfold scanNextToken at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · exact (no ‹_› (Except.error.inj h)).elim
  split at h
  · cases h
  rename_i p c hpre
  split at h
  · exact (no ‹_› (Except.error.inj h)).elim
  split at h
  · exact (no ‹_› (Except.error.inj h)).elim
  split at h
  · rename_i e' hst
    obtain rfl := Except.error.inj h
    unfold scanNextToken_dispatchStructural at hst
    simp only [bind, Except.bind, pure, Except.pure] at hst
    repeat' split at hst
    all_goals first | (cases hst; done) | obtain rfl := Except.error.inj hst
    · exact (ha True.intro).elim
    · exact (ha True.intro).elim
    · exact .docEnd s p c hs hpre (by simp_all) ‹_›
    · rename_i hc _ _ hd
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact .directive s p hs (hc.1 ▸ hpre) hc.2 hd
  · rename_i r hst
    cases r with
    | some _ => cases h
    | none =>
      cases hd : p.directivesPresent with
      | true => exact .content s p c hs hpre hst hd
      | false =>
        simp only [scanNextToken_checkNoPendingDirectives, hd, Bool.false_eq_true, ↓reduceIte] at h
        repeat' split at h
        all_goals first | (cases h; done) | exact (no ‹_› (Except.error.inj h)).elim

/-- **A refusal with a constructor of the directive path is raised at a site**, at a state of the scan. -/
lemma site_of_error {i : String} {e : ScanError} (h : scan i = .error e) (ha : ¬ Away e) : Site i e := by
  have loop : ∀ (fuel : Nat) (s : ScannerState), ScanPrefix i s → scanLoop s fuel = .error e → Site i e := by
    intro fuel
    induction fuel with
    | zero => intro s _ h; unfold scanLoop at h; cases h; exact (ha True.intro).elim
    | succ n ih =>
      intro s hs h
      unfold scanLoop at h
      split at h
      · obtain rfl := Except.error.inj h; exact site_of_step hs ‹_› ha
      · rename_i hn
        split at h
        · obtain rfl := Except.error.inj h; exact (ha True.intro).elim
        split at h
        · exact .done s hs hn ‹_›
        repeat' split at h
        all_goals first | (cases h; done) | (rename_i hr; obtain rfl := Except.error.inj h; exact (ha (Clear.ok _ hr)).elim)
      · exact ih _ (hs.step ‹_›) h
  exact loop _ (scanSeed i) .seed h

/-- The walk's clause for `malformedUriEscape` (38): the structural dispatch raises it at `scanDirective` only, at a
`%` in column 0.  Its other raises are behind the dispatch, at a tag of a node. -/
lemma structural_site {p : ScannerState} {c : Char} {e : ScanError} (h : scanNextToken_dispatchStructural p c = .error e) :
    (c = '%' ∧ p.col = 0 ∧ scanDirective p = .error e) ∨ e.ctorIdx ≠ 38 := by
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first | (cases h; done) | obtain rfl := Except.error.inj h
  · exact .inr (fun h => by cases h)
  · exact .inr (fun h => by cases h)
  · rename_i hr; exact .inr fun h38 => by
      unfold scanDocumentEnd at hr
      simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hr
      repeat' split at hr
      all_goals first | (cases hr; done) | (cases hr; cases h38) | (rename_i hq; cases hr; cases hq; cases h38)
  · rename_i hc _ _ hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact .inl ⟨hc.1, hc.2, hd⟩

end L4YAML.Tests.Guards.DirectiveSites
