module
public import L4YAML.Proofs.GrammarEquivalence.FunInduction
public import L4YAML.Proofs.Scanner.ScannerBound
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeQuoteSpan
public import L4YAML.Proofs.GrammarEquivalence.GrammarOuterTrailing

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.ScannerBound
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScalarProduction L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarNativeQuoteSpan L4YAML.Tests.Guards.GrammarOuterTrailing

namespace L4YAML.Tests.Guards.GrammarQuoteTrailing

/-- The raw quoted collectors cannot raise trailing-content errors. -/
def RaisedBut (_b : Bool) : ScanError → Prop
  | .trailingContent .. => False
  | _ => True

/-- The constructors `scan` returns at most. -/
abbrev Raised : ScanError → Prop := RaisedBut true

/-- Every error of `r` is `RaisedBut b`.  A class, so the walk finds a callee's lemma by instance. -/
class Ok (b : Bool) {α : Type} (r : Except ScanError α) : Prop where
  ok : ∀ e, r = .error e → RaisedBut b e

variable {tc : Bool}

lemma ok_ok {α : Type} (a : α) : Ok tc (Except.ok a : Except ScanError α) := ⟨fun _ h => by cases h⟩
lemma ok_pure {α : Type} (a : α) : Ok tc (pure a : Except ScanError α) := ok_ok a
lemma ok_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Ok tc f) (hg : ∀ a, Ok tc (g a)) : Ok tc (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a).ok e h
lemma ok_bind_eq {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Ok tc f) (hg : ∀ a, f = .ok a → Ok tc (g a)) : Ok tc (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a rfl).ok e h
lemma ok_err {α : Type} {e : ScanError} (h : RaisedBut tc e) : Ok tc (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => by cases h'; exact h⟩
lemma ok_throw {α : Type} {e : ScanError} (h : RaisedBut tc e) : Ok tc (throw e : Except ScanError α) := ok_err h
lemma ok_of_eq {α β : Type} {r : Except ScanError α} {e : ScanError} (h : r = .error e) (hr : Ok tc r) :
    Ok tc (Except.error e : Except ScanError β) := ok_err (hr.ok e h)

open Lean Elab Term Meta in
elab "qtok_type% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[(← getLocalDeclFromUserName `tc).toExpr, mkAppN (mkConst c) xs])

lemma autoLoop_raised (fuel : Nat) : ∀ (probe : ScannerState) (a b m ie : Nat) (e : ScanError),
    (autoDetectBlockScalarIndentLoop probe a b m fuel ie).2.2.2 = some e → RaisedBut tc e := by
  induction fuel with
  | zero => intro probe a b m ie e h; unfold autoDetectBlockScalarIndentLoop at h; split at h <;> cases h
  | succ n ih =>
    intro probe a b m ie e h
    unfold autoDetectBlockScalarIndentLoop at h
    dsimp only at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; exact True.intro) | exact ih _ _ _ _ _ _ h

lemma auto_raised {s : ScannerState} {m ie : Nat} {e : ScanError}
    (h : (autoDetectBlockScalarIndent s m ie).2 = some e) : RaisedBut tc e := by
  unfold autoDetectBlockScalarIndent at h
  exact autoLoop_raised _ _ _ _ _ _ _ h

lemma propErr_raised (c : Char) (s : ScannerState) (r : Except ScanError ScannerState) :
    RaisedBut tc (propertyScanErr c s r) := by
  unfold propertyScanErr; split <;> exact True.intro

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "qtok_have" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "qtok_have: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "qtok_have: no `have`"
  let isJp ← forallTelescope t fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)
  unless isJp do
    return [← g.replaceTargetDefEq (mkApp okf (b.instantiate1 v))]
  let hT ← forallTelescope t fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[tgt.getArg! 0, (mkAppN v xs).headBeta])
  let g1 ← mkFreshExprSyntheticOpaqueMVar hT
  let newT ← withLocalDeclD n t fun jp => do
    let hjpT ← forallTelescope t fun xs _ => do mkForallFVars xs (← mkAppM ``Ok #[tgt.getArg! 0, mkAppN jp xs])
    mkForallFVars #[jp] (← mkArrow hjpT (mkApp okf (b.instantiate1 jp)))
  let g2 ← mkFreshExprSyntheticOpaqueMVar newT
  g.assign (mkApp2 g2 v g1)
  return [g1.mvarId!, g2.mvarId!]

/-- One step per shape of the term under `Ok`, to the end: a result, a bind, a branch, a callee. -/
macro "qtokw" : tactic => `(tactic| (
  repeat' first
    | qtok_have
    | (with_reducible exact ok_ok _)
    | (with_reducible exact ok_pure _)
    | ((with_reducible refine ok_err ?_) <;> first | exact True.intro | exact auto_raised ‹_› | exact propErr_raised _ _ _)
    | ((with_reducible refine ok_throw ?_) <;> first | exact True.intro | exact rfl)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply ok_bind)
    | intro _
    | split))

instance skipToContentWs_ok : qtok_type% skipToContentWs := by
  intros; unfold skipToContentWs; qtokw
instance skipToContentLoop_ok : qtok_type% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> qtokw
instance skipToContent_ok : qtok_type% skipToContent := by
  intros; unfold skipToContent; qtokw
instance foldQuotedNewlines_ok : qtok_type% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; qtokw
instance collectPlainScalarLoop_ok : qtok_type% collectPlainScalarLoop := by
  intros; fun_induction collectPlainScalarLoop <;> qtokw
  all_goals try simp (config := { zetaDelta := true }) only [] at * <;> qtokw
instance scanPlainScalar_ok : qtok_type% scanPlainScalar := by
  intros; unfold scanPlainScalar; qtokw
instance parseHexEscape_ok : qtok_type% parseHexEscape := by
  intros; unfold parseHexEscape; qtokw
instance processEscape_ok : qtok_type% processEscape := by
  intros; unfold processEscape; qtokw
instance collectDoubleQuotedLoop_ok : qtok_type% collectDoubleQuotedLoop := by
  intro s content fuel
  induction fuel generalizing s content with
  | zero => intros; unfold collectDoubleQuotedLoop; qtokw
  | succ n ih => intros; unfold collectDoubleQuotedLoop; qtokw
instance collectSingleQuotedLoop_ok : qtok_type% collectSingleQuotedLoop := by
  intros; fun_induction collectSingleQuotedLoop <;> qtokw

/-- The raw collector already has the exact source endpoint, before the
trailing-content validation is attempted. -/
lemma dq_raw_span {s t : ScannerState} {q r : SurfPos} {n : Nat} {c : YamlContext} {out : String}
    (hc : ScannerSurfCorr s q) (hp : s.peek?=some '"') (hg : SCDoubleQuoted n c q r)
    (hn : collectDoubleQuotedLoop s.advance "" (s.inputEnd-s.advance.offset+1)
      s.currentPos s.inFlow s.currentIndent s.inputEnd = .ok (out,t)) : ScannerSurfCorr t r := by
  obtain ⟨rest,rfl⟩ := peek_some_sp hc hp
  have hadv := advance_non_newline_corr s '"' rest hc (peek_some_has_more hp) (by decide) (by decide)
  obtain ⟨a,z,hbody,hclose,_,ht⟩ := collectDoubleQuotedLoop_prod s.advance ⟨rest,s.col+1⟩ "" _ _ _ _ _ hadv hn
  have hz : SCDoubleQuoted 0 .blockIn ⟨'"'::rest,s.col⟩ z :=
    .mk 0 .blockIn _ _ _ _ (.mk rest s.col) hbody hclose
  have he : r=z := (dq_end hg).trans (dq_end hz).symm
  exact he.symm ▸ ht

lemma sq_raw_span {s t : ScannerState} {q r : SurfPos} {n : Nat} {c : YamlContext} {out : String}
    (hc : ScannerSurfCorr s q) (hp : s.peek?=some '\'') (hg : SCSingleQuoted n c q r)
    (hstop : NotQuote r)
    (hn : collectSingleQuotedLoop s.advance "" (s.inputEnd-s.advance.offset+1)
      s.currentPos s.inFlow s.currentIndent s.inputEnd = .ok (out,t)) : ScannerSurfCorr t r := by
  obtain ⟨rest,rfl⟩ := peek_some_sp hc hp
  have hadv := advance_non_newline_corr s '\'' rest hc (peek_some_has_more hp) (by decide) (by decide)
  obtain ⟨a,z,hbody,hclose,_,ht⟩ := collectSingleQuotedLoop_prod s.advance ⟨rest,s.col+1⟩ "" _ _ _ _ _ hadv hn
  have hz : SCSingleQuoted 0 .blockIn ⟨'\''::rest,s.col⟩ z :=
    .mk 0 .blockIn _ _ _ _ (.mk rest s.col) hbody hclose
  have hzstop : NotQuote z := by
    intro rest col he
    have hh := peek_eq_head_of_corr ht
    rw [he] at hh
    exact sq_loop_stop _ _ _ _ _ _ _ hn hh
  have he : r=z := (sq_end hg hstop).trans (sq_end hz hzstop).symm
  exact he.symm ▸ ht

lemma double_safe {s : ScannerState} {q r : SurfPos} {n : Nat} {c : YamlContext}
    (hc : ScannerSurfCorr s q) (hp : s.peek?=some '"') (hg : SCDoubleQuoted n c q r)
    (ht : s.inFlow=false → TrailingOk r.chars) :
    Ok tc (scanDoubleQuoted s) := by
  constructor
  intro e he
  unfold scanDoubleQuoted at he
  simp only [bind,Except.bind] at he
  split at he
  · rename_i err herr
    cases he
    exact (collectDoubleQuotedLoop_ok (tc:=tc) _ _ _ _ _ _ _ _).ok _ herr
  · rename_i pair hloop
    obtain ⟨out,t⟩ := pair
    simp only [] at hloop he
    have hcorr := dq_raw_span hc hp hg hloop
    split at he
    · rename_i hflow
      have hf : s.inFlow=false := by simpa using hflow
      have ha := validateTrailingContent_accepts t _ _ hcorr (ht hf)
      have hAdv := advance_BoundInv s (BoundInv.refl s (corr_offset_le hc) (corr_isValid hc)) hc.end_eq
      have hbound := collectDoubleQuotedLoop_BoundInv _ _ _ _ _ _ _ _ _ hAdv hc.end_eq hloop
      rw [hbound.inputEnd_eq] at ha
      rw [ha] at he; cases he
    · cases he

lemma single_safe {s : ScannerState} {q r : SurfPos} {n : Nat} {c : YamlContext}
    (hc : ScannerSurfCorr s q) (hp : s.peek?=some '\'') (hg : SCSingleQuoted n c q r)
    (hstop : NotQuote r) (ht : s.inFlow=false → TrailingOk r.chars) :
    Ok tc (scanSingleQuoted s) := by
  constructor
  intro e he
  unfold scanSingleQuoted at he
  simp only [bind,Except.bind] at he
  split at he
  · rename_i err herr
    cases he
    exact (collectSingleQuotedLoop_ok (tc:=tc) _ _ _ _ _ _ _).ok _ herr
  · rename_i pair hloop
    obtain ⟨out,t⟩ := pair
    simp only [] at hloop he
    have hcorr := sq_raw_span hc hp hg hstop hloop
    split at he
    · rename_i hflow
      have hf : s.inFlow=false := by simpa using hflow
      have ha := validateTrailingContent_accepts t _ _ hcorr (ht hf)
      have hAdv := advance_BoundInv s (BoundInv.refl s (corr_offset_le hc) (corr_isValid hc)) hc.end_eq
      have hbound := collectSingleQuotedLoop_BoundInv _ _ _ _ _ _ _ _ _ hAdv hc.end_eq hloop
      rw [hbound.inputEnd_eq] at ha
      rw [ha] at he; cases he
    · cases he

end L4YAML.Tests.Guards.GrammarQuoteTrailing
