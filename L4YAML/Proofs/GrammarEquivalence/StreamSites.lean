module
public import L4YAML.Proofs.GrammarEquivalence.StreamStamp

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.StreamGuardWalk L4YAML.Tests.Guards.StreamGuardSource
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.ScanKeyUp
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
namespace L4YAML.Tests.Guards.StreamSites

def Clash (s : ScannerState) :=
  s.implicitValueLine=some s.line ∨ lastTokenIsNodePropertyOnLine s.tokens s.line=true ∨ s.markerOnLine=true

def Skew (s : ScannerState) :=
  ∃ l, s.explicitKeyLine=some l ∧ s.simpleKey.possible=false ∧ s.inFlow=false ∧
    s.line≠l ∧ (s.col:Int)≠s.currentIndent

def Due (s : ScannerState) (c : Char) (k : Nat) : Prop :=
  (k=25 ∧ ((c='-' ∧ isBlockEntryCandidate s=true) ∨ (c='?' ∧ isKeyCandidate s=true ∧ flowKeyPredecessorOk s=true ∧ flowKeyFollowerOk s=true)) ∧ s.inFlow=false ∧ Clash s) ∨
  (c=':' ∧ isValueCandidate s=true ∧
    ((k=26 ∧ s.inFlow=false ∧ s.implicitValueLine=some s.line) ∨
     (k=42 ∧ Skew (scanValueClearKey s))))

class Covers (b : (ScanError → Prop)) {α : Type} (r : Except ScanError α) : Prop where
  ok : ∀ e, r = .error e → b e

variable {tc : (ScanError → Prop)}

lemma cover_ok {α : Type} (a : α) : Covers tc (Except.ok a : Except ScanError α) := ⟨fun _ h => by cases h⟩
lemma cover_pure {α : Type} (a : α) : Covers tc (pure a : Except ScanError α) := cover_ok a
lemma cover_bind {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Covers tc f) (hg : ∀ a, Covers tc (g a)) : Covers tc (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a).ok e h
lemma cover_bind_eq {α β : Type} {f : Except ScanError α} {g : α → Except ScanError β}
    (hf : Covers tc f) (hg : ∀ a, f = .ok a → Covers tc (g a)) : Covers tc (f >>= g) := by
  constructor
  intro e h
  cases f with
  | error e' => cases h; exact hf.ok _ rfl
  | ok a => exact (hg a rfl).ok e h
lemma cover_err {α : Type} {e : ScanError} (h : tc e) : Covers tc (Except.error e : Except ScanError α) :=
  ⟨fun _ h' => by cases h'; exact h⟩
lemma cover_throw {α : Type} {e : ScanError} (h : tc e) : Covers tc (throw e : Except ScanError α) := cover_err h
lemma cover_of_eq {α β : Type} {r : Except ScanError α} {e : ScanError} (h : r = .error e) (hr : Covers tc r) :
    Covers tc (Except.error e : Except ScanError β) := cover_err (hr.ok e h)

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "guardHave" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Covers 3 do throwError "guardHave: not `Covers`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "guardHave: no `have`"
  let isJp ← forallTelescope t fun xs r => pure (xs.size > 0 && r.isAppOf ``Except)
  unless isJp do
    return [← g.replaceTargetDefEq (mkApp okf (b.instantiate1 v))]
  let hT ← forallTelescope t fun xs _ => do
    mkForallFVars xs (← mkAppM ``Covers #[tgt.getArg! 0, (mkAppN v xs).headBeta])
  let g1 ← mkFreshExprSyntheticOpaqueMVar hT
  let newT ← withLocalDeclD n t fun jp => do
    let hjpT ← forallTelescope t fun xs _ => do mkForallFVars xs (← mkAppM ``Covers #[tgt.getArg! 0, mkAppN jp xs])
    mkForallFVars #[jp] (← mkArrow hjpT (mkApp okf (b.instantiate1 jp)))
  let g2 ← mkFreshExprSyntheticOpaqueMVar newT
  g.assign (mkApp2 g2 v g1)
  return [g1.mvarId!, g2.mvarId!]

/-- One step per shape of the term under `Covers`, to the end: a result, a bind, a branch, a callee. -/
lemma cover_bind_error {α β : Type} {e : ScanError} {g : α → Except ScanError β} (h : tc e) : Covers tc (Except.error e >>= g) := cover_err h

macro "guardWalk" : tactic => `(tactic| (
  repeat' first
    | guardHave
    | (with_reducible exact cover_ok _)
    | (with_reducible exact cover_pure _)
    | ((with_reducible refine cover_err ?_) <;> first | exact True.intro | exact rfl)
    | ((with_reducible refine cover_throw ?_) <;> first | exact True.intro | exact rfl)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine cover_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply cover_bind_error)
    | (with_reducible apply cover_bind)
    | intro _
    | split))

def Check (s : ScannerState) : ScanError → Prop
  | .nestedMappingOnLine .. => s.inFlow=false ∧ s.implicitValueLine=some s.line
  | .misindentedExplicitValue .. => Skew s
  | .sameLineBlockCollection .. => False
  | _ => True

lemma validate (s : ScannerState) : Covers (Check s) (scanValueValidate s) := by
  unfold scanValueValidate
  guardWalk
  all_goals first | apply cover_throw | apply cover_err
  all_goals simp_all [Check,Skew]

def Signal (s : ScannerState) : ScanError → Prop
  | .sameLineBlockCollection .. => Clash s
  | .nestedMappingOnLine .. | .misindentedExplicitValue .. => False
  | _ => True

lemma entry (s : ScannerState) : Covers (Signal s) (scanBlockEntry s) := by
  have : Covers (Signal s) (scanBlockEntryValidate s) := by unfold scanBlockEntryValidate; guardWalk
  unfold scanBlockEntry
  guardWalk
  all_goals first | apply cover_throw | apply cover_err
  all_goals simp_all [Signal,Clash,or_assoc]

lemma key (s : ScannerState) : Covers (Signal s) (scanKey s) := by
  have : Covers (Signal s) (scanKeyValidate s) := by
    unfold scanKeyValidate
    guardWalk
    all_goals first | apply cover_throw | apply cover_err
    all_goals simp_all [Signal,Clash,or_assoc]
  unfold scanKey
  guardWalk

lemma value (s : ScannerState) : Covers (Check (scanValueClearKey s)) (scanValue s) := by
  have := validate (scanValueClearKey s)
  have h1 (t : ScannerState) : Covers (Check (scanValueClearKey s)) (scanValueIndentTabCheck t) := by
    unfold scanValueIndentTabCheck; guardWalk
  have h2 (x y : Int) (t : ScannerState) : Covers (Check (scanValueClearKey s)) (scanValueTabCheck x y t) := by
    unfold scanValueTabCheck; guardWalk
  unfold scanValue
  guardWalk

lemma site {s : ScannerState} {c : Char} {e : ScanError}
    (hi : IndicatorError e) (h : scanNextToken_dispatchBlockIndicators s c=.error e)
    (hz : s.inFlow=false) : Due s c e.ctorIdx := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · rename_i hg
    cases hh : scanBlockEntry s with
    | ok => rw [hh] at h; cases h
    | error e' =>
      rw [hh] at h; cases h
      have hc := (entry s).ok e hh
      cases e <;> simp [IndicatorError,ScanError.ctorIdx] at hi
      all_goals first | exact hc.elim | exact .inl ⟨rfl,.inl (by simp_all),hz,hc⟩
  split at h
  · rename_i hg
    cases hh : scanKey s with
    | ok => rw [hh] at h; cases h
    | error e =>
      rw [hh] at h; cases h
      have hc := (key s).ok e hh
      cases e <;> simp [IndicatorError,ScanError.ctorIdx] at hi
      all_goals first | exact hc.elim | exact .inl ⟨rfl,.inr (by simp_all [and_assoc]),hz,hc⟩
  split at h
  · rename_i hg
    simp at hg
    cases hh : scanValue s with
    | ok => rw [hh] at h; cases h
    | error e =>
      rw [hh] at h; cases h
      have hc := (value s).ok e hh
      refine .inr ⟨hg.1,hg.2,?_⟩
      cases e <;> simp [IndicatorError,ScanError.ctorIdx] at hi
      all_goals first | exact hc.elim | exact .inr ⟨rfl,hc⟩ | skip
      refine .inl ⟨rfl,hz,?_⟩
      have eq := hc.2
      rcases clearKey_shape s with he|⟨_,_,_,he⟩ <;> rw [he] at eq <;> exact eq
  cases h

lemma block_depth {i : String} {s p : ScannerState} {c : Char} {e : ScanError}
    (hm : Member i) (path : ScanPrefix i s) (hx : scanNextToken s=.error e)
    (hr : Reach s p c) (he : scanNextToken_dispatchBlockIndicators (adOf p) c=.error e) :
    (adOf p).inFlow=false := by
  rcases StreamIndicators.clear hm path hx hr.1 hr.2.2.2.1 with hf|rfl|rfl|⟨_,hb,_⟩
  · exact hf
  · simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure] at he
  · simp [scanNextToken_dispatchBlockIndicators,pure,Except.pure] at he
  · change scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none at hb
    rw [hb] at he; cases he

open L4YAML.Proofs.StreamAccum


def Phantom (s : ScannerState) : Prop :=
  s.simpleKey.possible=true ∧ s.simpleKey.pos.offset=s.offset ∧ emptyKeyNested s=false ∧
  s.currentIndent < (s.col:Int) ∧ ∃ l, s.explicitKeyLine=some l ∧ s.line≠l

lemma phantom {s : ScannerState} (hz : s.inFlow=false) (hS : Saved s)
    (hline : s.simpleKey.pos.line=s.line) (hle : s.currentIndent≤(s.col:Int))
    (h : Skew (scanValueClearKey s)) : Phantom s := by
  have hpos := hS.1 (by simpa [ScannerState.inFlow] using hz)
  unfold scanValueClearKey at h
  split at h
  · rename_i l hl
    split at h
    · rename_i hg
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hg
      obtain ⟨_,_,_,_,_,hne⟩ := h
      change (s.col:Int)≠s.currentIndent at hne
      exact ⟨hpos,hg.1.1.2,(by simpa using hg.2),by omega,l,hl,hg.1.2⟩
    · split at h
      · rename_i hg
        simp [hline] at hg
        exact (hg.1.2 hg.1.1.2).elim
      · obtain ⟨_,_,hh,_⟩ := h; simp [hpos] at hh
  · obtain ⟨_,_,hh,_⟩ := h; simp [hpos] at hh



end L4YAML.Tests.Guards.StreamSites
