module
public import L4YAML.Proofs.GrammarEquivalence.FunInduction
public import L4YAML.Proofs.GrammarEquivalence.StreamBlock
public import L4YAML.Proofs.GrammarEquivalence.StreamQuotes
public import L4YAML.Proofs.GrammarEquivalence.ScanKeyUp

@[expose] public section

/- Specialize the ScanRaised call walk at four grammar-controlled error sites. -/
namespace L4YAML.Tests.Guards.StreamGuardWalk
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.ScanKeyUp L4YAML.Proofs.FlowSync

structure Guard (s : ScannerState) (c : Char) : Prop where
  depth : c=']' ∨ c='}' ∨ c=',' → s.flowLevel≠0
  seq : c=']' → s.flowStack.back?=some true
  map : c='}' → s.flowStack.back?=some false
  scalar : s.inFlow=true → c≠'|' ∧ c≠'>'
  marker : s.inFlow=true → s.col=0 → atDocumentStart s=false ∧ atDocumentEnd s=false

inductive Scope where | directive | indicator | strict

def RaisedBut (b : Scope) : ScanError → Prop
  | .underIndentedScalar .. | .underIndentedFlowContent .. | .unseparatedValue .. | .invalidImplicitKey .. | .contentOnDocumentStartLine .. | .unexpectedChar .. | .invalidFlowEntry .. | .directiveAfterContent .. | .expectedNewline .. | .blockScalarIndentMismatch .. | .documentMarkerInScalar .. | .unterminatedScalar .. | .unterminatedEscape .. | .unknownEscape .. | .invalidHexEscape ..
  | .unicodeOutOfRange .. | .invalidControlChar ..
  | .emptyAnchorName .. | .emptyVerbatimTagURI .. | .unterminatedVerbatimTag ..
  | .flowEndOutsideFlow .. | .mismatchedFlowClose .. | .blockScalarInFlow .. | .documentMarkerInFlow ..
  | .unterminatedFlowCollection .. | .duplicateTagDirective .. | .expectedToken .. | .nestingDepthExceeded .. | .multipleDocuments ..
  | .duplicateAnchor .. | .undeclaredTagHandle .. | .fuelExhausted .. | .sameLineExplicitValue .. => False
  | .malformedUriEscape .. => b = .directive
  | .nestedMappingOnLine .. | .misindentedExplicitValue .. | .sameLineBlockCollection .. => b = .indicator
  | _ => True


/-- Every error of `r` is `RaisedBut b`.  A class, so the walk finds a callee's lemma by instance. -/
class Ok (b : Scope) {α : Type} (r : Except ScanError α) : Prop where
  ok : ∀ e, r = .error e → RaisedBut b e

variable {tc : Scope}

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
elab "streamType% " f:ident : term => do
  let c ← realizeGlobalConstNoOverloadWithInfo f
  let ci ← getConstInfo c
  forallTelescope ci.type fun xs _ => do
    mkForallFVars xs (← mkAppM ``Ok #[(← getLocalDeclFromUserName `tc).toExpr, mkAppN (mkConst c) xs])

open Lean Elab Tactic Meta in
/-- a `have` at the head of the goal's term: a join point is cut out, any other value is put in -/
elab "streamHave" : tactic => liftMetaTactic fun g => do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  unless tgt.isAppOfArity ``Ok 3 do throwError "streamHave: not `Ok`"
  let okf := tgt.appFn!
  let arg := tgt.appArg!.consumeMData
  if arg.isHeadBetaTarget then
    return [← g.replaceTargetDefEq (mkApp okf arg.headBeta)]
  let .letE n t v b _ := arg | throwError "streamHave: no `have`"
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
lemma ok_bind_error {α β : Type} {e : ScanError} {g : α → Except ScanError β} (h : RaisedBut tc e) : Ok tc (Except.error e >>= g) := ok_err h

macro "streamWalk" : tactic => `(tactic| (
  repeat' first
    | streamHave
    | (with_reducible exact ok_ok _)
    | (with_reducible exact ok_pure _)
    | ((with_reducible refine ok_err ?_) <;> first | exact True.intro | exact rfl)
    | ((with_reducible refine ok_throw ?_) <;> first | exact True.intro | exact rfl)
    | (with_reducible assumption)
    | (with_reducible infer_instance)
    | (with_reducible refine ok_of_eq ‹_ = Except.error _› ?_)
    | (with_reducible apply ok_bind_error)
    | (with_reducible apply ok_bind)
    | intro _
    | split))

instance skipToContentWs_ok : streamType% skipToContentWs := by
  intros; unfold skipToContentWs; streamWalk
instance skipToContentLoop_ok : streamType% skipToContentLoop := by
  intros; fun_induction skipToContentLoop <;> streamWalk
instance skipToContent_ok : streamType% skipToContent := by
  intros; unfold skipToContent; streamWalk
instance foldQuotedNewlines_ok : streamType% foldQuotedNewlines := by
  intros; unfold foldQuotedNewlines; streamWalk
instance validateTrailingContent_ok : streamType% validateTrailingContent := by
  intros; unfold validateTrailingContent; streamWalk
lemma plain_block (s : ScannerState) (content spaces : String) (fuel ci ie : Nat) :
    Ok tc (collectPlainScalarLoop s content spaces fuel false ci ie) := by
  induction fuel generalizing s content spaces with
  | zero => rw [collectPlainScalarLoop]; exact ok_ok _
  | succ fuel ih =>
    rw [collectPlainScalarLoop]
    simp only [Bool.false_eq_true,ite_false]
    streamWalk
    all_goals first | exact ih _ _ _ | apply ok_of_eq (by assumption); apply ih

lemma plain_ok (s : ScannerState) (hf : s.inFlow=false) : Ok tc (scanPlainScalar s) := by
  unfold scanPlainScalar
  simp only [hf]
  refine ok_bind (plain_block _ _ _ _ _ _) fun _ => ok_ok _

instance scanYamlDirective_ok : streamType% scanYamlDirective := by
  intros; unfold scanYamlDirective; streamWalk
instance scanTagDirective_ok (s p : ScannerState) (pos : YamlPos) : Ok .directive (scanTagDirective s p pos) := by
   unfold scanTagDirective; streamWalk
lemma scanDirective_raw (s : ScannerState) (ha : s.allowDirectives=true) : Ok .directive (scanDirective s) := by
  unfold scanDirective; rw [ha]; simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte]; streamWalk
lemma scanDirective_ok (s : ScannerState) (ha : s.allowDirectives=true)
    (hx : ∀ e, scanDirective s=.error e → e.ctorIdx≠38) : Ok tc (scanDirective s) := by
  constructor
  intro e he
  have hh := (scanDirective_raw s ha).ok e he
  have hn := hx e he
  cases e <;> first | exact hh | (solve | cases hh) | exact (hn rfl).elim

instance scanDocumentEnd_ok (s : ScannerState) : Ok tc (scanDocumentEnd s) := by
  intros; unfold scanDocumentEnd; streamWalk
instance scanBlockEntryValidate_ok : streamType% scanBlockEntryValidate := by
  intros; unfold scanBlockEntryValidate; streamWalk
instance scanBlockEntry_ok : ∀ s, Ok .indicator (scanBlockEntry s) := by
  intros; unfold scanBlockEntry; streamWalk
instance scanKeyValidate_ok : ∀ s, Ok .indicator (scanKeyValidate s) := by
  intros; unfold scanKeyValidate; streamWalk
instance scanKey_ok : ∀ s, Ok .indicator (scanKey s) := by
  intros; unfold scanKey; streamWalk
/-- `sameLineExplicitValue`'s guard, refuted by the caller (item 836): a pending `?` with no saved key,
    outside flow, is not on this line. -/
lemma scanValueValidate_ok (s : ScannerState) (hm : s.markerOnLine=false ∧ (s.simpleKey.possible=true → s.simpleKey.pos.line=s.line)) (hz : s.inFlow=false)
    (hl : ∀ ek, s.explicitKeyLine = some ek → s.simpleKey.possible = false → s.inFlow = false →
      s.line ≠ ek) : Ok .indicator (scanValueValidate s) := by
  obtain ⟨hm,hline⟩ := hm
  have hgl : flowGluedCollectionValue s=false := by simp [flowGluedCollectionValue,hz]
  unfold scanValueValidate; streamWalk
  all_goals first | exact absurd (by simp_all) (hl _ ‹_› (by simp_all) (by simp_all)) | simp_all
instance scanValueIndentTabCheck_ok : streamType% scanValueIndentTabCheck := by
  intros; unfold scanValueIndentTabCheck; streamWalk
instance scanValueTabCheck_ok : streamType% scanValueTabCheck := by
  intros; unfold scanValueTabCheck; streamWalk
lemma scanValue_ok (s : ScannerState) (hm : s.markerOnLine=false ∧ s.simpleKey.pos.line=s.line) (hz : s.inFlow=false) (hS : Saved s) : Ok .indicator (scanValue s) := by
  have hclear : (scanValueClearKey s).markerOnLine=false ∧ ((scanValueClearKey s).simpleKey.possible=true → (scanValueClearKey s).simpleKey.pos.line=(scanValueClearKey s).line) := by
    unfold scanValueClearKey
    repeat' split
    all_goals exact ⟨hm.1,fun h => by first | exact hm.2 | contradiction⟩
  have := scanValueValidate_ok _ hclear (by unfold ScannerState.inFlow at *; rw [L4YAML.Proofs.Acceptance.scanValueClearKey_flowLevel]; exact hz) (clearKey_line hS)
  unfold scanValue; streamWalk
instance validateFlowClose_ok : streamType% validateFlowClose := by
  intros; unfold validateFlowClose; streamWalk
instance scanNextToken_preprocess_ok : streamType% scanNextToken_preprocess := by
  intros; unfold scanNextToken_preprocess; streamWalk
/-- The marker dispatch calls `scanDocumentEnd` at column 0 on a `...` only: its caller answers for that call. -/
lemma scanNextToken_dispatchStructural_ok (s : ScannerState) (c : Char)
    (floor : s.inFlow=true → s.currentIndent < (s.col:Int)) (g : Guard s c) (ha : c='%' → s.allowDirectives=true)
    (hx : c='%' → ∀ e, scanDirective s=.error e → e.ctorIdx≠38) (_hD : s.col = 0 → atDocumentEnd s = true → Ok tc (scanDocumentEnd s)) :
    Ok tc (scanNextToken_dispatchStructural s c) := by
  have cut : (s.inFlow && s.currentIndent >= 0 && (s.col : Int) <= s.currentIndent) = false := by
    cases hf : s.inFlow
    · simp
    · have := floor hf; simp; omega
  unfold scanNextToken_dispatchStructural; rw [cut]; simp only [Bool.false_eq_true,ite_false]; streamWalk
  all_goals first | exact _hD (by simp_all) (by simp_all) | skip
  all_goals first | exact scanDirective_ok _ (ha (by simp_all)) (hx (by simp_all)) | (have hm := g.marker; simp_all)
lemma ok_success_unit {r : Except ScanError Unit} (h : r=.ok ()) : Ok tc r := by rw [h]; exact ok_ok _

lemma flow_ok (s : ScannerState) (c : Char) (g : Guard s c)
    (h : s.inFlow=false ∨ c=']' ∨ c='}') : Ok tc (scanNextToken_dispatchFlowIndicators s c) := by
  have ha : scanNextToken_checkFlowAdjacency s c=.ok () := by
    rcases h with h|rfl|rfl
    · simp [scanNextToken_checkFlowAdjacency,h]
    all_goals unfold scanNextToken_checkFlowAdjacency; split <;> try rfl
    all_goals split <;> simp
  have := ok_success_unit (tc:=tc) ha
  obtain ⟨hd,hs,hm,_,_⟩ := g
  have hn : c≠',' := by
    intro he; subst c; have := hd (.inr (.inr rfl)); simp [ScannerState.inFlow] at h; omega
  unfold scanNextToken_dispatchFlowIndicators; streamWalk
  all_goals simp_all
lemma scanNextToken_dispatchBlockIndicators_ok (s : ScannerState) (c : Char) (hS : Saved s)
    (h : s.inFlow=false ∨ c=']' ∨ c='}')
    (hm : s.inFlow=false → c=':' → isValueCandidate s=true → s.markerOnLine=false ∧ s.simpleKey.pos.line=s.line) :
    Ok .indicator (scanNextToken_dispatchBlockIndicators s c) := by
  rcases h with h|rfl|rfl
  case inr.inl | inr.inr => simp [scanNextToken_dispatchBlockIndicators]; exact ok_pure _
  by_cases he : c=':' ∧ isValueCandidate s=true
  · have := scanValue_ok s (hm h he.1 he.2) h hS
    unfold scanNextToken_dispatchBlockIndicators; streamWalk
  unfold scanNextToken_dispatchBlockIndicators; streamWalk
  all_goals simp_all
instance validateAliasClose_ok : streamType% validateAliasClose := by
  intros; unfold validateAliasClose; streamWalk
structure Lex (s : ScannerState) (c : Char) : Prop where
  anchor : c='&' → ∃ t, scanAnchorOrAlias s true=.ok t
  alias : c='*' → ∃ t, scanAnchorOrAlias s false=.ok t
  tag : c='!' → (∃ t, scanTag s=.ok t) ∧ propertyScanEscapesOk (scanTag s)=true

  double : c='"' → ∀ e, scanDoubleQuoted s=.error e → StreamQuotes.Remaining e
  single : c='\'' → ∀ e, scanSingleQuoted s=.error e → StreamQuotes.Remaining e

lemma ok_quote {r : Except ScanError ScannerState} (h : ∀ e, r=.error e → StreamQuotes.Remaining e) (hn : ∀ e, r=.error e → e.ctorIdx≠20) : Ok tc r := by
  constructor
  intro e he
  have hh := h e he
  have hno := hn e he
  cases e <;> first | exact True.intro | exact (hno rfl).elim | simp [StreamQuotes.Remaining,ScanError.ctorIdx] at hh

lemma ok_success {r : Except ScanError ScannerState} (h : ∃ t, r=.ok t) : Ok tc r := by
  obtain ⟨t,he⟩ := h
  rw [he]; exact ok_ok _

lemma block_ok {s : ScannerState} (h : StreamBlock.Safe s) : Ok tc (scanBlockScalar s) := by
  constructor
  intro e he
  have hh := h e he
  cases e <;> first | exact True.intro | cases hh

open L4YAML.CharPredicates
def Known (s : ScannerState) (c : Char) : Prop :=
  c='|' ∨ c='>' ∨ c='"' ∨ c='\'' ∨ c='&' ∨ c='*' ∨ c='!' ∨ canStartPlainScalarBool c (s.peekAt? 1) s.inFlow=true

structure Aligned (s : ScannerState) (c : Char) : Prop where
  dq : c='"' → ∀ e, scanDoubleQuoted s=.error e → e.ctorIdx≠20
  sq : c='\'' → ∀ e, scanSingleQuoted s=.error e → e.ctorIdx≠20
  plain : s.inFlow=true → canStartPlainScalarBool c (s.peekAt? 1) s.inFlow=true →
    ∃ t, scanNextToken_dispatchContent s c=.ok t

lemma content_ok (s : ScannerState) (c : Char) (g : Guard s c) (known : Known s c) (lex : Lex s c) (al : Aligned s c)
    (hb : c='|' ∨ c='>' → StreamBlock.Safe s) : Ok tc (scanNextToken_dispatchContent s c) := by
  by_cases hf : s.inFlow=true ∧ canStartPlainScalarBool c (s.peekAt? 1) s.inFlow=true
  · exact ok_success (al.plain hf.1 hf.2)
  unfold Known at known
  have hn := g.scalar
  unfold scanNextToken_dispatchContent
  by_cases h : c='&' ∨ c='*' ∨ c='!' ∨ c='|' ∨ c='>'
  · rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [Char.reduceBEq, Bool.true_or, Bool.or_true, ite_true, Bool.false_eq_true, ite_false] <;> streamWalk
    all_goals first | exact True.intro | exact block_ok (hb (by simp_all)) | exact ok_success (lex.anchor (by simp_all)) | exact ok_success (lex.alias (by simp_all)) | exact ok_success (lex.tag (by simp_all)).1 | (unfold propertyScanErr; rw [(lex.tag (by simp_all)).2]; exact True.intro) | simp_all
  streamWalk
  all_goals first
    | exact block_ok (hb (by simp_all))
    | exact ok_success (lex.anchor (by simp_all))
    | exact ok_success (lex.alias (by simp_all))
    | exact ok_success (lex.tag (by simp_all)).1
    | exact True.intro
    | (unfold propertyScanErr; rw [(lex.tag (by simp_all)).2]; exact True.intro)
    | (apply ok_err; unfold propertyScanErr; rw [(lex.tag (by simp_all)).2]; exact True.intro)
    | exact ok_quote (lex.double (by simp_all)) (al.dq (by simp_all))
    | exact ok_quote (lex.single (by simp_all)) (al.sq (by simp_all))
    | exact plain_ok s (by cases hh : s.inFlow <;> simp_all)
    | simp_all
instance scanNextToken_checkNoPendingDirectives_ok : streamType% scanNextToken_checkNoPendingDirectives := by
  intros; unfold scanNextToken_checkNoPendingDirectives; streamWalk
instance scanNextToken_checkBareDocument_ok : streamType% scanNextToken_checkBareDocument := by
  intros; unfold scanNextToken_checkBareDocument; streamWalk
instance scanNextToken_checkDanglingNode_ok : streamType% scanNextToken_checkDanglingNode := by
  intros; unfold scanNextToken_checkDanglingNode; streamWalk
instance scanLoop_checkDanglingNode_ok : streamType% scanLoop_checkDanglingNode := by
  intros; unfold scanLoop_checkDanglingNode; streamWalk
def Colon (s : ScannerState) : Prop :=
  (isValueCandidate s=true → s.markerOnLine=false ∧ s.simpleKey.pos.line=s.line) ∧
  (isValueCandidate s=false → scanNextToken_checkAdjacentValue s ':'=.ok ())

lemma adjacent {p : ScannerState} {c : Char}
    (hm : p.inFlow=false → c=':' → Colon p)
    (hb : scanNextToken_dispatchBlockIndicators p c=.ok none) :
    scanNextToken_checkAdjacentValue p c=.ok () := by
  by_cases hf : p.inFlow=false
  · by_cases hc : c=':'
    · subst c
      apply (hm hf rfl).2
      cases hv : isValueCandidate p
      · rfl
      simp [scanNextToken_dispatchBlockIndicators,hv,bind,Except.bind,pure,Except.pure] at hb
      split at hb <;> simp_all
    · simp [scanNextToken_checkAdjacentValue,hc]
  · simp [scanNextToken_checkAdjacentValue,hf]

/-- One step from a `KeyUp` state: the `:` dispatch reads a `Saved` one. -/
def Clear (p : ScannerState) (c : Char) : Prop :=
  p.inFlow=false ∨ c=']' ∨ c='}' ∨
    (scanNextToken_dispatchFlowIndicators p c=.ok none ∧ scanNextToken_dispatchBlockIndicators p c=.ok none ∧ Known p c)

def IndicatorError (e : ScanError) : Prop := e.ctorIdx=25 ∨ e.ctorIdx=26 ∨ e.ctorIdx=42

def Reach (s p : ScannerState) (c : Char) : Prop :=
  scanNextToken_preprocess s=.ok (some (p,c)) ∧
  scanNextToken_checkDanglingNode s p=.ok () ∧ scanNextToken_checkFlowValueIndent s p=.ok () ∧
  scanNextToken_dispatchStructural p c=.ok none ∧ scanNextToken_checkNoPendingDirectives p=.ok () ∧
  scanNextToken_checkBareDocument p=.ok () ∧
  scanNextToken_dispatchFlowIndicators (if p.allowDirectives then {p with allowDirectives:=false, documentEverStarted:=true} else p) c=.ok none

lemma scanNextToken_ok (s : ScannerState) (hK : KeyUp s)
    (floor : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) → p.inFlow=true → p.currentIndent < (p.col:Int))
    (pend : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
      scanNextToken_checkDanglingNode s p=.ok () → scanNextToken_checkFlowValueIndent s p=.ok ())
    (hm : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
      scanNextToken_dispatchStructural p c=.ok none →
      let t := if p.allowDirectives then {p with allowDirectives:=false, documentEverStarted:=true} else p
      t.inFlow=false → c=':' → Colon t)
    (hknown : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
      scanNextToken_dispatchStructural p c=.ok none →
      let t := if p.allowDirectives then {p with allowDirectives:=false, documentEverStarted:=true} else p
      scanNextToken_dispatchFlowIndicators t c=.ok none → scanNextToken_dispatchBlockIndicators t c=.ok none → Known t c)
    (hclear : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
      scanNextToken_dispatchStructural p c=.ok none →
      Clear (if p.allowDirectives then {p with allowDirectives:=false, documentEverStarted:=true} else p) c)
    (hg : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → Guard p c)
    (ha : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → c='%' → p.allowDirectives=true)
    (hx : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → c='%' → ∀ e, scanDirective p=.error e → e.ctorIdx≠38)
    (hb : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → c='|' ∨ c='>' →
      StreamBlock.Safe (if p.allowDirectives then {p with allowDirectives:=false, documentEverStarted:=true} else p))
    (hl : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) →
      Lex (if p.allowDirectives then {p with allowDirectives:=false, documentEverStarted:=true} else p) c)
    (hal : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
      let t := if p.allowDirectives then {p with allowDirectives:=false, documentEverStarted:=true} else p
      scanNextToken_dispatchBlockIndicators t c=.ok none → Aligned t c)
    (hi : ∀ p c, Reach s p c → ∀ e, scanNextToken_dispatchBlockIndicators
      (if p.allowDirectives then {p with allowDirectives:=false, documentEverStarted:=true} else p) c=.error e →
        IndicatorError e → tc=.indicator)
    (hD : ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → p.col = 0 → atDocumentEnd p = true →
      Ok tc (scanDocumentEnd p)) : Ok tc (scanNextToken s) := by
  unfold scanNextToken
  refine ok_bind_eq inferInstance fun r hr => ?_
  cases r with
  | none => streamWalk
  | some p =>
    obtain ⟨s2, c⟩ := p
    have g := hg s2 c hr
    have hstr := scanNextToken_dispatchStructural_ok s2 c (floor s2 c hr) g (ha s2 c hr) (hx s2 c hr) (hD s2 c hr)
    let p := if s2.allowDirectives then { s2 with allowDirectives := false, documentEverStarted := true } else s2
    have gp : Guard p c := by
      unfold p
      split
      · exact ⟨g.depth,g.seq,g.map,g.scalar,g.marker⟩
      · exact g
    refine ok_bind_eq inferInstance fun u hu => ?_
    cases u
    refine ok_bind (ok_success_unit (pend s2 c hr hu)) fun _ => ?_
    refine ok_bind_eq hstr fun x hx => ?_
    cases x with
    | some => streamWalk
    | none =>
      have hs : Clear p c := hclear s2 c hr hx
      have pair : Ok tc (scanNextToken_dispatchFlowIndicators p c) ∧ Ok .indicator (scanNextToken_dispatchBlockIndicators p c) := by
        by_cases h : p.inFlow=false ∨ c=']' ∨ c='}'
        · exact ⟨flow_ok p c gp h,scanNextToken_dispatchBlockIndicators_ok p c (saved_dispatch hr hK).2 h (fun hf he => (hm s2 c hr hx hf he).1)⟩
        rcases hs with hz|h1|h2|⟨h1,h2,_⟩
        · exact (h (.inl hz)).elim
        · exact (h (.inr (.inl h1))).elim
        · exact (h (.inr (.inr h2))).elim
        · rw [h1,h2]; exact ⟨ok_ok _,ok_ok _⟩
      obtain ⟨hf,hb'⟩ := pair
      refine ok_bind_eq inferInstance fun u hno => ?_
      cases u
      refine ok_bind_eq inferInstance fun u hbare => ?_
      cases u
      refine ok_bind_eq hf fun a hfa => ?_
      cases a with
      | some => streamWalk
      | none =>
        have checked : Ok tc (scanNextToken_dispatchBlockIndicators p c) := by
          constructor
          intro e he
          have ho := hb'.ok e he
          have hn := hi s2 c ⟨hr,hu,pend s2 c hr hu,hx,hno,hbare,hfa⟩ e he
          cases e <;> first | exact ho | (solve | cases ho) | exact hn (by simp [IndicatorError,ScanError.ctorIdx])
        refine ok_bind_eq checked fun b hba => ?_
        cases b with
        | some => streamWalk
        | none =>
          have hc := content_ok (tc:=tc) p c gp (hknown s2 c hr hx hfa hba) (hl s2 c hr) (hal s2 c hr hba) (hb s2 c hr)
          have hadj := ok_success_unit (tc:=tc) (adjacent (p:=p) (hm s2 c hr hx) hba)
          unfold p at hc hadj
          streamWalk

end L4YAML.Tests.Guards.StreamGuardWalk
