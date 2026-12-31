import Tests.Guards.Proofs.PlainLoopFacts
import Tests.Guards.Proofs.QuotedPropPrice
import Tests.AdversarialInstantiation.PlainPieceRows
import Tests.AdversarialInstantiation.KeyLine
/-! Item 1023, the pricing step.  Which walks of `hereLeaf_plain_of` item 1019's skeleton gives, by build; the
pieces of `KeySavedE` assembled from named hypotheses; the facts of the plain step inside flow, stated.  A skeleton:
no piece is proved here, nothing is paid. -/
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.NodeWalkPrice L4YAML.Tests.Guards.PlainSides L4YAML.Tests.Guards.PlainSidesCorrected
open L4YAML.Tests.Guards.PlainLoopFacts L4YAML.Tests.Guards.PlainKeyShared
open Tests.AdversarialInstantiation.P1023R
namespace L4YAML.Tests.Guards.PlainKeyPieces

/-! ## (a) The walks item 1019's skeleton gives -/

/-- The open sides of the bare walk, at a member's step: item 1019's five, and `Hd PlainP`, which its table does not
list (`Hd CP` until item 1048; that one is false where the plain starts at `-`, `.`, `?` or `:`, as at `::`). -/
def BareSides : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Front.bare.At s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → Arm.plain.At p c s' →
  Hd PlainP (skipSep (surf i s)) ∧ Pick i s ∧ RouteA i s s' ∧ BlankDone i s' ∧ KeyStop i s s' ∧ KeySavedE i s s'

/-- The marker premise of the landing lemmas at a member's step.  Its supplier is item 1029's `P1029P.markerFreeAt`,
which this file cannot import (it is imported there); `P1033.markerSide` exhibits it. -/
def MarkerSide : Prop := ∀ i s s' p c, ScanPrefix i s → scanNextToken_preprocess s = .ok (some (p, c)) →
  Arm.plain.At p c s' → ¬ SCForbidden (skipSep (surf i s))

/-- **The bare walk, and no other, from `cursor_plain_sidesR`**: it takes `(propsOf s).isEmpty = true`. -/
lemma walk_bare_plain_of (h : BareSides) (hM : MarkerSide) (hV : ValStartR) : WalkM .bare .plain := by
  intro i s s' p c m path hk hC hs hpre ha
  obtain ⟨hcp, hPick, hA, hDone, hY, hK⟩ := h i s s' p c m path hk hC hs hpre ha
  obtain ⟨hB, hE, hL⟩ := plain_shared path hk.1 hpre ha
  exact cursor_plain_sidesR hk.1 hk.2 hC hcp (hM i s s' p c path hpre ha) (bareFront path hk.1 hk.2) hB hPick hA hDone hV hY hK hL hE

/-- the three other fronts do not meet its two hypotheses on the state in front -/
example {s : ScannerState} (hk : Front.prop.At s) : ¬ (propsOf s).isEmpty = true := by simp [hk.2]
example {s : ScannerState} (hk : Front.flow.At s) : s.flowLevel ≠ 0 := hk.1
example {s : ScannerState} (hk : Front.flowKey.At s) : s.flowLevel ≠ 0 := hk.1

/-- The walk behind a property has a landed skeleton, generic in the arm: item 965's five. -/
example := @L4YAML.Tests.Guards.QuotedPropPrice.walk_prop_of .plain

/-- `QuotedPropPrice.KeySaved` when a blank, a break or the end is behind the `:`: what the walk behind a property
can ask of a plain (as stated it reads false at `&x a:b⏎c`). -/
def PropKeySavedE (i : String) (s s' : ScannerState) : Prop :=
  ∀ u e r col, TImplicitKey (skipSep (surf i s)) u e → u = ⟨':' :: r, col⟩ → colonEnd r = true →
    keyOk s' = true ∧ s'.simpleKey.pos.col = L4YAML.Tests.Guards.QuotedPropPrice.KeyCol i s s'
lemma propKeySavedE_of {i : String} {s s' : ScannerState} (h : L4YAML.Tests.Guards.QuotedPropPrice.KeySaved i s s') :
    PropKeySavedE i s s' := fun u e r col hk hu _ => h u e r col hk hu

/-! ## (c) `KeySavedE` from its pieces -/

/-- **`KeySavedE` at a bare `plain` step, from the four pieces**: the save at the preprocessed state (landed), the
key kept by the step, the line (`stays_on_line`, paid) and the column (`plain_at`, paid).  `AllowedPlain` is the
piece item 1026 took as a hypothesis. -/
lemma keySavedE_of_pieces {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hf : s.flowLevel = 0) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s')
    (hA : AllowedPlain s s') (hK : KeptPlain s s') : KeySavedE i s s' := by
  intro u e r col hk hu hr
  have hfl : p.inFlow = false := by
    simp [ScannerState.inFlow, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre, hf]
  obtain ⟨h1, h2, h3⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_post
    (hA p c hpre hat) hfl hpre
  obtain ⟨k1, k2⟩ := hK p c hpre hat
  obtain ⟨r0, hsk, -⟩ := plain_at path hf hpre hat
  have hl := stays_on_line path hf hpre hat p c u e r col hpre hk hu hr
  refine ⟨by simp [keyOk, k1, k2, h1, h2, hl], by rw [k2, h3, hsk]⟩

/-- `AcrossPlain` and `PossiblePlain` are `KeptPlain`'s: one fact of the step. -/
lemma across_of_kept {s s' : ScannerState} (h : KeptPlain s s') : AcrossPlain s s' :=
  fun p c hpre hat _ _ _ => (h p c hpre hat).2
lemma possible_of_kept {s s' : ScannerState} (h : KeptPlain s s') : PossiblePlain s s' :=
  fun p c hpre hat ha hfl => by
    rw [(h p c hpre hat).1]
    exact (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_post ha hfl hpre).1
/-- `ColPlain` outside flow is `plain_at`'s first conjunct. -/
lemma colPlain_of_prefix {i : String} {s s' : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0) :
    ColPlain i s s' := fun p c hpre hat => by
  obtain ⟨r0, hsk, -⟩ := plain_at path hf hpre hat; rw [hsk]

/-- **The plain step's piece is item 1026's `Across`, at the plain step**: `P1026L.across` (`KeyLine.lean`, proved)
gives the twin `AcrossPlain` at a step of a scan prefix; nothing of it is left. -/
lemma acrossPlain_of_across {i : String} {s s' : ScannerState} (path : ScanPrefix i s)
    (hs : scanNextToken s = .ok (some s')) : AcrossPlain s s' :=
  fun p c hpre _ ha hfl hk => Tests.AdversarialInstantiation.P1026L.across i s p s' c path hpre hs ha hfl hk

/-- `KeySavedE` at a bare `plain` step with the key's position cited (`AcrossPlain`): `AllowedPlain` and
`PossiblePlain` are what is left. -/
lemma keySavedE_of_across {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hf : s.flowLevel = 0) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s')
    (hA : AllowedPlain s s') (hP : PossiblePlain s s') (hX : AcrossPlain s s') : KeySavedE i s s' := by
  refine keySavedE_of_pieces path hf hpre hat hA fun q d hq hqa => ?_
  have hfl : q.inFlow = false := by
    simp [ScannerState.inFlow, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s q _ hq, hf]
  have ha := hA q d hq hqa
  have hk := hP q d hq hqa ha hfl
  exact ⟨by rw [hk, (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.preprocess_saved_key_post ha hfl hq).1],
    hX q d hq hqa ha hfl hk⟩

/-- `KeySavedE` at a bare `plain` step with `P1026L.across` spent: `AllowedPlain` and `PossiblePlain` are what is
left (the line is `stays_on_line`'s, the column `plain_at`'s, both paid). -/
lemma keySavedE_of_possible {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hs : scanNextToken s = .ok (some s')) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hat : Arm.plain.At p c s')
    (hA : AllowedPlain s s') (hP : PossiblePlain s s') : KeySavedE i s s' :=
  keySavedE_of_across path hf hpre hat hA hP (acrossPlain_of_across path hs)

/-- **What `bundle_of_prefix`'s fields give of the saved key behind a step**: `ScanBundle.cf`'s `ColFloor.key`
(`Behind`: the saved line is before the cursor's, or the same with the column at or before) and `ScanBundle.kbc`'s
first conjunct (the offset is before the cursor's).  Both are upper bounds under `possible = true`: neither gives
`PossiblePlain` (no field concludes `possible`), `AcrossPlain` (the position saved) or `keyOk`'s line. -/
lemma behind_of_step {i : String} {s s' : ScannerState} (path : ScanPrefix i s)
    (hs : scanNextToken s = .ok (some s')) (hk : s'.simpleKey.possible = true) :
    L4YAML.Proofs.ColFloor.Behind s'.simpleKey.pos s' ∧ s'.simpleKey.pos.offset < s'.offset :=
  have b := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.bundle_of_prefix (path.step hs)
  ⟨b.cf.key hk, b.kbc.1 hk⟩

/-! ## (a) The plain step inside flow: the facts, stated -/

/-- inside flow a `:` ends a key in front of a blank, a break, the end or a flow indicator -/
def flowColonEnd (r : List Char) : Bool :=
  r.head?.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r' || isFlowIndicatorBool c

/-- KEY IN FLOW, the line: the scalar stays on the preprocessed state's line when a one-line key read at the
content character ends at a `:` with a blank, a break, the end or a flow indicator behind it. -/
def FlowStaysOnLine (i : String) (s s' : ScannerState) : Prop :=
  ∀ p c m u r col, scanNextToken_preprocess s = .ok (some (p, c)) → SNsPlainOneLine .flowKey (skipSep (surf i s)) m →
    GOpt SSeparateInLine m u → u = ⟨':' :: r, col⟩ → flowColonEnd r = true → s'.line = p.line

/-- KEY IN FLOW, the key: where such a key is read, a key is possible on the scanner's line (`FlowEntry`'s guard). -/
def FlowKeySaved (i : String) (s s' : ScannerState) : Prop :=
  ∀ m u r col, SNsPlainOneLine .flowKey (skipSep (surf i s)) m → GOpt SSeparateInLine m u → u = ⟨':' :: r, col⟩ →
    flowColonEnd r = true → keyOk s' = true

/-- STOP IN FLOW: `EndNoEntryR` in the flow key's context, where no entry passes a flow indicator. -/
def FlowEndNoEntry (i : String) (s s' : ScannerState) : Prop :=
  ∀ p c, scanNextToken_preprocess s = .ok (some (p, c)) → scanNextToken_dispatchStructural p c = .ok none →
    s'.line = p.line → ∃ g, SNsPlainOneLine .flowKey (skipSep (surf i s)) g ∧ GStar SSWhite g (surf i s') ∧
      ∀ z, ¬ SNbNsPlainInLineEntry .flowKey g z

#print axioms walk_bare_plain_of
#print axioms keySavedE_of_pieces
end L4YAML.Tests.Guards.PlainKeyPieces
