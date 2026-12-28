/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedLeafOrder
public import Tests.Guards.Proofs.OwedSeedProof
public import L4YAML.Proofs.Scanner.AnchorReplay

/-!
# `StartRest a`, split by the token in front (item 1000, PRICED); `StartAtStream a` proved (item 1007)

`StartRest a` follows from two statements, generic in the content arm `a`: the stream's start is the one token in
front, or any other token `rewind` reads no width off stands last.  Item 1007 proves the first, `startAtStream`, for
every content arm; the second, `StartBehindNode a`, is not proved.  No leaf is paid: `StartRest a` still wants both.

**Rule 8.**  `i` is the input; `s`, `s'`, `p`, `r` are scanner states (`r` the state `rewind` projects out of `s'`)
and `c` the character `p` stands at; `L₀`, `v` project `s.tokens`; `a` names the obligation's arm.  No statement
ranges over the scan's history: `first_token` is an invariant of `ScanPrefix i s`, read off `s` alone.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.StartRestSplit
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.OwedAliasRest (lastIs)

/-- `StartRest a` where the stream's start is the one token in front. -/
def StartAtStream (a : Arm) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  (∃ v, s.tokens.toList = [v] ∧ v.val = .streamStart) → Field.start.Holds i s'

/-- `StartRest a` where the last token in front is not the stream's start alone. -/
def StartBehindNode (a : Arm) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  lastIs s (·.isNodeProperty) = false →
  (∀ L₀ v, s.tokens.toList = L₀ ++ [v] → OwedStart.indicator v.val = none ∧ (v.val = .streamStart → L₀ ≠ [])) →
  Field.start.Holds i s'

/-- **`StartRest a` from the two.** -/
lemma startRest_of_split {a : Arm} (hS : StartAtStream a) (hN : StartBehindNode a) : StartRest a := by
  intro i s s' p c m path hO h hpre ha hl hi
  by_cases hv : ∃ v, s.tokens.toList = [v] ∧ v.val = .streamStart
  · exact hS i s s' p c m path hO h hpre ha hv
  · exact hN i s s' p c m path hO h hpre ha hl fun L₀ v e =>
      ⟨hi L₀ v e, fun hs hn => hv ⟨v, by simpa [hn] using e, hs⟩⟩

/-- info: 'L4YAML.Tests.Guards.StartRestSplit.startRest_of_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms startRest_of_split

/-! ## `StartAtStream a`, proved (item 1007) -/

/-- A scan prefix keeps a first token, at byte 0. -/
lemma first_token {i : String} {s : ScannerState} (path : ScanPrefix i s) :
    0 < s.tokens.size ∧ (∀ v, s.tokens[0]? = some v → v.pos.offset = 0) ∧
      L4YAML.Proofs.ScannerCorrectness.SimpleKeyAbove s 1 := by
  induction path with
  | seed =>
    unfold scanSeed
    split
    · simp [L4YAML.Proofs.ScannerCorrectness.SimpleKeyAbove, L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens,
        L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_simpleKey,
        L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_simpleKeyStack, ScannerState.emit, ScannerState.mk',
        ScannerState.currentPos]
    · simp [L4YAML.Proofs.ScannerCorrectness.SimpleKeyAbove, ScannerState.emit, ScannerState.mk', ScannerState.currentPos]
  | step _ h ih =>
    obtain ⟨h0, ho, hk⟩ := ih
    have h1 := L4YAML.Proofs.ScannerCorrectness.scanNextToken_adds_tokens _ _ h
    refine ⟨by omega, fun v e => ho v ?_, L4YAML.Proofs.ScannerCorrectness.scanNextToken_maintains_simpleKeyAbove _ _ h 1 h0 hk⟩
    rw [Array.getElem?_eq_getElem (by omega)] at e ⊢
    rw [← L4YAML.Proofs.ScannerCorrectness.scanNextToken_preserves_prefix _ _ h 1 h0 hk 0 (by omega)]; exact e

/-- The cursor relation at the first byte of a string of the language, behind the stream's start alone. -/
lemma cursor_at_start {i : String} {r : ScannerState} (m : ∃ ev, TraceOf i ev) (hk : parkOf r = .streamStart)
    (hp : propsOf r = []) (hl : levelsOf r = []) (hf : r.flowLevel = 0) (hs : surf i r = ⟨i.toList, 0⟩) :
    Cursor i r := by
  obtain ⟨ev, col, h⟩ := m
  obtain ⟨s₀, hpre, k⟩ := stream_chain h
  obtain ⟨e, hr⟩ := (OwedHere.chain_rest (k (.nil false _))).2
  cases hr; rename_i hc hr
  cases hr; rename_i a e _ hd hr
  have ext : ∀ {x y z : SurfPos}, SLDocumentPrefix x y → GStar SLComment y z → SLDocumentPrefix x z := by
    intro x y z hx hg
    cases hx with
    | comments _ _ h => exact .comments _ _ (L4YAML.Proofs.SurfaceSpan.gstar_append h hg)
    | bom rest _ _ h => exact .bom rest _ _ (L4YAML.Proofs.SurfaceSpan.gstar_append h hg)
  have hh : OwedStatement.Head i r ⟨i.toList, 0⟩ a e := by
    simpa [OwedStatement.Head, BlockHead, Node, hf, hp, hk] using
      TSeq.mk (P := Lift SLDocumentPrefix) _ _ _ _ _ ⟨ext hpre hc.1, rfl⟩ hd
  exact ⟨_, _, by rw [hs, hl]; exact .mk _ _ _ _ _ hh (.mk _ _ _ _ _ ⟨rfl, rfl⟩ hr), rfl⟩

/-- **`StartAtStream a`, every content arm.**  Behind the stream's start alone the pending node starts at byte 0. -/
lemma startAtStream {a : Arm} (hm : a ∈ OwedStart.content) : StartAtStream a := by
  intro i s s' p c m path hO _ hpre ha ⟨v, hl, hv⟩ hpend
  obtain ⟨N, T, ht, hr', hT, hfl, hfs⟩ := OwedStart.content_step hm hpre ha
  have hreal : isReal v = true := by simp [isReal, hv]
  have hR : realToks s = [v] := by simp [realToks, hl, hreal]
  have hk : target s' = 1 := by
    rw [OwedStart.target_push hr' hT, hR, List.dropWhile_cons_of_neg (by simp [hv, YamlToken.isNodeProperty])]; rfl
  have hcut : cutAt s'.tokens.toList (target s') = [v] := by
    rw [ht, hl, hk]; simpa using OwedStart.cutAt_all (N ++ [T]) hreal []
  have htk : s.tokens = #[v] := Array.toList_inj.1 hl
  have ho : v.pos.offset = 0 := (first_token path).2.1 v (by simp [htk])
  have hrw : rewind i s' = some (OwedStart.startAt i s' [v] 0) := by
    have hp' : ¬ target s' = (realToks s').length := hpend
    rw [OwedStart.rewind_eq]; simp [hp', hcut, OwedStart.startOff, hv, ho]
  have hc0 : PositionalStepFacts.cursorOf i 0 = (0, 0) :=
    CursorReplayAgreement.cursorOf_eq_cursorAt (pre := []) (rest := i.toList) rfl (by simp)
  have hf0 : s.flowLevel = 0 := by
    have h := hO.flow
    rw [L4YAML.Proofs.FlowReplay.FlowReplay, htk] at h
    have h1 : s.flowStack.toList = [] := by simpa [L4YAML.Proofs.FlowReplay.flowReplay, L4YAML.Proofs.FlowReplay.flowStep, hv] using h.1
    rw [h.2, ← Array.length_toList, h1]; rfl
  refine ⟨_, hrw, cursor_at_start m ?_ ?_ ?_ (hfl.trans hf0) ?_⟩
  · simp [parkOf, propsOf, OwedStart.startAt, hv, YamlToken.isNodeProperty, isDirective]
  · simp [propsOf, OwedStart.startAt, hv, YamlToken.isNodeProperty]
  · simp [levelsOf, OwedStart.startAt, L4YAML.Proofs.IndentReplay.replay, L4YAML.Proofs.IndentReplay.act, hv]
  · simp only [surf, surfAt, OwedStart.startAt, hc0]
    cases i.toList <;> simp [dropBytes]

/-- info: 'L4YAML.Tests.Guards.StartRestSplit.startAtStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms startAtStream

/-- **The alias arm takes no step from the stream's start alone**: no anchor is defined there, so the `*` arm of the
dispatcher answers `undefinedAlias`.  `startAtStream` at `Arm.alias` is vacuous. -/
lemma alias_not_at_stream {i : String} {s s' p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : Arm.alias.At p c s') :
    ¬ ∃ v, s.tokens.toList = [v] ∧ v.val = .streamStart := by
  rintro ⟨v, hl, hv⟩
  obtain ⟨rfl, hd⟩ := ha
  have h := L4YAML.Proofs.AnchorReplay.anchorReplay_of_prefix path
  rw [L4YAML.Proofs.AnchorReplay.AnchorReplay,
    Array.toList_inj.1 (show s.tokens.toList = #[v].toList from hl)] at h
  have h0 : (adOf p).definedAnchors = #[] := by
    have hp := L4YAML.Proofs.AnchorReplay.preprocess_da s p _ hpre
    have : s.definedAnchors = #[] := by
      apply Array.toList_inj.1
      simpa [L4YAML.Proofs.AnchorReplay.anchorReplay, L4YAML.Proofs.AnchorReplay.anchorStep, hv] using h
    unfold adOf; split <;> simp [hp, this]
  unfold scanNextToken_dispatchContent at hd
  simp [h0] at hd
  split at hd <;> simp [bind, Except.bind] at hd

-- The profile of `alias_not_at_stream`: no `sorryAx`; the standard three and `native_decide` call sites inherited
-- from the library (through `anchorReplay_of_prefix`), checked name by name below.
#guard_msgs (drop info) in
#print axioms alias_not_at_stream

open Lean Elab Command in
run_cmd do
  let ax ← liftCoreM (collectAxioms ``alias_not_at_stream)
  unless ax.all fun a => a ∈ [``propext, ``Classical.choice, ``Quot.sound] ||
      (a.toString.splitOn "._native.native_decide.ax_").length == 2 do
    throwError "alias_not_at_stream: axioms {ax}"

end L4YAML.Tests.Guards.StartRestSplit
