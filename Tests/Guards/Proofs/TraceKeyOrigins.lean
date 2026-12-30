import Tests.Guards.Proofs.TraceColonRest
import L4YAML.Proofs.Serialization.TraceOf.ContentTransports

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace L4YAML.Tests.Guards.CloseKeyRoute

/-- A key open's actual producer. Retain the exact starting state, successful opening
step and the remaining route obligation; a directive-only residue is impossible. -/
def OpenProducer (input : String) (P : ScannerState → Prop) (p : ScannerState) : Prop :=
  P p ∧ ∃ a b c, ScanPrefix input a ∧ scanNextToken a = .ok (some b) ∧
    a.flowLevel = 0 ∧ 1 ≤ b.flowLevel ∧ scanNextToken_preprocess a = .ok (some (p,c)) ∧
    KeyOpenResidue ⟨input.toList, 0⟩ a p ∧ (PropStepClear input a → PropOpenOwed a p)

/-- The path remembers the producer rather than merely its landing. This holds through
all positive-depth steps, regardless of nesting depth. -/
lemma retain_open_producer {input : String} {P : ScannerState → Prop} {s : ScannerState}
    (h : KeyOpenPathOn P input s) : KeyOpenPathOn (OpenProducer input P) input s := by
  induction h with
  | @opened a b p c path h_ok h0 h1 hp hr hP =>
    have h_no := open_no_residue (dirInv_of_prefix path).2 h_ok h0 h1
    have hr' : KeyOpenResidue ⟨input.toList, 0⟩ a p ∧ (PropStepClear input a → PropOpenOwed a p) :=
      hr.resolve_left (fun h => h_no (.inl h))
    exact .opened path h_ok h0 h1 hp hr ⟨hP, a,b,c,path,h_ok,h0,h1,hp,hr'.1,hr'.2⟩
  | step _ h_ok h1 h1' ih => exact ih.step h_ok h1 h1'

/-- At the close, the owed producer and the three restored fields are available together. -/
lemma close_producer {input : String} {P : ScannerState → Prop} {s t : ScannerState}
    (h : KeyOpenPathOn P input s) (h_ok : scanNextToken s = .ok (some t)) (h0 : t.flowLevel = 0) :
    ∃ p, OpenProducer input P p ∧ t.simpleKey = p.simpleKey ∧
      t.implicitValueLine = p.implicitValueLine ∧ t.indents = p.indents := by
  obtain ⟨_,p,_,_,_,hP,hk,hiv,hi⟩ := (retain_open_producer h).close h_ok h0
  exact ⟨p,hP,hk,hiv,hi⟩

/-- Exact state-local demand of an inherited colon, not a surrogate scan predicate. -/
def InheritedColon (s : ScannerState) : Prop :=
  ∃ p t, scanNextToken_preprocess s = .ok (some (p,':')) ∧ IndicatorStep p t ':' ∧
    p.simpleKey.pos.offset ≠ p.offset ∧ p.simpleKey.possible ≠ false ∧
    ¬ ∃ l, p.explicitKeyLine = some l ∧ l ≠ p.line ∧ p.simpleKey.pos.line = l

/-- Executable observation of the exact demand, including the directive gate. -/
def inheritedColonB (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, ':')) =>
    !p.directivesPresent && p.simpleKey.pos.offset != p.offset && p.simpleKey.possible &&
    (match p.explicitKeyLine with | some l => l == p.line || p.simpleKey.pos.line != l | none => true) &&
    (match scanNextToken_dispatchBlockIndicators (adOf p) ':' with | .ok (some _) => true | _ => false)
  | _ => false

lemma explicit_guard_iff (p : ScannerState) :
    (match p.explicitKeyLine with | some l => l == p.line || p.simpleKey.pos.line != l | none => true) = true ↔
      ¬ ∃ l, p.explicitKeyLine = some l ∧ l ≠ p.line ∧ p.simpleKey.pos.line = l := by
  cases h : p.explicitKeyLine with
  | none => simp
  | some l =>
    simp only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,Option.some.injEq]
    constructor
    · rintro (h | h) ⟨m, rfl, hm, hk⟩
      · exact hm h
      · exact h hk
    · intro h
      by_cases hl : l = p.line
      · exact .inl hl
      · exact .inr (fun hk => h ⟨l,rfl,hl,hk⟩)

lemma inheritedColonB_iff (s : ScannerState) : inheritedColonB s = true ↔ InheritedColon s := by
  constructor
  · intro h
    unfold inheritedColonB at h
    split at h
    · rename_i p hp
      simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at h
      obtain ⟨⟨⟨⟨hd,hoff⟩,hposs⟩,he⟩,hok⟩ := h
      split at hok
      · rename_i t ht
        exact ⟨p,t,hp,⟨hd,ht⟩,hoff,by simp [hposs],(explicit_guard_iff p).mp he⟩
      · cases hok
    · cases h
  · rintro ⟨p,t,hp,hi,hoff,hposs,he⟩
    have hd := hi.1
    have ht := hi.2
    change scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some t) at ht
    have hpos : p.simpleKey.possible = true := by simpa using hposs
    unfold inheritedColonB
    simp only [hp,hd,ht,hpos,Bool.not_false,Bool.true_and,Bool.and_true,bne_iff_ne,Bool.and_eq_true]
    exact ⟨hoff,(explicit_guard_iff p).mpr he⟩

def KeyCarrier (sp : SurfPos) (s : ScannerState) : Prop :=
  (∃ pr, TKeyFrames0 pr sp s) ∨ (∃ pr, TKeyStay0 pr sp s)

/-- The existing key proposition is exactly a demand for a carrier, and only then. -/
lemma colonKey_iff_demand {sp : SurfPos} {s : ScannerState} :
    ColonKey sp s ↔ (InheritedColon s → KeyCarrier sp s) := by
  constructor
  · rintro h ⟨p,t,hp,hi,hpos,hposs,hex⟩
    rcases h p t hp hi with hF | hS | hf | hn | he
    · exact .inl hF
    · exact .inr hS
    · exact (hpos hf).elim
    · exact (hposs hn).elim
    · exact (hex he).elim
  · intro h p t hp hi
    by_cases hf : p.simpleKey.pos.offset = p.offset
    · exact .inr (.inr (.inl hf))
    by_cases hn : p.simpleKey.possible = false
    · exact .inr (.inr (.inr (.inl hn)))
    by_cases he : ∃ l, p.explicitKeyLine = some l ∧ l ≠ p.line ∧ p.simpleKey.pos.line = l
    · exact .inr (.inr (.inr (.inr he)))
    rcases h ⟨p,t,hp,hi,hf,hn,he⟩ with hF | hS
    · exact .inl hF
    · exact .inr (.inl hS)

lemma propColonKey_iff_demand {sp : SurfPos} {s : ScannerState} :
    PropColonKey sp s ↔ (InheritedColon s → KeyCarrier sp s) :=
  ⟨fun h => colonKey_iff_demand.mp h.colonKey, fun h => .inr (colonKey_iff_demand.mpr h)⟩

lemma propAheadFree_iff_demand {sp : SurfPos} {s : ScannerState} :
    PropAheadFree sp s ↔ ∀ p c t, scanNextToken_preprocess s = .ok (some (p,c)) →
      ContentStep p t c → scanNextToken s = .ok (some t) → t.simpleKeyAllowed = false →
      PropLast s → ¬ PropOwed s p t c → InheritedColon t → KeyCarrier sp t := by
  constructor
  · intro h p c t hp hc hs ha hl ho hd
    exact colonKey_iff_demand.mp (h p c t hp hc hs ha hl ho) hd
  · intro h p c t hp hc hs ha hl ho
    exact colonKey_iff_demand.mpr (h p c t hp hc hs ha hl ho)

/-- The remaining flow-close side has precisely this producer-to-carrier cut. It
retains the original side hypotheses and exposes the actual open's residue. -/
lemma closeKeyRest_of_producer {input : String}
    (h : ∀ s t p, CloseStep input s t →
      KeyOpenPathOn (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input s →
      OpenProducer input (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) p →
      t.simpleKey = p.simpleKey → t.implicitValueLine = p.implicitValueLine → t.indents = p.indents →
      InheritedColon t → KeyCarrier ⟨input.toList, 0⟩ t) : SideCloseKeyRest input := by
  intro s t C path
  obtain ⟨p,hP,hk,hiv,hi⟩ := close_producer path C.1 C.2.2.1
  exact propColonKey_iff_demand.mpr (h s t p C path hP hk hiv hi)

/-- A reachable, depth-zero state can demand an inherited colon only if its saved
key is still possible on its own line, and the next preprocess stays on that line.
This is independent of the content/flow producer. -/
lemma inherited_colon_same_line {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s) :
    s.simpleKeyAllowed = false ∧ s.simpleKey.possible = true ∧ s.simpleKey.pos.line = s.line := by
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hkept : KeyKept p := by
    intro l hl
    by_cases he : l = p.line
    · exact .inl he
    · exact .inr ⟨hpos, fun h => hex ⟨l,hl,he,h⟩⟩
  have hposs' : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hnf hposs' hkept
  have hkey : p.simpleKey = s.simpleKey := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have ha : s.simpleKeyAllowed = false := by
    cases hf : s.simpleKeyAllowed with
    | false => rfl
    | true =>
      exact (hpos (by rw [(L4YAML.Proofs.EntryBoundaryLayout.preprocess_saved_key_fresh hf hnf hp).2]; rfl)).elim
  have hsposs : s.simpleKey.possible = true := by rw [← hkey]; exact hposs'
  have hbehind := (bundle_of_prefix path).cf.key hsposs
  unfold L4YAML.Proofs.ColFloor.Behind at hbehind
  have hge := preprocess_line_ge hp
  rw [hkey] at hline
  exact ⟨ha,hsposs,by omega⟩

/-- The common demand also requires both same-line scanner gates to be down.
This covers the document-marker and implicit-value cases at any of the three origins. -/
lemma inherited_colon_gates {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s) :
    s.implicitValueLine ≠ some s.line ∧ s.markerOnLine = false := by
  have hs := inherited_colon_same_line path h0 hd
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hkept : KeyKept p := by
    intro l hl
    by_cases he : l = p.line
    · exact .inl he
    · exact .inr ⟨hpos, fun h => hex ⟨l,hl,he,h⟩⟩
  have hposs' : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hnf hposs' hkept
  have hkey : p.simpleKey = s.simpleKey := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have hpl : p.line = s.line := by rw [hkey,hs.2.2] at hline; exact hline.symm
  have hd' : (p.implicitValueLine == some p.line) = false ∧ p.markerOnLine = false := by
    have h := hi.2
    have hnf' : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
    change scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some t) at h
    have he := L4YAML.Proofs.StreamAccum.scanValue_ok_sameLine_false
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h) hnf'
    unfold adOf at he
    split at he <;> exact he
  rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp,hpl] at hd'
  have hv : s.implicitValueLine ≠ some s.line := by simpa using hd'.1
  refine ⟨hv, ?_⟩
  have hm := hd'.2
  unfold ScannerState.markerOnLine at hm ⊢
  rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine _ _ _ hp,hpl] at hm
  exact hm

/-- One proof discharges the multiline, impossible-key and fresh-key cases for
all three key-demand producers. It does not assume parse success. -/
lemma colonKey_of_no_live_same_line {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hn : ¬ (s.simpleKeyAllowed = false ∧ s.simpleKey.possible = true ∧ s.simpleKey.pos.line = s.line)) :
    ColonKey ⟨input.toList,0⟩ s :=
  colonKey_iff_demand.mpr fun h => (hn (inherited_colon_same_line path h0 h)).elim

/-- In particular, closing an arbitrarily nested collection on a different line to
its restored key cannot demand a key carrier afterwards. -/
lemma close_key_multiline {input : String} {P : ScannerState → Prop} {s t : ScannerState}
    (C : CloseStep input s t) (path : KeyOpenPathOn P input s)
    (h : ∀ p, OpenProducer input P p → t.simpleKey = p.simpleKey →
      t.implicitValueLine = p.implicitValueLine → t.indents = p.indents → p.simpleKey.pos.line ≠ t.line) :
    PropColonKey ⟨input.toList,0⟩ t := by
  obtain ⟨p,hP,hk,hiv,hi⟩ := close_producer path C.1 C.2.2.1
  exact .inr (colonKey_of_no_live_same_line (C.2.2.2.1.step C.1) C.2.2.1
    (fun hn => h p hP hk hiv hi (by rw [← hk]; exact hn.2.2)))

/-- The three remaining key-side producers, projected to the state whose next
colon could matter. These constructors reproduce the original side hypotheses. -/
inductive KeyDemandOrigin (input : String) : ScannerState → Prop where
  | key {s t p c} : BaseStep input s t → t.flowLevel = 0 →
      scanNextToken_preprocess s = .ok (some (p,c)) → ContentStep p t c →
      t.simpleKeyAllowed = false → KeyOwed ⟨input.toList,0⟩ s p t c →
      (PropLast s → PropOwed s p t c) →
      (c = '&' ∨ c = '!' → PropStepClear input s → PropRunOwed s p c) → KeyDemandOrigin input t
  | ahead {s u p c t} : BaseStep input s u → u.flowLevel = 0 → ¬ PropValueStep s u → ¬ PropSeqStep s u →
      (∀ q d, scanNextToken_preprocess s = .ok (some (q,d)) → ContentStep q u d →
        d = '&' ∨ d = '!' → KeyOwed ⟨input.toList,0⟩ s q u d ∧
          (PropStepClear input s → PropRunOwed s q d)) →
      scanNextToken_preprocess u = .ok (some (p,c)) → ContentStep p t c →
      scanNextToken u = .ok (some t) → t.simpleKeyAllowed = false → PropLast u →
      ¬ PropOwed u p t c → KeyDemandOrigin input t
  | close {s t} : CloseStep input s t →
      KeyOpenPathOn (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input s → KeyDemandOrigin input t

def RemainingKeyDemand (input : String) : Prop :=
  ∀ t, KeyDemandOrigin input t → InheritedColon t → KeyCarrier ⟨input.toList,0⟩ t

/-- Exact two-way reduction, not an implication which could lose a side. -/
lemma remaining_key_demand_iff (input : String) :
    RemainingKeyDemand input ↔ SideKey input ∧ SideAheadRest input ∧ SideCloseKeyRest input := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro s t p c B hz hp hc ha hk hpo hr
      exact propColonKey_iff_demand.mpr (h t (.key B hz hp hc ha hk hpo hr))
    · intro s u B hz hv hs hr
      apply propAheadFree_iff_demand.mpr
      intro p c t hp hc ht ha hl ho hd
      exact h t (.ahead B hz hv hs hr hp hc ht ha hl ho) hd
    · intro s t C path
      exact propColonKey_iff_demand.mpr (h t (.close C path))
  · rintro ⟨hk,ha,hc⟩ t origin hd
    cases origin with
    | key B hz hp hs hf ho hpo hr => exact propColonKey_iff_demand.mp (hk _ _ _ _ B hz hp hs hf ho hpo hr) hd
    | ahead B hz hv hs hr hp hcs ht hap hl ho =>
      exact propAheadFree_iff_demand.mp (ha _ _ B hz hv hs hr) _ _ _ hp hcs ht hap hl ho hd
    | close C path => exact propColonKey_iff_demand.mp (hc _ _ C path) hd

lemma KeyDemandOrigin.reached {input : String} {t : ScannerState} (h : KeyDemandOrigin input t) :
    ScanPrefix input t ∧ t.flowLevel = 0 := by
  cases h with
  | key B hz => exact ⟨B.2.2.1.step B.1,hz⟩
  | ahead B hz _ _ _ hp hc ht =>
    have hf := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    change _ = (adOf _).flowLevel at hf
    rw [adOf_flowLevel,L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp,hz] at hf
    exact ⟨(B.2.2.1.step B.1).step ht,hf⟩
  | close C => exact ⟨C.2.2.2.1.step C.1,C.2.2.1⟩

/-- The single remaining key-demand obligation needs only live same-line keys
outside the implicit-value and document-marker lines. This is equivalent, not a
new assumption: the common scanner lemma forces these facts at every demand. -/
lemma remaining_key_demand_iff_live (input : String) : RemainingKeyDemand input ↔
    (∀ t, KeyDemandOrigin input t → t.simpleKeyAllowed = false → t.simpleKey.possible = true →
      t.simpleKey.pos.line = t.line → t.implicitValueLine ≠ some t.line → t.markerOnLine = false →
      InheritedColon t → KeyCarrier ⟨input.toList,0⟩ t) := by
  constructor
  · intro h t ho _ _ _ _ _ hd; exact h t ho hd
  · intro h t ho hd
    obtain ⟨path,h0⟩ := ho.reached
    obtain ⟨ha,hp,hl⟩ := inherited_colon_same_line path h0 hd
    obtain ⟨hv,hm⟩ := inherited_colon_gates path h0 hd
    exact h t ho ha hp hl hv hm hd

/-- With the actual universal colon proof, all 25 trace sides are exactly equivalent
 to two frame-producing sides and one common key-demand theorem. No side statement has
 been narrowed and the reverse implication rules out a dropped obligation. -/
lemma remaining_trace_sides_iff (input : String) :
    TraceSides input ↔ SideContentRest input ∧ SideIndicatorRest input ∧ RemainingKeyDemand input := by
  constructor
  · intro h
    exact ⟨h.contentRest,h.indicatorRest,(remaining_key_demand_iff input).mpr ⟨h.key,h.aheadRest,h.closeKeyRest⟩⟩
  · rintro ⟨content,indicator,demand⟩
    obtain ⟨key,ahead,close⟩ := (remaining_key_demand_iff input).mp demand
    exact ⟨sideDirective input,sideContentNode input,content,sideIndicatorNode input,indicator,
      sideColonNodeBreak input,sideColonKeySide input,sideColonExplicit input,sideColonLine input,sideColonNoKey input,
      L4YAML.Tests.Guards.TraceColonRest.sideColonRest_complete input,key,sideKeyStay input,sideAheadValue input,
      sideAheadSeq input,ahead,sideOpenProp input,sideOpenNode input,sideOpenReal input,sideOpenRest input,
      sideCloseLine input,sideCloseKeyValue input,sideCloseKeySeq input,close,sideCloseAhead input⟩

end L4YAML.Tests.Guards.CloseKeyRoute
end

section
/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# SideColonRest: the remaining colon side of the trace capstone

The path to `parse_iff_grammar` is `TraceSides.colonRest`, through
`framesColonGap_of_sides` and the trace leaf. At a successful block colon the
key is possible; a fresh key right of the level cannot be behind a finished
node or a non-entry white run. At or to the left, the cursor is at the
mapping level, its key is fresh, and a same-line landing off column zero
would have been preceded by an indicator strictly past the top. The latter
is impossible. This uses `KeySlot.kept_along`, `StepFacts` and the existing
scan bundle, with no additional invariant, scanner change or history index.
-/

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness

namespace L4YAML.Tests.Guards.TraceIndicatorRoute

open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.KeySlot
open L4YAML.Proofs.CursorReplay

private lemma fresh_of_possible_offset {sc p : ScannerState} {c : Char}
    (B : KeysBehindCursor sc)
    (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hposs : p.simpleKey.possible = true)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    p.simpleKeyAllowed = true := by
  cases hfalse : p.simpleKeyAllowed with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
    have ha : u.simpleKeyAllowed = false := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        saveSimpleKey_allowed] at hfalse
      exact hfalse
    have hkey : p.simpleKey = sc.simpleKey := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
        (saveSimpleKey_stale ha).1]
      rcases hu with rfl | rfl
      · exact skipToContent_preserves_simpleKey _ _ hw
      · show (unwindIndents w w.col).simpleKey = sc.simpleKey
        rw [unwindIndents_preserves_simpleKey]
        exact skipToContent_preserves_simpleKey _ _ hw
    have hlt := B.1 (by rwa [← hkey] : sc.simpleKey.possible = true)
    have hle := preprocess_offset_ge sc p c hp
    rw [← hkey] at hlt
    omega


private lemma whites_preserve_lineBreaks {a z : SurfPos} (h : GStar SSWhite a z) :
    ∀ pre : List Char, ∃ w, a.chars = w ++ z.chars ∧ lineBreaks (pre ++ w) = lineBreaks pre := by
  induction h with
  | nil a => intro pre; exact ⟨[], rfl, by simp⟩
  | cons a b z hw hs ih =>
    cases hw with
    | space rest col =>
      intro pre
      obtain ⟨w, he, hl⟩ := ih (pre ++ [' '])
      refine ⟨' ' :: w, by simpa using he, ?_⟩
      have h := lineBreaks_snoc pre ' '
      rw [show pre ++ ' ' :: w = (pre ++ [' ']) ++ w by simp, hl, h]
      simp
    | tab rest col =>
      intro pre
      obtain ⟨w, he, hl⟩ := ih (pre ++ ['\t'])
      refine ⟨'\t' :: w, by simpa using he, ?_⟩
      have h := lineBreaks_snoc pre '\t'
      rw [show pre ++ '\t' :: w = (pre ++ ['\t']) ++ w by simp, hl, h]
      simp


private lemma white_line_eq {sc p : ScannerState} {a z : SurfPos}
    (ha : ScannerSurfCorr sc a) (hz : ScannerSurfCorr p z)
    (hi : p.input = sc.input) (hw : GStar SSWhite a z) : p.line = sc.line := by
  obtain ⟨pre, hp, -⟩ := ha.input_prefix
  obtain ⟨w, he, hl⟩ := whites_preserve_lineBreaks hw pre
  have h1 := (ha.line_col pre hp).2.2.2.1
  have hp' : p.input.toList = (pre ++ w) ++ z.chars := by rw [hi, hp, he, List.append_assoc]
  have h2 := (hz.line_col (pre ++ w) hp').2.2.2.1
  omega


private lemma preprocess_allowed_of_line_eq {sc p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hl : p.line = sc.line) :
    p.simpleKeyAllowed = sc.simpleKeyAllowed := by
  obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hlu : u.line = w.line := by
    rcases hu with rfl | rfl
    · rfl
    · exact unwindIndents_preserves_line _ _
  have hlw : w.line = sc.line := by
    rw [← hlu, ← hl, hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have haw : w.simpleKeyAllowed = sc.simpleKeyAllowed := by
    unfold skipToContent at hw
    exact skipToContentLoop_allowed_of_line_eq _ hw hlw
  rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_allowed]
  rcases hu with rfl | rfl
  · exact haw
  · show (unwindIndents w w.col).simpleKeyAllowed = sc.simpleKeyAllowed
    rw [L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed, haw]


private lemma content_flag_implies_blockScalar {sc s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent sc c = .ok s') (ha : s'.simpleKeyAllowed = true) :
    c = '|' ∨ c = '>' := by
  by_cases hbs : c = '|' ∨ c = '>'
  · exact hbs
  exfalso
  unfold scanNextToken_dispatchContent at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i t ht
        have he := Except.ok.inj h
        subst s'
        exact Bool.noConfusion ((L4YAML.Proofs.EntryBoundaryLayout.scanAnchorOrAlias_simpleKeyAllowed_false ht).symm.trans ha)
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · rename_i t ht
            split at h
            · cases h
            · have he := Except.ok.inj h
              subst s'
              exact Bool.noConfusion ((L4YAML.Proofs.EntryBoundaryLayout.scanAnchorOrAlias_simpleKeyAllowed_false ht).symm.trans ha)
    · split at h
      · split at h
        · cases h
        · exact Bool.noConfusion ((L4YAML.Proofs.EntryBoundaryLayout.scanTag_simpleKeyAllowed_false h).symm.trans ha)
      · split at h
        · rename_i hc
          exact hbs (by simpa using hc)
        · split at h
          · split at h
            · cases h
            · rename_i t ht
              split at h <;> (have he := Except.ok.inj h; subst s')
              all_goals exact Bool.noConfusion ((scanDoubleQuoted_simpleKeyAllowed_false ht).symm.trans ha)
          · split at h
            · split at h
              · cases h
              · rename_i t ht
                split at h <;> (have he := Except.ok.inj h; subst s')
                all_goals exact Bool.noConfusion ((scanSingleQuoted_simpleKeyAllowed_false ht).symm.trans ha)
            · split at h
              · exact Bool.noConfusion ((scanPlainScalar_simpleKeyAllowed_false h).symm.trans ha)
              · cases h


/-- A fresh block colon across only whitespace, off column zero, follows a block indicator.
The flag excludes content except block scalars, whose off-line stop excludes the colon. -/
private lemma fresh_white_block_indicator {input : String} {sc p s' : ScannerState} {ch : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ch)))
    (hi : IndicatorStep p s' ch) (hch : ch = '-' ∨ ch = '?' ∨ ch = ':') (hflag : p.simpleKeyAllowed = true)
    {a z : SurfPos} (ha : ScannerSurfCorr sc a) (hz : ScannerSurfCorr p z)
    (hw : GStar SSWhite a z) (hnz : a.col ≠ 0) :
    ∃ t, sc.tokens.back? = some t ∧ L4YAML.Proofs.StepFacts.blockInd t.val = true ∧
      L4YAML.Proofs.StepFacts.indicator t.val = some 1 := by
  have hl := white_line_eq ha hz (L4YAML.Proofs.TabIndentBridge.preprocess_input hp) hw
  have hflagSc := (preprocess_allowed_of_line_eq hp hl).symm.trans hflag
  have hscnz : sc.col ≠ 0 := by rw [← ha.col_eq]; exact hnz
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hnfad : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
  have hndsl : sc.docStartLine ≠ some sc.line := by
    have h := (dispatchBlock_ok_sameLine_false hi.2 hnfad).2.1
    have hdsl := preprocess_preserves_docStartLine _ _ _ hp
    change ((adOf p).docStartLine == some (adOf p).line) = false at h
    unfold adOf at h
    split at h <;> change (p.docStartLine == some p.line) = false at h
    all_goals
      rw [hdsl, hl] at h
      simpa using h
  have hdp : sc.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hi.1
  cases path with
  | seed =>
    unfold scanSeed at hscnz
    split at hscnz
    · simp only [ScannerState.consumeBOM, ScannerState.advance] at hscnz
      repeat' split at hscnz
      all_goals simp at hscnz
    · simp [ScannerState.emit, ScannerState.mk'] at hscnz
  | step path hstep =>
    obtain ⟨q, c, hq, hk⟩ := step_kind hstep
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi0⟩ | ⟨-, -, hc⟩
    · rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp
      cases hdp
    · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
      · exact (hndsl (scanDocumentStart_docStartLine _)).elim
      · exact (L4YAML.Proofs.LineOpenGuard.LineTailSuffix.no_content_across_whites
          ((L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_restTailSuffix ha.end_eq hm).to_surface ha)
          hw (L4YAML.Proofs.LineOpenGuard.head_of_peek hz (preprocess_some_peek hp))
          (by rcases hch with rfl | rfl | rfl <;> decide)
          (by rcases hch with rfl | rfl | rfl <;> decide)
          (by rcases hch with rfl | rfl | rfl <;> decide)).elim
    · rcases L4YAML.Proofs.StepFacts.flow_elim hf with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, he⟩
      · have := L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel (adOf q); omega
      · cases hflagSc
      · have := L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel (adOf q); omega
      · cases hflagSc
      · have hfl := scanFlowEntry_preserves_flowLevel _ _ he
        have hfa := flow_dispatch_open hf (by omega : (adOf q).flowLevel = 0)
        omega
    · rcases dispatchBlockIndicators_indicator_of_some hi0.2 with rfl | rfl | rfl
      · have ht := L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ (dispatchBlock_dash_scanBlockEntry hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .blockEntry := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl⟩
      · have ht := L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ (dispatchBlock_question_scanKey hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .key := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl⟩
      · have ht := TPendingNode.scanValue_tokens _ _ (dispatchBlock_colon_scanValue hi0.2)
        obtain ⟨t, hback, hv⟩ : ∃ t, sc.tokens.back? = some t ∧ t.val = .value := by
          rw [ht]; simp [ScannerState.emit]
        exact ⟨t, hback, by rw [hv]; rfl, by rw [hv]; rfl⟩
    · have hbs := content_flag_implies_blockScalar hc.2.2 hflagSc
      rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_blockScalar_restOffLine hbs ha.end_eq hc.2.2 with h | h
      · exact (hscnz h).elim
      · have hx := (h.to_surface ha).across_whites hw
          (L4YAML.Proofs.LineOpenGuard.head_of_peek hz (preprocess_some_peek hp)) (by rcases hch with rfl | rfl | rfl <;> decide)
        exact ((by rcases hch with rfl | rfl | rfl <;> unfold L4YAML.Proofs.LineOpenGuard.OffLine <;> decide : ¬ L4YAML.Proofs.LineOpenGuard.OffLine ch) hx).elim


lemma left_preprocess_fresh {input : String} {sc p : ScannerState} {ch : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ch)))
    (hle : (p.col : Int) ≤ p.currentIndent) :
    p.simpleKey.pos = p.currentPos := by
  have b := bundle_of_prefix path
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix path).1 h0) hnf hp
  have hline : p.simpleKey.pos.line = p.line := by
    apply Classical.byContradiction
    intro hne
    have h := L4YAML.Proofs.StaleCursorFloor.preprocess_preserves_StaleKeyCursorFloor hp b.scf hnf hposs hne
    omega
  have htop := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hp b.lkt b.cf).1 hposs hline
  rcases htop with h | ⟨hfloor, _⟩
  · exact h
  obtain ⟨a, ha⟩ := corr_of_prefix path
  obtain ⟨z, hz⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr _ _ ha _ _ hp
  have hc := cursorInv_of_prefix path
  have atSc := at_of_corr hc.1 ha hc.2
  have atP := at_of_corr (preprocess_cur hp hc.1) hz
    ((L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans hc.2)
  have hR := (kept_along path).preprocess atSc atP hp
  have hs := (hR.1 hposs).1
  unfold SlotOf at hs
  split at hs
  · exact hs.symm
  · have hpast := hs.2.2.1
    unfold Past at hpast
    change p.simpleKey.pos.line < p.line ∨
      p.simpleKey.pos.line = p.line ∧ p.simpleKey.pos.col < p.col at hpast
    omega


lemma left_indicator_no_stay {input : String} {sc p s' : ScannerState} {ch : Char}
    (path : ScanPrefix input sc) (h0 : sc.flowLevel = 0)
    (hp : scanNextToken_preprocess sc = .ok (some (p, ch)))
    (hi : IndicatorStep p s' ch) (hch : ch = '-' ∨ ch = '?' ∨ ch = ':')
    (hle : (p.col : Int) ≤ p.currentIndent) :
    ¬ StayResidue ⟨input.toList, 0⟩ sc p ch := by
  rintro ⟨a, z, ha, hz, hw, hnz⟩
  have b := bundle_of_prefix path
  have hfresh := left_preprocess_fresh path h0 hp hle
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix path).1 h0) hnf hp
  have hflag := fresh_of_possible_offset b.kbc hp hposs (by rw [hfresh]; rfl)
  obtain ⟨t, ht, hbi, hwd⟩ := fresh_white_block_indicator path h0 hp hi hch hflag ha hz hw hnz
  have h1 := L4YAML.Proofs.StepFacts.atIndent_of_prefix path h0 t (by rw [ht]; simp) hbi
  have h2 := (L4YAML.Proofs.StepFacts.behind_of_prefix path).1 t (by rw [ht]; simp) 1 (by rw [hwd]; simp)
  have hcol : sc.col ≤ p.col := by rw [← ha.col_eq, ← hz.col_eq]; exact gstar_white_col_le hw
  have hind := preprocess_currentIndent_le hp b.mono b.base
  omega


open L4YAML.Tests.Guards.CloseKeyRoute

/-- Any inherited key's colon lands strictly right of the top level. In particular,
no frame carrier is demanded by a colon which merely resumes an existing level. -/
lemma inherited_colon_right {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) {p t : ScannerState}
    (hp : scanNextToken_preprocess s = .ok (some (p, ':')))
    (_hi : IndicatorStep p t ':') (hoff : p.simpleKey.pos.offset ≠ p.offset) :
    p.currentIndent < (p.col : Int) := by
  by_cases h : p.currentIndent < (p.col : Int)
  · exact h
  · have he := left_preprocess_fresh path h0 hp (by omega)
    exact (hoff (by rw [he]; rfl)).elim

/-- A tab in the whitespace immediately before the inherited key precludes the
common demand, even after an arbitrary number of flow steps. -/
lemma inherited_colon_no_key_tab {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s) :
    ScannerState.hasTabInPrecedingWhitespaceLoop s.input s.simpleKey.pos.offset s.simpleKey.pos.offset = false := by
  have hs := inherited_colon_same_line path h0 hd
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have hkept : KeyKept p := by
    intro l hl
    by_cases he : l = p.line
    · exact .inl he
    · exact .inr ⟨hpos, fun h => hex ⟨l,hl,he,h⟩⟩
  have hposs' : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hnf hposs' hkept
  have hkey : p.simpleKey = s.simpleKey := by
    rcases preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have hinput := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  by_cases ht : ScannerState.hasTabInPrecedingWhitespaceLoop s.input s.simpleKey.pos.offset s.simpleKey.pos.offset = true
  · exfalso
    have hrun : ScannerState.hasTabInPrecedingWhitespaceLoop p.input p.simpleKey.pos.offset p.simpleKey.pos.offset = true := by rw [hinput,hkey]; exact ht
    have h := hi.2
    have hnf' : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
    change scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some t) at h
    have hposs'' : (adOf p).simpleKey.possible = true := by unfold adOf; split <;> exact hposs'
    have hl' : (adOf p).simpleKey.pos.line = (adOf p).line := by unfold adOf; split <;> exact hline
    have hr' : ScannerState.hasTabInPrecedingWhitespaceLoop (adOf p).input (adOf p).simpleKey.pos.offset (adOf p).simpleKey.pos.offset = true := by unfold adOf; split <;> exact hrun
    exact scanValue_tab_keyrun_ne hnf' hposs'' hl' hr' (dispatchBlock_colon_scanValue h)
  · simpa using ht

/-- A demanded inherited key has a real first token in its reserved slot. All
subsequent tokens in the key suffix are strictly to its right on that same line.
This returns a source-token witness, not only an arithmetic key position. -/
lemma inherited_colon_filled_slot {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s) :
    ∃ first rest, s.tokens.toList.drop (s.simpleKey.tokenIndex + 2) = first :: rest ∧
      first.pos = s.simpleKey.pos ∧ first.val ≠ .key ∧ first.pos.line = s.line ∧
      ∀ tok ∈ rest, tok.pos.line = s.line ∧ s.simpleKey.pos.col < tok.pos.col := by
  obtain ⟨ha,hp,hl⟩ := inherited_colon_same_line path h0 hd
  have h := (kept_along path).1 hp
  have hfill : Filled s s.simpleKey := h.resolve_right fun h => by rw [ha] at h; cases h.1
  obtain ⟨first,rest,hdrop,hiff⟩ := slotOf_cons hfill.2
  obtain ⟨hpos,hval,_,hrest⟩ := hiff.mp hfill.1
  refine ⟨first,rest,hdrop,hpos,hval,by rw [hpos,hl],?_⟩
  intro tok ht
  obtain ⟨hbehind,hline⟩ := hrest tok ht
  unfold Past at hbehind
  rw [hl] at hbehind
  omega

/-- At a successful block indicator at the top level, the entire stay residue
is impossible. In particular this pays the stay arm of the still-open indicator side. -/
lemma indicator_owed_left_stay_impossible {input : String} {s p t : ScannerState} {ch : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,ch)))
    (hi : IndicatorStep p t ch) (hch : ch = '-' ∨ ch = '?')
    (hle : (p.col : Int) ≤ p.currentIndent) :
    ¬ StayResidue ⟨input.toList,0⟩ s p ch :=
  left_indicator_no_stay B.2.2.1 B.2.1 hp hi (hch.elim Or.inl (fun h => .inr (.inl h))) hle

/-- Under a successful left landing, the sequence-at-mapping residue behind no
node is precisely the property run. The previous block-entry-column and same-line
white-run branches are impossible on the actual scanner path. -/
lemma seqAtResidue_only_prop {input : String} {s p t : ScannerState}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hle : (p.col : Int) ≤ p.currentIndent)
    (hn : ¬ NodeLast s) (hr : SeqAtResidue s p) : PropLast s := by
  rcases hr with h | h | ⟨u,hu,hv,hc⟩ | h
  · exact (hn h).elim
  · exact h
  · have b := bundle_of_prefix B.2.2.1
    have htop := L4YAML.Proofs.StepFacts.atIndent_of_prefix B.2.2.1 B.2.1 u (by rw [hu]; simp)
      (by rw [hv]; rfl)
    have heq := htop.2.2 (by rw [hv]; decide)
    have hind := preprocess_currentIndent_le hp b.mono b.base
    omega
  · exact (left_indicator_no_stay B.2.2.1 B.2.1 hp hi (.inl rfl) hle h).elim

/-- Exact equivalence at every successful left dash behind no node, not merely a
proof of one direction: the only remaining sequence-at-mapping residue is the
property producer. This exposes the one actual open producer for that arm. -/
lemma seqAtResidue_iff_prop {input : String} {s p t : ScannerState}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hle : (p.col : Int) ≤ p.currentIndent)
    (hn : ¬ NodeLast s) : SeqAtResidue s p ↔ PropLast s :=
  ⟨seqAtResidue_only_prop B hp hi hle hn, fun h => .inr (.inl h)⟩

end L4YAML.Tests.Guards.TraceIndicatorRoute
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.DocBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.CouplingBridge
namespace L4YAML.Tests.Guards.PropertySeqAtRoute

/-- The missing producer: a property run in a block-out value/key slot may
open a zero-indented sequence at the parent mapping's own column. The
existing block-in route cannot express this. The only extra evidence is the
original block-out continuation of the property run. -/
lemma seqAtOpen_of_props {sp_start sp_block sp_scan sp_node sp_p : SurfPos}
    {sc s_prep s' : ScannerState} {ev_c ev_o ev_p : List Event} {n : Nat} {ks : List FrameLevel}
    (hS : TSLYamlStream sp_start sc sp_block ev_c (ev_o ++ ev_p) [])
    (h_corr : ScannerSurfCorr sc sp_scan) (h0 : sc.flowLevel = 0)
    (h_base : L4YAML.Proofs.IndentStackBase.SentinelBase sc)
    (h_mono : L4YAML.Proofs.IndentStackMono.Mono sc)
    (h_pre : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (h_c : IndicatorStep s_prep s' '-')
    (h_at : (s_prep.col : Int) ≤ s_prep.currentIndent)
    (h_keep : sc.currentIndent ≤ s_prep.currentIndent)
    (h_top : levelsOf s_prep = FrameLevel.map s_prep.col :: ks)
    (h_sep : SSeparate n .flowOut sp_node sp_p)
    (h_props : TCNsProperties n .flowOut sp_p sp_scan ev_p)
    (h_routeOut : ∀ sp_mid ev_n, TBlockNode n .blockOut sp_node sp_mid ev_n →
      TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev_o ++ ev_n))
    (h_floor : IndentFloor sc n)
    (h_next : NextIsSep sc) :
    TFrames0At sp_start sc s' ∨
      ∃ sp_prep, ScannerSurfCorr s_prep sp_prep ∧ GStar SSWhite sp_scan sp_prep ∧ sp_scan.col ≠ 0 := by
  obtain ⟨sp_prep, hcorr_prep⟩ :=
    L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc sp_scan h_corr s_prep '-' h_pre
  obtain ⟨sp_mid, sp_ws, sp_p', h_disj, h_ws, -, h_corr_p, h_pk', h_suf⟩ :=
    preprocess_some_ssl_comments_landing sc _ s_prep '-' h_corr h_pre (GStar.nil _)
      (fun _ _ => h_next.gate)
  obtain rfl := ScannerSurfCorr_unique hcorr_prep h_corr_p
  obtain rfl : sp_prep = sp_ws := h_pk'.resolve_right (by rw [preprocess_some_peek h_pre]; simp)
  rcases h_disj with ⟨h_ssl, h_col', -⟩ | ⟨rfl, h_col, -⟩
  · have h1 : s_prep.indents = sc.indents := preprocess_indents_eq_of_le h_pre h_mono h_keep
    have h_lvp : levelsOf s_prep = levelsOf sc :=
      levelsOf_congr h1 fun k => ValueTail.preprocess_walk h_pre
    have h_monop := L4YAML.Proofs.IndentStackMono.preprocess_mono h_pre h_mono
    have h_w : (s_prep.col : Int) = s_prep.currentIndent :=
      levelsOf_head_width (L4YAML.Proofs.IndentStackBase.preprocess_base h_pre h_base) h_monop h_top
    have hk : seqSpaces n .blockOut ≤ s_prep.col := by
      have h := h_floor.2
      unfold minContentIndentOf at h
      rw [← currentIndent_of_indents_eq h1] at h
      simp [seqSpaces]
      omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have h_noflow : s_prep.inFlow = false := by
      unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ h_pre, h0]; rfl
    have h_slot : TOpt (TSeq (Lift (SSeparate n .blockOut)) (TCNsProperties n .blockOut)) sp_node sp_scan
        ([] ++ ev_p) :=
      TOpt.some _ _ _ (TSeq.mk sp_node sp_p sp_scan [] ev_p ⟨h_sep, rfl⟩
        (TCNsProperties.blockOut_of_blockIn (TCNsProperties.blockIn_of_flowOut h_props)))
    exact .inl (open_of_landing hS h_corr h0 h_base h_mono h_pre h_c (.inl rfl) hcorr_prep h_col' h_ws h_suf
      (by rw [← h_lvp]; simpa using levelsOf_dash_at_map h_c h_noflow h_at h_monop h_top)
      (fun sp_m ev_n h => by
        simpa [List.append_assoc] using h_routeOut _ _
          (TBlockNode.blockSeq n .blockOut d _ _ _ _ _ ev_n h_slot h_ssl (by rw [← hd]; exact h)))
      (fun h => by cases h))
  · exact .inr ⟨_, hcorr_prep, h_ws, h_col⟩

end L4YAML.Tests.Guards.PropertySeqAtRoute
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.DocBridge L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.PropertySeqAtRoute L4YAML.Tests.Guards.TraceIndicatorRoute
namespace L4YAML.Tests.Guards.PropertyRouteCarrier

/-- A block-out park before its property. This is the native pendingMapValue /
block-out pendingKey continuation already present in the fold. -/
def OutPark (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ sp_block sp_scan n ev_c ev,
    TSLYamlStream sp_start sc sp_block ev_c ev [] ∧ ScannerSurfCorr sc sp_scan ∧
      (∀ sp_mid ev_n, TBlockNode n .blockOut sp_scan sp_mid ev_n →
        TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev ++ ev_n)) ∧
      IndentFloor sc n ∧ NextIsSep sc

/-- A property run with the original block-out continuation retained. -/
def PropOutPark (sp_start : SurfPos) (sc : ScannerState) : Prop :=
  ∃ sp_block sp_scan sp_node sp_p n ev_c ev_o ev_p,
    TSLYamlStream sp_start sc sp_block ev_c (ev_o ++ ev_p) [] ∧
      ScannerSurfCorr sc sp_scan ∧ SSeparate n .flowOut sp_node sp_p ∧
      TCNsProperties n .flowOut sp_p sp_scan ev_p ∧
      (∀ sp_mid ev_n, TBlockNode n .blockOut sp_node sp_mid ev_n →
        TResumeFrames (TDocStream sp_start sc) (pendLevels sc) sp_mid (ev_c ++ ev_o ++ ev_n)) ∧
      IndentFloor sc n ∧ NextIsSep sc ∧ PropsShape sc sp_p sp_scan ev_p

private lemma property_floor {s s' : ScannerState} {c : Char} {n : Nat} (hc : c = '&' ∨ c = '!')
    (hpeek : s.peek? = some c) (hok : scanNextToken_dispatchContent s c = .ok s')
    (h_nic : s.needIndentCheck = false) (h_floor : n ≤ minContentIndentOf s) : IndentFloor s' n := by
  refine ⟨?_,by rw [minContentIndentOf_congr (dispatchContent_props_indents hc hok)]; exact h_floor⟩
  rcases hc with rfl | rfl
  · rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hpeek hok).2]; exact h_nic
  · rw [(L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hpeek hok).2]; exact h_nic

/-- The relevant property step really starts at its park's floor. No grammar
hypothesis is added; the white-run under-landing is excluded by the scanner's
right-of-level check. -/
lemma property_landing {sc p t : ScannerState} {c : Char} {n : Nat} {sp : SurfPos}
    (h0 : sc.flowLevel = 0) (hcol : 0 < sc.col) (hf : IndentFloor sc n)
    (hn : NextIsSep sc) (hcor : ScannerSurfCorr sc sp)
    (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hc : ContentStep p t c) (hcr : c = '&' ∨ c = '!')
    (hr : p.currentIndent < (p.col : Int)) :
    ∃ sp_p, ScannerSurfCorr (adOf p) sp_p ∧ SSeparate n .flowOut sp sp_p ∧ n ≤ minContentIndentOf (adOf p) := by
  obtain ⟨sp_p,hcor_p,h_or⟩ := preprocess_some_separate_at_floor n sc sp p c hf hcor hp (GStar.nil _) (fun _ _ => hn.gate)
  have hcor_ad : ScannerSurfCorr (adOf p) sp_p := corr_of_allowDirectives_update hcor_p
  have hpeek : (adOf p).peek? = some c := by
    have h := preprocess_some_peek hp
    unfold adOf; split <;> exact h
  have hpf : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ hp).trans h0
  have hfa : (adOf p).flowLevel = 0 := (adOf_flowLevel p).trans hpf
  have hd : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  rcases h_or with ⟨hsep | ⟨he,_,_⟩,hfl⟩ | ⟨sp_mid,hssl,hmc,hu,_,_,_⟩
  · refine ⟨sp_p,hcor_ad,hsep,?_⟩
    unfold adOf; split <;> exact hfl
  · exfalso
    have hz := hn.eps_col0 hcor hcor_ad hpeek (hfa.trans h0.symm) hd he.symm
    rw [hcor.col_eq] at hz
    omega
  · have h := underRun_col hf hcor hcor_p hssl hmc hu hp
      (by rcases hcr with rfl | rfl <;> decide) (.inl hcol)
    have hge := floor_of_right hp (notBoundary_of_col0 hc.not_boundary) hr
    omega

/-- A real `:` or `?` tail with an open level already supplies OutPark; this
is derived from the existing frame invariant, not an independently supplied
route. Both native parked constructors have the block-out continuation. -/
lemma outPark_of_frames_value {sp_start : SurfPos} {s : ScannerState}
    (T : TFrames0 sp_start s) (htop : 0 ≤ s.currentIndent)
    (last : ∃ u, s.tokens.back? = some u ∧ (u.val = .value ∨ u.val = .key)) : OutPark sp_start s := by
  obtain ⟨u,hu,hv⟩ := last
  have hnp : ¬ PropLast s := by
    rintro ⟨t,ht,h⟩
    rw [hu] at ht; cases ht
    rcases hv with h' | h' <;> simp [h',YamlToken.isNodeProperty] at h
  have hnn : ¬ NodeLast s := by
    rintro ⟨t,ht,h⟩
    rw [hu] at ht; cases ht
    rcases hv with h' | h' <;> simp [h',YamlToken.isNodeBody] at h
  have hnf : ¬ FinishedLast s := fun h => h.elim hnn (fun h => hnp h.1)
  have hnb : ¬ ∃ t, s.tokens.back? = some t ∧ t.val = .blockEntry := by
    rintro ⟨t,ht,h⟩
    rw [hu] at ht; cases ht
    rcases hv with h' | h' <;> simp [h'] at h
  obtain ⟨b,sp_block,sp_scan,ev_c,ev,p,hS,hP,hcorr,_,_,_,_,_⟩ := T
  cases hP with
  | noPending _ _ _ _ _ _ _ ht => omega
  | pendingDocEnd _ _ _ _ _ _ _ _ ht => omega
  | pendingDirective _ _ _ _ _ _ ht => omega
  | pendingDocStart _ _ _ _ _ _ _ _ _ ht => omega
  | pendingContent _ _ _ _ _ _ _ _ _ _ hl => exact (hnf hl).elim
  | pendingProps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl => exact (hnp hl).elim
  | pendingBlock _ _ _ _ _ _ _ _ _ _ _ _ hd => exact (hnb (by obtain ⟨t,ht,hv,_⟩ := hd; exact ⟨t,ht,hv⟩)).elim
  | pendingMapValue _ _ n _ _ h_close h_floor h_next _ _ _ _ _ =>
    exact ⟨_,_,n+1,_,_,hS,hcorr,h_close,h_floor,h_next⟩
  | pendingKey _ _ n _ _ h_close h_floor h_next _ _ _ _ _ =>
    exact ⟨_,_,n+1,_,_,hS,hcorr,fun _ _ h => h_close _ _ (.node _ _ _ _ _ h),h_floor,h_next⟩
  | pendingBlockContent _ _ _ _ _ _ _ _ _ _ _ _ hl => exact (hnn hl).elim

/-- Birth of the missing carrier, for any input and either tag or anchor at a
block-out park. The route is the same route, merely transported through the
actual content step and its mark/level change. -/
lemma propOutPark_birth {sp_start : SurfPos} {sc p t : ScannerState} {c : Char}
    (P : OutPark sp_start sc) (h0 : sc.flowLevel = 0) (hcol : 0 < sc.col)
    (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hok : scanNextToken sc = .ok (some t)) (hc : ContentStep p t c)
    (hcr : c = '&' ∨ c = '!') (hr : p.currentIndent < (p.col : Int)) : PropOutPark sp_start t := by
  obtain ⟨sp_block,sp_scan,n,ev_c,ev,hS,hcor,hroute,hfloor,hnext⟩ := P
  obtain ⟨sp_p,hcor_ad,hsep,hfl⟩ := property_landing h0 hcol hfloor hnext hcor hp hc hcr hr
  have hpeek : (adOf p).peek? = some c := by
    have h := preprocess_some_peek hp
    unfold adOf; split <;> exact h
  have hpf : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ hp).trans h0
  have hfa : (adOf p).flowLevel = 0 := (adOf_flowLevel p).trans hpf
  have hd : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have h_nic : (adOf p).needIndentCheck = false := by
    have h_nic' := preprocess_nic_false_of_noflow sc p c hp (by unfold ScannerState.inFlow; rw [hpf]; rfl)
    unfold adOf; split <;> exact h_nic'
  obtain ⟨sp_a,arm⟩ := contentArm_of_dispatch (adOf p) sp_p c hcor_ad hpeek hc.2.1 (fun h => by omega) hd
  have hcorr_a := ContentArm_corr arm
  obtain ⟨ev_p,hpush,hdisj⟩ := accum_step_content_trace_out arm hcor_ad hpeek hfa hd
  have htokeq : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hS' : TSLYamlStream sp_start t sp_block ev_c (ev++ev_p) [] := by
    refine ⟨hS.stream,?_⟩
    rw [hpush.goOut_at [],htokeq,preprocess_goOut hp,hS.events]; simp
  have hroute' : ∀ sp_mid ev_n, TBlockNode n .blockOut sp_scan sp_mid ev_n →
      TResumeFrames (TDocStream sp_start t) (pendLevels t) sp_mid (ev_c++ev++ev_n) := by
    intro sp_mid ev_n hn
    exact ((hroute _ _ hn).ride (hc.marksLe hp) (levelsOf_content_of_right hp hc hr)).imp
      (fun e ev' h hd' => h (docFree_back hcor hok hp hc.not_boundary e hd'))
  have hf' := property_floor hcr hpeek hd h_nic hfl
  rcases hdisj with ⟨_,_,_,_,_,hv⟩ | ⟨_,hn,_⟩ | ⟨_,hn,_⟩ | ⟨ha,haProp,hnext'⟩ | ⟨ht,htProp,hnext'⟩ | ⟨hn,_⟩
  · exact (hcr.elim hv.1 hv.2.1).elim
  · rcases hcr with rfl | rfl <;> rcases hn with hn | hn <;> cases hn
  · rcases hcr with rfl | rfl <;> rcases hn with hn | hn <;> cases hn
  · refine ⟨sp_block,sp_a,sp_scan,sp_p,n,ev_c,ev,ev_p,hS',hcorr_a,hsep,?_,hroute',hf',hnext',?_⟩
    · simpa using TCNsProperties.anchorFirst sp_p sp_a sp_a ev_p [] haProp (TOpt.none _)
    · exact .inl ⟨haProp,anchorLast_of_anchor (ha ▸ hd)⟩
  · refine ⟨sp_block,sp_a,sp_scan,sp_p,n,ev_c,ev,ev_p,hS',hcorr_a,hsep,?_,hroute',hf',hnext',?_⟩
    · simpa using TCNsProperties.tagFirst sp_p sp_a sp_a ev_p [] htProp (TOpt.none _)
    · exact .inr (.inl ⟨htProp,tagLast_of_tag (ht ▸ hd)⟩)
  · rcases hcr with rfl | rfl <;> cases hn

private lemma anchor_tag_disjoint {s : ScannerState} (ha : AnchorLast s) (ht : TagLast s) : False := by
  obtain ⟨a,ha,hav⟩ := ha
  obtain ⟨b,hb,hbv⟩ := ht
  rw [ha] at hb
  have e := Option.some.inj hb
  subst e
  cases h : a.val <;> simp_all [YamlToken.isAnchorProperty,YamlToken.isTagProperty]

/-- Preserve the route across the other kind of property in the same legal run.
This carries the original block-out continuation without adding a history index. -/
lemma propOutPark_more {sp_start : SurfPos} {sc p t : ScannerState} {c : Char}
    (P : PropOutPark sp_start sc) (h0 : sc.flowLevel = 0) (hcol : 0 < sc.col)
    (hp : scanNextToken_preprocess sc = .ok (some (p,c)))
    (hok : scanNextToken sc = .ok (some t)) (hc : ContentStep p t c)
    (h_other : (c = '!' ∧ AnchorLast sc) ∨ (c = '&' ∧ TagLast sc))
    (h_notfull : ¬ PropFull sc) (hr : p.currentIndent < (p.col : Int)) : PropOutPark sp_start t := by
  obtain ⟨sp_block,sp_scan,sp_node,sp_p,n,ev_c,ev_o,ev_p,hS,hcor,hsep,hprops,hroute,hfloor,hnext,hshape⟩ := P
  have hcr : c = '&' ∨ c = '!' := h_other.elim (fun h => .inr h.1) (fun h => .inl h.1)
  have h_one : (c = '!' ∧ TCNsAnchorProperty sp_p sp_scan ev_p) ∨
      (c = '&' ∧ TCNsTagProperty sp_p sp_scan ev_p) := by
    rcases hshape with ⟨hprop,ha⟩ | ⟨hprop,ht⟩ | hf
    · rcases h_other with ⟨hc,_⟩ | ⟨_,ht⟩
      · exact .inl ⟨hc,hprop⟩
      · exact (anchor_tag_disjoint ha ht).elim
    · rcases h_other with ⟨_,ha⟩ | ⟨hc,_⟩
      · exact (anchor_tag_disjoint ha ht).elim
      · exact .inr ⟨hc,hprop⟩
    · exact (h_notfull hf).elim
  have hpl : PropLast sc := by
    rcases hshape with ⟨_,ha⟩ | ⟨_,ht⟩ | hf
    · obtain ⟨u,hu,hv⟩ := ha
      exact ⟨u,hu,by cases h : u.val <;> simp_all [YamlToken.isNodeProperty,YamlToken.isAnchorProperty]⟩
    · obtain ⟨u,hu,hv⟩ := ht
      exact ⟨u,hu,by cases h : u.val <;> simp_all [YamlToken.isNodeProperty,YamlToken.isTagProperty]⟩
    · exact (h_notfull hf).elim
  obtain ⟨sp_prep,hcorr_ad,hsepNew,hfl⟩ := property_landing h0 hcol hfloor hnext hcor hp hc hcr hr
  have hpeek : (adOf p).peek? = some c := by
    have h := preprocess_some_peek hp
    unfold adOf; split <;> exact h
  have hpf : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ hp).trans h0
  have hfa : (adOf p).flowLevel = 0 := (adOf_flowLevel p).trans hpf
  have hd : scanNextToken_dispatchContent (adOf p) c = .ok t := hc.2.2
  have h_nic : (adOf p).needIndentCheck = false := by
    have h_nic' := preprocess_nic_false_of_noflow sc p c hp (by unfold ScannerState.inFlow; rw [hpf]; rfl)
    unfold adOf; split <;> exact h_nic'
  obtain ⟨sp_a,arm⟩ := contentArm_of_dispatch (adOf p) sp_prep c hcorr_ad hpeek hc.2.1 (fun h => by omega) hd
  have hcorr_a := ContentArm_corr arm
  obtain ⟨ev_n,hpush,hdisj⟩ := accum_step_content_trace_out arm hcorr_ad hpeek hfa hd
  have htokeq : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hS' : TSLYamlStream sp_start t sp_block ev_c (ev_o++(ev_p++ev_n)) [] := by
    refine ⟨hS.stream,?_⟩
    rw [hpush.goOut_at [],htokeq,preprocess_goOut hp,hS.events]; simp [List.append_assoc]
  have hroute' : ∀ sp_mid ev_n', TBlockNode n .blockOut sp_node sp_mid ev_n' →
      TResumeFrames (TDocStream sp_start t) (pendLevels t) sp_mid (ev_c++ev_o++ev_n') := by
    intro sp_mid ev_n' hn
    exact ((hroute _ _ hn).ride (hc.marksLe hp) (levelsOf_content_of_right hp hc hr)).imp
      (fun e ev' h hd' => h (docFree_back hcor hok hp hc.not_boundary e hd'))
  have h_ind : p.indents = sc.indents := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hc.not_boundary) hp).resolve_right (by omega)
  have hfull := propFull_of_prop hpl hp h_ind htokeq hd hcr
  have common : TCNsProperties n .flowOut sp_p sp_a (ev_p++ev_n) → NextIsSep t → PropOutPark sp_start t := fun hprops' hnext' =>
    ⟨sp_block,sp_a,sp_node,sp_p,n,ev_c,ev_o,ev_p++ev_n,hS',hcorr_a,hsep,hprops',hroute',
      property_floor hcr hpeek hd h_nic hfl,hnext',.inr (.inr hfull)⟩
  rcases hdisj with ⟨_,_,_,_,_,hv⟩ | ⟨_,hn,_⟩ | ⟨_,hn,_⟩ | ⟨ha,haProp,hnext'⟩ | ⟨ht,htProp,hnext'⟩ | ⟨hn,_⟩
  · exact (hcr.elim hv.1 hv.2.1).elim
  · rcases hcr with rfl | rfl <;> rcases hn with hn | hn <;> cases hn
  · rcases hcr with rfl | rfl <;> rcases hn with hn | hn <;> cases hn
  · rcases h_one with ⟨h,_⟩ | ⟨_,htag⟩
    · rw [ha] at h; cases h
    · apply common _ hnext'
      simpa using TCNsProperties.tagFirst sp_p sp_scan sp_a ev_p ([]++ev_n) htag
        (TOpt.some _ _ _ (TSeq.mk sp_scan sp_prep sp_a [] ev_n ⟨hsepNew,rfl⟩ haProp))
  · rcases h_one with ⟨_,hanc⟩ | ⟨h,_⟩
    · apply common _ hnext'
      simpa using TCNsProperties.anchorFirst sp_p sp_scan sp_a ev_p ([]++ev_n) hanc
        (TOpt.some _ _ _ (TSeq.mk sp_scan sp_prep sp_a [] ev_n ⟨hsepNew,rfl⟩ htProp))
    · rw [ht] at h; cases h
  · rcases hcr with rfl | rfl <;> cases hn

/-- The universal consumer: the retained block-out route pays the actual
same-indent property sequence at any reachable left `-`; no refutation
or extra acceptance test is needed. -/
lemma propOutPark_seqAt {input : String} {s p t : ScannerState}
    (P : PropOutPark ⟨input.toList,0⟩ s)
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hle : (p.col : Int) ≤ p.currentIndent)
    (h_keep : s.currentIndent ≤ p.currentIndent) {ks : List FrameLevel}
    (h_top : levelsOf p = FrameLevel.map p.col :: ks) : TFrames0At ⟨input.toList,0⟩ s t := by
  obtain ⟨sp_block,sp_scan,sp_node,sp_p,n,ev_c,ev_o,ev_p,hS,hcorr,hsep,hprops,hroute,hfloor,hnext,_⟩ := P
  have b := bundle_of_prefix path
  exact (seqAtOpen_of_props hS hcorr h0 b.base b.mono hp hi hle h_keep h_top hsep hprops hroute hfloor hnext).resolve_right
    (fun ⟨_,hcor,hws,hnz⟩ => left_indicator_no_stay path h0 hp hi (.inl rfl) hle ⟨_,_,hcorr,hcor,hws,hnz⟩)

/-- The exact property-run producer path: the fold's real frame invariant at
birth, then any sequence of successful legal other-kind property steps. The
latter are on the scanner's actual path, and require no new frame assumption. -/
inductive PropertyOutPath (input : String) : ScannerState → Prop where
  | first {s p t c} : ScanPrefix input s → TFrames0 ⟨input.toList,0⟩ s → s.flowLevel = 0 →
      0 < s.col → 0 ≤ s.currentIndent →
      (∃ u, s.tokens.back? = some u ∧ (u.val = .value ∨ u.val = .key)) →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → (c = '&' ∨ c = '!') → p.currentIndent < (p.col : Int) →
      PropertyOutPath input t
  | more {s p t c} : PropertyOutPath input s → s.flowLevel = 0 → 0 < s.col →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → ((c = '!' ∧ AnchorLast s) ∨ (c = '&' ∧ TagLast s)) →
      ¬ PropFull s → p.currentIndent < (p.col : Int) → PropertyOutPath input t

lemma PropertyOutPath.prefix {input : String} {s : ScannerState} (h : PropertyOutPath input s) : ScanPrefix input s := by
  induction h with
  | first path _ _ _ _ _ _ hok => exact path.step hok
  | more _ _ _ _ hok _ _ _ _ ih => exact ih.step hok

lemma propertyOutPath_carries {input : String} {s : ScannerState} (h : PropertyOutPath input s) : PropOutPark ⟨input.toList,0⟩ s := by
  induction h with
  | first _ T h0 hcol htop hlast hp hok hc hcr hr =>
    exact propOutPark_birth (outPark_of_frames_value T htop hlast) h0 hcol hp hok hc hcr hr
  | more _ h0 hcol hp hok hc hother hfull hr ih =>
    exact propOutPark_more ih h0 hcol hp hok hc hother hfull hr

/-- Every such property-decorated zero-indented sequence lands in the new
frame state, for arbitrary inputs and without a bound on scanner history.
This is a producer of the original conclusion, not a weakened IndicatorOwed
or TraceSides assertion. -/
lemma propertyOutPath_closes_seqAt {input : String} {s p t : ScannerState}
    (path : PropertyOutPath input s)
    (h0 : s.flowLevel = 0) (hok : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p,'-')))
    (hi : IndicatorStep p t '-') (hle : (p.col : Int) ≤ p.currentIndent)
    (hseq : SeqAt s p '-') : TFrames0 ⟨input.toList,0⟩ t := by
  obtain ⟨_,hk,ks,htop⟩ := hseq
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path.prefix
  exact (propOutPark_seqAt (propertyOutPath_carries path) path.prefix h0 hp hi hle hk htop).back
    (docFree_back hcorr hok hp (hi.not_boundary hp))

end L4YAML.Tests.Guards.PropertyRouteCarrier
end

section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute L4YAML.Tests.Guards.PropertyRouteCarrier L4YAML.Tests.Guards.PropertySeqAtRoute
namespace L4YAML.Tests.Guards.PropertyOriginFold

/-- Only scanner facts characterize the origin. Frame evidence is not part of
this recognizer; it is kept separately by the fold from the birth step. -/
inductive PropertyOrigin (input : String) : ScannerState → Prop where
  | first {s p t c} : ScanPrefix input s → s.flowLevel = 0 →
      0 < s.col → 0 ≤ s.currentIndent →
      (∃ u, s.tokens.back? = some u ∧ (u.val = .value ∨ u.val = .key)) →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → (c = '&' ∨ c = '!') → p.currentIndent < (p.col : Int) →
      PropertyOrigin input t
  | more {s p t c} : PropertyOrigin input s → ScanPrefix input s → s.flowLevel = 0 → 0 < s.col →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → ((c = '!' ∧ AnchorLast s) ∨ (c = '&' ∧ TagLast s)) →
      ¬ PropFull s → p.currentIndent < (p.col : Int) → PropertyOrigin input t

/-- No ghost state: this is a proposition about the same current scanner state
and the actual pending route. -/
def OriginCertificate (input : String) (s : ScannerState) : Prop :=
  PropertyOrigin input s → PropOutPark ⟨input.toList,0⟩ s

lemma origin_seed (input : String) : OriginCertificate input (scanSeed input) := by
  intro h
  cases h with
  | first p _ _ _ _ _ h => exact (p.seed_no_pred h).elim
  | more _ p _ _ _ h => exact (p.seed_no_pred h).elim

/-- Actual invariant transition: only the immediate predecessor is needed.
The original frames at the birth step are enough to furnish the route. -/
lemma origin_step {input : String} {s t : ScannerState} (path : ScanPrefix input s)
    (T : TFrames0 ⟨input.toList,0⟩ s) (C : OriginCertificate input s)
    (hok : scanNextToken s = .ok (some t)) : OriginCertificate input t := by
  intro h
  cases h with
  | first p h0 hcol htop hlast hp h hc hcr hr =>
    obtain rfl := p.pred_unique path h hok
    exact propOutPark_birth (outPark_of_frames_value T htop hlast) h0 hcol hp h hc hcr hr
  | more prev p h0 hcol hp h hc hother hn hr =>
    obtain rfl := p.pred_unique path h hok
    exact propOutPark_more (C prev) h0 hcol hp h hc hother hn hr

lemma origin_after_flow {input : String} {s t : ScannerState} (path : ScanPrefix input s)
    (h1 : 1 ≤ s.flowLevel) (hok : scanNextToken s = .ok (some t)) : OriginCertificate input t := by
  intro h
  cases h with
  | first p h0 _ _ _ _ h =>
    obtain rfl := p.pred_unique path h hok
    omega
  | more _ p h0 _ _ h =>
    obtain rfl := p.pred_unique path h hok
    omega

structure FramesColonGapOrigin (KR KS : ScannerState → Prop) (input : String) : Prop where
  block : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → PropColonKey ⟨input.toList, 0⟩ sc →
    ScanPrefix input sc → OriginCertificate input sc →
    ((∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
        scanDirective s_prep = .ok s' → s'.col = 0 ∧ s'.simpleKeyAllowed = false) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s') →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        ContentOwed ⟨input.toList, 0⟩ sc s_prep c) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → IndicatorStep s_prep s' c →
        c = '-' ∨ c = '?' →
        IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c) →
      (∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → IndicatorStep s_prep s' ':' →
        ColonOwed ⟨input.toList, 0⟩ sc s_prep) →
      TFrames0 ⟨input.toList, 0⟩ s') ∧
    ((∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧ (PropLast sc → PropOwed sc s_prep s' c) ∧
          (c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c)) →
      s'.simpleKeyAllowed = false → PropColonKey ⟨input.toList, 0⟩ s') ∧
    ((∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        c = '&' ∨ c = '!' → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧
          (PropStepClear input sc → PropRunOwed sc s_prep c)) →
      PropAheadFree ⟨input.toList, 0⟩ s')
  flowOpen : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → 1 ≤ s'.flowLevel →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → PropColonKey ⟨input.toList, 0⟩ sc →
    ScanPrefix input sc →
    (OpenOwed ⟨input.toList, 0⟩ sc s' → FlowInv ⟨input.toList, 0⟩ s') ∧
    (OpenResidue sc ∨ OpenOwed ⟨input.toList, 0⟩ sc s' → FlowFramesInv ⟨input.toList, 0⟩ s') ∧ KR s' ∧
    (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
      KeyOpenOwed input sc s_prep → KS s')
  flowStep : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → 1 ≤ s'.flowLevel →
    KR sc → KR s' ∧ (KS sc → KS s')
  /-- The base `]` / `}`: `ColonKey` is owed only off `KS` (a key's open on a side). -/
  flowClose : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ s' → KR sc →
    (s'.col = 0 ∧ s'.simpleKeyAllowed = false → TFrames0 ⟨input.toList, 0⟩ s') ∧
    (KS sc → PropColonKey ⟨input.toList, 0⟩ s') ∧ PropAheadFree ⟨input.toList, 0⟩ s'

def IndicatorFrontierOrigin (input : String) : Prop :=
  ∀ s t p c, BaseStep input s t → t.flowLevel = 0 →
    scanNextToken_preprocess s = .ok (some (p,c)) → BlockGate p c → IndicatorStep p t c →
    c = '-' ∨ c = '?' → ¬ NodeLast s →
    ((p.currentIndent < (p.col : Int) ∧ IndicatorOpenResidue ⟨input.toList,0⟩ s p c) ∨
      ((p.col : Int) ≤ p.currentIndent ∧ (¬ ∃ ks, StayTop p c ks) ∧ ¬ SeqAt s p c) ∨
      ((p.col : Int) ≤ p.currentIndent ∧ SeqAt s p c ∧ PropLast s ∧ ¬ PropertyOrigin input s)) →
    TFrames0 ⟨input.toList,0⟩ t

/-- Replacement for refutation-only SideIndicatorRest. It produces the actual
required TFrames0 when the dispatcher takes an owed arm. The old, impossible
proposition is not assumed anywhere. -/
lemma indicator_rest_produce_origin {input : String} (F : IndicatorFrontierOrigin input)
    {s t p : ScannerState} {c : Char} (C : OriginCertificate input s) (B : BaseStep input s t) (hz : t.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hg : BlockGate p c)
    (hi : IndicatorStep p t c) (hcr : c = '-' ∨ c = '?') (hn : ¬ NodeLast s)
    (ho : IndicatorOwed ⟨input.toList,0⟩ s p c) : TFrames0 ⟨input.toList,0⟩ t := by
  rcases ho with h | ⟨hle, hbad | hstay | ⟨hseq,hres⟩⟩
  · exact F _ _ _ _ B hz hp hg hi hcr hn (.inl h)
  · exact F _ _ _ _ B hz hp hg hi hcr hn (.inr (.inl ⟨hle,hbad.1,hbad.2⟩))
  · exact (left_indicator_no_stay B.2.2.1 B.2.1 hp hi (hcr.elim Or.inl (fun h => .inr (.inl h))) hle hstay.2).elim
  · by_cases path : PropertyOrigin input s
    · have hchar := hseq.1
      subst c
      obtain ⟨_,hkeep,ks,htop⟩ := hseq
      exact (propOutPark_seqAt (C path) B.2.2.1 B.2.1 hp hi hle hkeep htop).back_step
        B.2.2.2.2.1 B.1 hp (hi.not_boundary hp)
    · have hchar := hseq.1
      subst c
      exact F _ _ _ _ B hz hp hg hi hcr hn (.inr (.inr ⟨hle,hseq,seqAtResidue_only_prop B hp hi hle hn hres,path⟩))

/-- The original frames gap with the false side replaced by actual production.
All closed sides are taken from their existing universal payers, and the
colon block uses the newly proved universal colon obligation. -/
lemma framesColonGap_origin {input : String}
    (hcontent : SideContentRest input) (hind : IndicatorFrontierOrigin input)
    (hkey : SideKey input) (hahead : SideAheadRest input) (hclose : SideCloseKeyRest input) :
    FramesColonGapOrigin (ScanPrefix input) (KeyOpenPath input) input where
  block := fun sc s' h_ok h0 h0' hD hT hK path C => by
    have B : BaseStep input sc s' := ⟨h_ok, h0, path, hD, hT, hK⟩
    refine ⟨fun hdir hmk hc hi hk => ?_, fun hkk ha => ?_, fun hk => ?_⟩
    rotate_left 2
    · by_cases hv : PropValueStep sc s'
      · exact (sideAheadValue input) sc s' B h0' hv
      · by_cases hq : PropSeqStep sc s'
        · exact (sideAheadSeq input) sc s' B h0' hq
        · exact hahead sc s' B h0' hv hq hk
    · obtain ⟨s_prep, c, hp, hd | hm | hf | hin | hcs⟩ := step_kind h_ok
      · obtain ⟨rfl, hcol, hg, hsd⟩ := hd
        exact absurd (hdir _ hp hcol hsd) ((sideDirective input) _ _ _ B h0' hp hcol hg hsd)
      · exact absurd hm (hmk _ _ hp)
      · have hfl : (adOf s_prep).flowLevel = 0 := by
          have := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
          unfold adOf; split <;> simp_all
        have := not_flow_of_block hf.2 hfl
        omega
      · obtain ⟨hg, hin⟩ := hin
        rcases hin.char with rfl | rfl | rfl
        · by_cases hn : NodeLast sc
          · exact (sideIndicatorNode input _ _ _ _ B h0' hp hg hin (.inl rfl) hn (hi _ _ hp hin (.inl rfl))).elim
          · exact indicator_rest_produce_origin hind C B h0' hp hg hin (.inl rfl) hn (hi _ _ hp hin (.inl rfl))
        · by_cases hn : NodeLast sc
          · exact (sideIndicatorNode input _ _ _ _ B h0' hp hg hin (.inr rfl) hn (hi _ _ hp hin (.inr rfl))).elim
          · exact indicator_rest_produce_origin hind C B h0' hp hg hin (.inr rfl) hn (hi _ _ hp hin (.inr rfl))
        · rcases (hk _ hp hin).split with h | h | h | h | h
          · exact (sideColonKeySide input _ _ _ B h0' hp hg hin h).elim
          · exact (sideColonExplicit input _ _ _ B h0' hp hg hin h).elim
          · exact (sideColonLine input _ _ _ B h0' hp hg hin h).elim
          · exact (sideColonNoKey input _ _ _ B h0' hp hg hin h).elim
          · exact (L4YAML.Tests.Guards.TraceColonRest.not_colonOwedRest B hp hg hin h).elim
      · obtain ⟨hg, hn, hcs⟩ := hcs
        exact absurd (hc _ _ hp hcs) ((Classical.em (NodeLast _)).elim
          ((sideContentNode input) _ _ _ _ B h0' hp hg hn hcs) (hcontent _ _ _ _ B h0' hp hg hn hcs))
    · by_cases hcs : ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧
          ContentStep s_prep s' c
      · obtain ⟨s_prep, c, hp, hcs⟩ := hcs
        obtain ⟨h1, h2, h3⟩ := hkk _ _ hp hcs
        exact hkey _ _ _ _ B h0' hp hcs ha h1 h2 h3
      · exact (sideKeyStay input) _ _ B h0' (fun s_prep c hp h => hcs ⟨s_prep, c, hp, h⟩) ha
  flowOpen := fun sc s' h_ok h0 h1 hD hT hK path => by
    have B : BaseStep input sc s' := ⟨h_ok, h0, path, hD, hT, hK⟩
    have hO : ¬ OpenOwed ⟨input.toList, 0⟩ sc s' := by
      by_cases hd : StayProp sc
      · exact (sideOpenProp input) _ _ B h1 hd
      by_cases hn : NodeLast sc
      · exact (sideOpenNode input) _ _ B h1 hn
      by_cases hp : PropLast sc
      · exact (sideOpenRest input) _ _ B h1 (fun h => h.elim hn hd) hp
      · exact (sideOpenReal input) _ _ B h1 (fun h => h.elim hn hd) hp
    refine ⟨fun h => absurd h hO, ?_, path.step h_ok,
      fun s_prep c hp hres => .opened path h_ok h0 h1 hp hres⟩
    rintro (h | h)
    · exact absurd h (open_no_residue (dirInv_of_prefix path).2 h_ok h0 h1)
    · exact absurd h hO
  flowStep := fun sc s' h_ok h1 h1' path => ⟨path.step h_ok, fun hk => hk.step h_ok h1 h1'⟩
  flowClose := fun sc s' h_ok h1 h0' hD path => by
    have C : CloseStep input sc s' := ⟨h_ok, h1, h0', path, hD⟩
    exact ⟨fun h => absurd h ((sideCloseLine input) _ _ C),
      fun hk => (hk.split ValueLineOpen).elim ((sideCloseKeyValue input) _ _ C) fun hv =>
        (hv.split SeqLevelOpen).elim (fun h => (sideCloseKeySeq input) _ _ C (h.mono fun _ h => h.2))
          (hclose _ _ C),
      (sideCloseAhead input) _ _ C⟩

lemma FramesColonGapOrigin.framesKeyGap {KR KS : ScannerState → Prop} {input : String}
    (g : FramesColonGapOrigin KR KS input) :
    FramesKeyGap (fun sc => PropColonKey ⟨input.toList, 0⟩ sc ∧ PropAhead ⟨input.toList, 0⟩ sc ∧
        ScanPrefix input sc ∧ (PropStepClear input sc → PropKey ⟨input.toList, 0⟩ sc) ∧ OriginCertificate input sc)
      (fun sc => KR sc ∧ ScanPrefix input sc) KS input where
  seed := ⟨.inr (scanSeed_colonKey input), scanSeed_propAhead input, .seed,
    fun hcl => by
      cases hcl with
      | first p h => exact absurd h p.seed_no_pred
      | more _ p h => exact absurd h p.seed_no_pred, origin_seed input⟩
  block := fun sc s' h_ok h0 h0' hD hT ⟨hK, hA, path, hPK, C⟩ => by
    obtain ⟨h_t, h_k, h_a⟩ := g.block sc s' h_ok h0 h0' hD hT hK path C
    refine ⟨fun hdir _ hc hi => ?_, ?_, ?_, path.step h_ok, fun hcl => by
      cases hcl with
      | first p h _ hp hcs hc hno =>
        obtain rfl := p.pred_unique path h h_ok
        exact (propAhead_of_prop hT h0 hp hcs h_ok hc).resolve_right hno
      | more hcl0 p h _ hp hcs hc hno =>
        obtain rfl := p.pred_unique path h h_ok
        exact (propKey_of_propKey hT (hPK hcl0) h0 hp hcs h_ok hc).resolve_right hno, origin_step path hT C h_ok⟩
    · by_cases hm : ¬ ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s'
      · obtain ⟨s_prep, hm⟩ := Classical.not_forall.mp hm
        obtain ⟨c, hm⟩ := Classical.not_forall.mp hm
        obtain ⟨hp, hm⟩ := Classical.not_imp.mp hm
        exact marker_of_frames0_run hD (dirInv_of_prefix path).2 hT h0 hp (Classical.not_not.mp hm)
          (dangling_none_of_step h_ok hp)
      replace h_t := h_t hdir (Classical.not_not.mp hm)
      by_cases hk : ∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, ':')) →
          IndicatorStep s_prep s' ':' → ColonOwed ⟨input.toList, 0⟩ sc s_prep
      · exact h_t hc hi hk
      · obtain ⟨s_prep, hk⟩ := Classical.not_forall.mp hk
        obtain ⟨hp, hk⟩ := Classical.not_imp.mp hk
        obtain ⟨his, hk⟩ := Classical.not_imp.mp hk
        exact (keyColon_of_colonKey hT hK.colonKey h0 hD.2.2.akpi hD.2.2.sound hp his
          (colonWalk_of_step hD.2.2 h0 hp his) h_ok).resolve_right hk
    · by_cases ha : s'.simpleKeyAllowed = true
      · exact .inr (colonKey_of_allowed h0' ha)
      have ha : s'.simpleKeyAllowed = false := by simpa using ha
      by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
          ContentStep s_prep s' c →
          KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧ (PropLast sc → PropOwed sc s_prep s' c)
      · by_cases hr : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
            ContentStep s_prep s' c → c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c
        · exact h_k (fun s_prep c hp hcs => ⟨(hc _ _ hp hcs).1, (hc _ _ hp hcs).2, hr _ _ hp hcs⟩) ha
        · obtain ⟨s_prep, hr⟩ := Classical.not_forall.mp hr
          obtain ⟨c, hr⟩ := Classical.not_forall.mp hr
          obtain ⟨hp, hr⟩ := Classical.not_imp.mp hr
          obtain ⟨hcs, hr⟩ := Classical.not_imp.mp hr
          obtain ⟨hch, hr⟩ := Classical.not_imp.mp hr
          obtain ⟨hcl, hr⟩ := Classical.not_imp.mp hr
          exact .inl ((propKey_of_propKey hT (hPK hcl) h0 hp hcs h_ok hch).resolve_right hr)
      · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
        exact (propColonKey_of_content hT hA h0 hp hcs h_ok ha).resolve_right hc
    · by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
          ContentStep s_prep s' c → c = '&' ∨ c = '!' → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧
            (PropStepClear input sc → PropRunOwed sc s_prep c)
      · exact .inr (h_a hc)
      · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨hcp, hc⟩ := Classical.not_imp.mp hc
        by_cases hko : KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c
        · obtain ⟨hcl, hno⟩ := Classical.not_imp.mp fun h => hc ⟨hko, h⟩
          exact .inl ((propKey_of_propKey hT (hPK hcl) h0 hp hcs h_ok hcp).resolve_right hno)
        · exact .inl ((propAhead_of_prop hT h0 hp hcs h_ok hcp).resolve_right hko)
  flowOpen := fun sc s' h h0 h1 hD hT ⟨hK, _, path, hPK, _⟩ => by
    obtain ⟨inv, frames, key, slot⟩ := g.flowOpen sc s' h h0 h1 hD hT hK path
    exact ⟨inv, frames, ⟨key, path.step h⟩,
      fun s_prep c hp hres => slot s_prep c hp (keyOpenOwed_of_residue hPK hres)⟩
  flowStep := fun sc s' h h1 h1' ⟨hR, path⟩ => by
    obtain ⟨key, slot⟩ := g.flowStep sc s' h h1 h1' hR
    exact ⟨⟨key, path.step h⟩, slot⟩
  flowClose := fun sc s' h_ok h1 h0' hD ⟨hR, path⟩ hS => by
    obtain ⟨h_t, h_k, h_a⟩ := g.flowClose sc s' h_ok h1 h0' hD hR
    refine ⟨h_t, ?_, .inr h_a, path.step h_ok, fun hcl => by
      cases hcl with
      | first p h hz =>
        obtain rfl := p.pred_unique path h h_ok
        omega
      | more _ p h hz =>
        obtain rfl := p.pred_unique path h h_ok
        omega, origin_after_flow path h1 h_ok⟩
    rcases hS with hS | hS
    · exact h_k hS
    · refine .inr fun s_prep s'' hp his => ?_
      rcases hS s_prep s'' hp his with h | h | h | h
      · exact .inl ⟨_, h⟩
      · exact .inr (.inl ⟨_, h⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))

/-- The three residuals now close the real trace leaf through the new fold,
which automatically constructs the property-route certificate at every birth
and transports it through the subsequent property steps. -/
lemma scanTraceGap_of_origin_residual {input : String}
    (content : SideContentRest input) (indicator : IndicatorFrontierOrigin input)
    (demand : RemainingKeyDemand input) : ∃ B BF, ScanTraceGap B BF input := by
  obtain ⟨key,ahead,close⟩ := (remaining_key_demand_iff input).mp demand
  exact ⟨_,_,(framesColonGap_origin content indicator key ahead close).framesKeyGap.framesFlowGap.framesGap.gap⟩

end L4YAML.Tests.Guards.PropertyOriginFold
end
