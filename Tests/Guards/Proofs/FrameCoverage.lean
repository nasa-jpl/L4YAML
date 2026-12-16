/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.AdversarialInstantiation

/-! The kernel must unfold the scanner through the explicit-key paths.
This guard reads implementation bodies, like the other body-reading guards.
The input selection and general step lemma live with the corpus. -/

namespace Tests.AdversarialInstantiation.P287
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32000 in
lemma covers : inputs.all (checkedBy colonStep) = true := by
  simp only [inputs, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- For any reachable step on these inputs, the scan supplies the route.
No caller has to assume a successful guard at the colon. -/
lemma self_saved_of_mem {input : String} (mem : input ∈ inputs)
    {s p t : ScannerState} (path : ScanPrefix input s)
    (hf : TFrames0 ⟨input.toList, 0⟩ s)
    (hz : s.flowLevel = 0) (h : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p, ':')))
    (hi : IndicatorStep p t ':') (he : p.simpleKey.pos.offset = p.offset) :
    TFrames0 ⟨input.toList, 0⟩ t :=
  colon_frames (List.all_eq_true.mp covers input mem) path hf hz h hp hi (fun hn => (hn he).elim)

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 32000 in
lemma others : otherInputs.all (checkedBy colonStep) = true := by
  simp only [otherInputs, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- All 171 steps. The existing fold supplies the inherited key. -/
lemma colon_of_mem {input : String} (mem : input ∈ inputs ++ otherInputs)
    {s p t : ScannerState} (path : ScanPrefix input s)
    (hf : TFrames0 ⟨input.toList, 0⟩ s) (hk : PropColonKey ⟨input.toList, 0⟩ s)
    (hz : s.flowLevel = 0) (h : scanNextToken s = .ok (some t))
    (hp : scanNextToken_preprocess s = .ok (some (p, ':')))
    (hi : IndicatorStep p t ':') : TFrames0 ⟨input.toList, 0⟩ t := by
  have ok : (inputs ++ otherInputs).all (checkedBy colonStep) = true := by
    rw [List.all_append, covers, others]; rfl
  exact colon_frames (List.all_eq_true.mp ok input mem) path hf hz h hp hi (fun _ => hk.colonKey)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 32000 in
lemma flow_checks : flowInputs.all checked = true := by decide +kernel

/-- Each of the six base closes has a complete gap at its input. -/
lemma flow_gap {input : String} (mem : input ∈ flowInputs) :
    FramesColonGap (ScanPrefix input) ValueSide input :=
  gap (List.all_eq_true.mp flow_checks input mem)

/-- Nine inputs need additional evidence. Membership alone pays no step. -/
def residual : List String :=
  ["a:\n- b", "a:\n- - b", "&x a: b", "!t a: b", "a:\n- b\n- c", "&x a:\n  b",
    "key: !t &x\n  - a", "a:\n  &x b: *x", "k:\n- a"]
def paid (s : String) := residual.contains s || checked s
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 32000 in
lemma whole : (inputs ++ otherInputs).all paid = true := by
  simp only [inputs, otherInputs, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.IndentStackCover L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.PreprocessIndentStable

/-- Combine individual producers with a checked suffix. -/
inductive Covered (input : String) : ScannerState → Prop where
  | rest {s n} : walk permitted n s = true → Covered input s
  | cons {s t} : scanNextToken s = .ok (some t) → Paid input s t → Covered input t → Covered input s

lemma Covered.next {input : String} {s t : ScannerState} (hs : Covered input s)
    (h : scanNextToken s = .ok (some t)) : Paid input s t ∧ Covered input t := by
  cases hs with
  | rest ok =>
    obtain ⟨p, tail⟩ := advance ok h
    exact ⟨.inl p, .rest tail⟩
  | cons he p tail => rw [h] at he; cases he; exact ⟨p, tail⟩

lemma Covered.gap {input : String} (hs : Covered input (scanSeed input)) :
    FramesColonGap (ScanPrefix input) ValueSide input := by
  apply gap_of_steps
  intro s t path h
  have atS : Covered input s := by
    clear h
    induction path with
    | seed => exact hs
    | step _ e ih => exact (ih.next e).2
  exact (atS.next h).1

def after (s : ScannerState) := (scanNextToken s).toOption.join.getD s
def moves (s : ScannerState) := (scanNextToken s).toOption.join.isSome
lemma move {s : ScannerState} (h : moves s = true) : scanNextToken s = .ok (some (after s)) := by
  unfold moves at h
  unfold after
  cases h' : scanNextToken s with
  | error => rw [h'] at h; cases h
  | ok o => cases o <;> first | rfl | rw [h'] at h; cases h

lemma Covered.skip {input : String} {s : ScannerState}
    (h : (moves s && permitted s (after s)) = true)
    (tail : Covered input (after s)) : Covered input s :=
  by
    simp only [Bool.and_eq_true] at h
    exact .cons (move h.1) (.inl h.2) tail

def simple (s t : ScannerState) (c : Char) :=
  let p := prep s
  s.flowLevel == 0 && route s c false && noProp s && !P269.nodeLastB s &&
    above p && decide (minContentIndentOf s ≤ p.col) && P278.noTabB p &&
    !P278.topB p && (s.col != 0 || s.allowDirectives) &&
    (s.col == 0 || p.col + s.offset != s.col + p.offset) &&
    c != '*' && c != '|' && c != '>' && t.line == p.line

lemma simple_frames {sp : SurfPos} {s t : ScannerState} {c : Char} (hf : TFrames0 sp s)
    (h : scanNextToken s = .ok (some t)) (ok : simple s t c = true) :
    TFrames0 sp t ∧ (TKeyFrames0 (c == '&' || c == '!') sp t ∨ TKeyStay0 (c == '&' || c == '!') sp t) := by
  simp only [simple, noProp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hz, hr⟩, hn⟩, hl⟩, ha⟩, hm⟩, ht⟩, top⟩, hcol⟩, off⟩, h1⟩, h2⟩, h3⟩, he⟩ := ok
  obtain ⟨hp, hi⟩ := dispatch h hr
  have htab := P278.noTab_sound ht
  have hinput := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  have hc : ¬ ContentResidue sp s (prep s) c := by
    rintro (hf' | hu | ⟨_, _, _, _, _, _, _, last⟩)
    · exact noFinished hl hf'
    · exact (hu.landing hinput).elim (Nat.not_lt.mpr hm) htab
    · simp [hn] at last
  have hright := Int.not_le.mpr (above_lt ha)
  refine ⟨((content_of_frames0 hf hz hp hi).resolve_right (fun r => r.elim hc hright)).back_step
    hf h hp (ContentStep.not_boundary hi), (keyAt_of_content hf hz hp hi h).resolve_right ?_⟩
  rintro (h' | h' | h' | h' | ⟨h', _⟩ | ⟨_, r⟩)
  · exact h1 h'
  · exact h2 h'
  · exact h3 h'
  · exact h' he
  · exact P285.not_top_of top h'
  rcases r with r | (fin | ⟨_, corr, z, nd⟩ | ⟨hw, _⟩ | ⟨_, _, _, _, _, _, _, last⟩) | le
  · exact hc r
  · exact noFinished hl fin
  · exact hcol.elim (fun hn => hn (corr.col_eq.symm.trans z)) (fun hd => by simp [hd] at nd)
  · exact htab (hw.tab off hinput)
  · simp [hn] at last
  · exact hright le

/-- Recover the frame on the value side of an implicit mapping. -/
lemma first_value {i : String} (c : Char)
    (ha : let s := scanSeed i; (moves s && simple s (after s) c) = true)
    (hb : let s := after (scanSeed i); (moves s && s.flowLevel == 0 && route s ':' true &&
      inherited s (prep s)) = true) :
    TFrames0 ⟨i.toList, 0⟩ (after (after (scanSeed i))) := by
  simp only [Bool.and_eq_true, beq_iff_eq] at ha hb
  obtain ⟨fr, key⟩ := simple_frames (scanSeed_frames0 i) (move ha.1) ha.2
  obtain ⟨⟨⟨mv, hz⟩, hr⟩, hk⟩ := hb
  obtain ⟨hp, hi⟩ := dispatch (move mv) hr
  have k : ColonKey ⟨i.toList, 0⟩ (after (scanSeed i)) := fun _ _ _ _ =>
    key.elim (fun x => .inl ⟨_, x⟩) (fun x => .inr (.inl ⟨_, x⟩))
  exact (keyColon_of_colonKey fr k hz (ScanBundle.step (move ha.1) (scanSeed_depth0 i).2.2.2).akpi
    hp hi (move mv)).resolve_right (no_colon hk)

lemma Covered.property {input : String} {s : ScannerState} (c d : Char)
    (hf : TFrames0 ⟨input.toList, 0⟩ s)
    (ok : let t := after s; let u := after t; let p := prep t
      (moves s && permitted s t && simple s t c && (c == '&' || c == '!') &&
        moves t && t.flowLevel == 0 && u.flowLevel == 0 && route t d false &&
        !P269.nodeLastB t && above p && decide (minContentIndentOf t ≤ p.col) &&
        P278.noTabB p && P281.propClearB t p u d) = true)
    (tail : Covered input (after (after s))) : Covered input s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨m, perm⟩, prop⟩, hc⟩, n⟩, hz⟩, hu⟩, hr⟩, hn⟩, ha⟩, hm⟩, ht⟩, hd⟩ := ok
  refine .cons (move m) (.inl perm) (.cons (move n) (.inr ⟨hz, hu, ?_⟩) tail)
  intro _ ft
  have k := (simple_frames hf (move m) prop).2
  rw [hc] at k
  obtain ⟨hp, hi⟩ := dispatch (move n) hr
  refine ⟨?_, P281.propColonKey_of_clear ft k hz hp hi (move n) hd⟩
  refine TFrames0At.back_step ft (move n) hp (ContentStep.not_boundary hi)
    ((content_of_frames0 ft hz hp hi).resolve_right ?_)
  rintro ((fin | run | ⟨h, _⟩) | le)
  · exact noFinished hn fin
  · exact (run.landing (L4YAML.Proofs.TabIndentBridge.preprocess_input hp)).elim (Nat.not_lt.mpr hm) (P278.noTab_sound ht)
  · rcases h with rfl | rfl | rfl <;> simp [P281.propClearB] at hd
  · exact Int.not_le.mpr (above_lt ha) le

set_option maxRecDepth 16000
set_option maxHeartbeats 15000000

lemma property_scans (i : String)
    (h : i ∈ ["&x a: b", "!t a: b", "&x a:\n  b", "a:\n  &x b: *x"]) :
    Covered i (scanSeed i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact .property '&' 'a' (scanSeed_frames0 _) (by decide +kernel) (.rest (n := 8) (by decide +kernel))
  · exact .property '!' 'a' (scanSeed_frames0 _) (by decide +kernel) (.rest (n := 8) (by decide +kernel))
  · exact .property '&' 'a' (scanSeed_frames0 _) (by decide +kernel) (.rest (n := 8) (by decide +kernel))
  · exact .skip (by decide +kernel) (.skip (by decide +kernel)
      (.property '&' 'b' (first_value 'a' (by decide +kernel) (by decide +kernel))
        (by decide +kernel) (.rest (n := 8) (by decide +kernel))))

open L4YAML.Proofs.Serialization.TraceOf.DocBridge

/-- Supply a pending node over the root mapping. The indentation stack has no separate
sequence frame when the value's dash shares the mapping column. -/
lemma Covered.landing {input : String} {s : ScannerState} (pos : SurfPos) (ev : List Event)
    (ok : let t := after s
      (moves s && s.flowLevel == 0 && t.flowLevel == 0 && clear t && !t.allowDirectives &&
        t.col == pos.col && t.col != 0 && decide (levelsOf t = [FrameLevel.map 0]) &&
        decide (goOut t.tokens.toList [] = (ev, []))) = true)
    (cs : CharsFromOffset (after s).input (after s).offset pos.chars)
    (park : TPendingNodeF (TResumeFrames (TDocStream ⟨input.toList, 0⟩ (after s)) [FrameLevel.map 0])
      ⟨input.toList, 0⟩ (after s) false ⟨input.toList, 0⟩ pos [] ev [])
    (tail : Covered input (after s)) : Covered input s := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨m, hz⟩, ht⟩, key⟩, nd⟩, col⟩, nz⟩, lv⟩, hev⟩ := ok
  have step := move m
  refine .cons step (.inr ⟨hz, ht, ?_⟩) tail
  intro hd _
  have b := ScanBundle.step step hd.2.2
  obtain ⟨_, _, _, _, q, _, _, _, _, corr, _⟩ := SDepth0.step step hz ht hd.2.2 hd.2.1
  have eq : q = pos := by
    cases q; cases pos
    rw [SurfPos.mk.injEq]
    exact ⟨CharsFromOffset_unique corr.chars_from cs, corr.col_eq.trans col⟩
  subst q
  refine ⟨⟨false, ⟨input.toList, 0⟩, pos, [], ev, [],
    ⟨.single _ _ _ _ [] [] (.nil _) (.none _) (.nil _), hev⟩, by rw [lv]; exact park,
    corr, nofun, by simp [nd], b.base, b.mono, fun h => absurd h nz⟩, .inr (clear_key key)⟩

lemma mapRoute {i : String} {s : ScannerState} {cs : List Char} {n : Nat}
    (free : noTriple i.toList = true)
    (hk : TImplicitKey ⟨i.toList, 0⟩ ⟨':' :: cs, n⟩ []) {e : SurfPos} {ev : List Event}
    (hv : TBlockNode 1 .blockOut ⟨cs, n+1⟩ e ev) :
    TResumeFrames (TDocStream ⟨i.toList, 0⟩ s) [FrameLevel.map 0] e ev := by
  refine TResumeFrames.imp (Q := TDocStream ⟨i.toList, 0⟩ s) (P := TFreeStream ⟨i.toList, 0⟩ ⟨i.toList, 0⟩)
    (fun _ _ f _ => f (free_of_noTriple free)) ?_
  simpa using TResumeFrames.mapOpen (P147.rootMapBottom i.toList) (.zero _)
    (TBlockMapEntry.implicitKeyNode 0 _ _ _ _ [] ev hk (GLit.mk _ _) hv)

def dashPos (rs : List Char) : SurfPos := ⟨' ' :: rs, 1⟩
lemma Covered.dash {input : String} {s : ScannerState} (rs : List Char)
    (ok : let t := after s
      (moves s && s.flowLevel == 0 && t.flowLevel == 0 && clear t && !t.allowDirectives &&
        t.col == 1 && t.col != 0 && decide (levelsOf t = [FrameLevel.map 0]) &&
        decide (goOut t.tokens.toList [] = ([], []))) = true)
    (cs : CharsFromOffset (after s).input (after s).offset (' ' :: rs))
    (info : let t := after s
      (!t.needIndentCheck && decide (1 ≤ minContentIndentOf t) && t.peek? == some ' ' &&
        !t.allowDirectives && t.simpleKeyAllowed) = true)
    (route : ∀ e ev, TBlockIndented 0 .blockIn (dashPos rs) e ev →
      TResumeFrames (TDocStream ⟨input.toList, 0⟩ (after s)) [FrameLevel.map 0] e ev)
    (tail : Covered input (after s)) : Covered input s := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at info
  obtain ⟨⟨⟨⟨hn, hm⟩, hp⟩, hd⟩, ha⟩ := info
  exact .landing (dashPos rs) [] ok cs (.pendingBlock _ _ 0 [] [] route ⟨hn, hm⟩
    (by simp [L4YAML.Proofs.StreamAccum.NextIsSep, hp, isBlankBool]; decide) hd rfl ha) tail

lemma first_dash {i : String} {s : ScannerState} (rs : List Char) (c : Char)
    (hi : i.toList = c :: ':' :: '\n' :: '-' :: ' ' :: rs)
    (free : noTriple i.toList = true)
    (safe : isNsChar c) (plain : ¬ isIndicatorProp c)
    (e : SurfPos) (ev : List Event) (node : TBlockIndented 0 .blockIn (dashPos rs) e ev) :
    TResumeFrames (TDocStream ⟨i.toList, 0⟩ s) [FrameLevel.map 0] e ev := by
  refine mapRoute (cs := '\n' :: '-' :: ' ' :: rs) (n := 1) free ?_
    (.blockSeq 1 .blockOut 0 _ _ _ _ [] ev (.none _) (sslBreakAt _ _)
      (.single 0 _ _ _ e _ _ (.zero _) (.mk _ _) (gnotSpace _ _) node))
  rw [hi]
  exact .yamlKey _ _ _ (SNsPlainOneLine.mk _ _ _ _ (.nonIndicator _ c _ 0 safe plain) (.nil _)) (.none _)

lemma second_dash {s : ScannerState} (e : SurfPos) (ev : List Event)
    (node : TBlockIndented 0 .blockIn (dashPos ['c']) e ev) :
    TResumeFrames (TDocStream ⟨"a:\n- b\n- c".toList, 0⟩ s) [FrameLevel.map 0] e ev := by
  have b : TBlockIndented 0 .blockIn ⟨" b\n- c".toList, 1⟩ ⟨"- c".toList, 0⟩ [] :=
    .node _ _ _ _ _ (.flowInBlock 1 .blockIn _ ⟨"b\n- c".toList, 2⟩ ⟨"\n- c".toList, 3⟩ _ []
      (.inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _))))
      (.content _ _ _ _ _ (.plain _ _ _ _ (SNsPlainMultiLine.mk _ _ _ _ _
        (.mk _ _ _ _ (.nonIndicator _ 'b' _ 2 (by unfold isNsPlainSafe; exact (by unfold isNsChar; decide : isNsChar 'b'))
          (by unfold isIndicatorProp; decide)) (.nil _)) (.nil _)))) (sslBreakAt _ _))
  refine mapRoute (i := "a:\n- b\n- c") (cs := "\n- b\n- c".toList) (n := 1) (by decide) ?_
    (.blockSeq 1 .blockOut 0 _ _ _ _ [] ev (.none _) (sslBreakAt _ _)
      (.cons 0 _ _ _ _ _ [] ev (.zero _) (.mk _ _) (gnotSpace _ _) b
        (.single 0 _ _ _ e _ _ (.zero _) (.mk _ _) (gnotSpace _ _) node)))
  exact .yamlKey _ _ _ (SNsPlainOneLine.mk _ _ _ _ (.nonIndicator _ 'a' _ 0
    (by exact (by unfold isNsChar; decide : isNsChar 'a')) (by unfold isIndicatorProp; decide)) (.nil _)) (.none _)

set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
lemma dash_scans (i : String)
    (h : i ∈ ["a:\n- b", "a:\n- - b", "a:\n- b\n- c", "k:\n- a"]) :
    Covered i (scanSeed i) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact .skip (by decide +kernel) (.skip (by decide +kernel)
      (.dash ['b'] (by decide +kernel)
        (.cons _ (by decide +kernel) ' ' _ (by decide +kernel) (.cons _ (by decide +kernel) 'b' _ (by decide +kernel) (.at_end _ (by decide +kernel))))
        (by decide +kernel) (first_dash _ 'a' (by decide +kernel) (by decide +kernel)
          (by unfold isNsChar; decide) (by unfold isIndicatorProp; decide))
        (.rest (n := 10) (by decide +kernel))))
  · exact .skip (by decide +kernel) (.skip (by decide +kernel)
      (.dash ['-', ' ', 'b'] (by decide +kernel)
        (.cons _ (by decide +kernel) ' ' _ (by decide +kernel) (.cons _ (by decide +kernel) '-' _ (by decide +kernel) (.cons _ (by decide +kernel) ' ' _ (by decide +kernel) (.cons _ (by decide +kernel) 'b' _ (by decide +kernel) (.at_end _ (by decide +kernel))))))
        (by decide +kernel) (first_dash _ 'a' (by decide +kernel) (by decide +kernel)
          (by unfold isNsChar; decide) (by unfold isIndicatorProp; decide))
        (.rest (n := 10) (by decide +kernel))))
  · exact .skip (by decide +kernel) (.skip (by decide +kernel)
      (.dash ['b', '\n', '-', ' ', 'c'] (by decide +kernel)
        (.cons _ (by decide +kernel) ' ' _ (by decide +kernel) (.cons _ (by decide +kernel) 'b' _ (by decide +kernel) (.cons _ (by decide +kernel) '\n' _ (by decide +kernel) (.cons _ (by decide +kernel) '-' _ (by decide +kernel) (.cons _ (by decide +kernel) ' ' _ (by decide +kernel) (.cons _ (by decide +kernel) 'c' _ (by decide +kernel) (.at_end _ (by decide +kernel))))))))
        (by decide +kernel) (first_dash _ 'a' (by decide +kernel) (by decide +kernel)
          (by unfold isNsChar; decide) (by unfold isIndicatorProp; decide))
        (.skip (by decide +kernel) (.dash ['c'] (by decide +kernel)
        (.cons _ (by decide +kernel) ' ' _ (by decide +kernel) (.cons _ (by decide +kernel) 'c' _ (by decide +kernel) (.at_end _ (by decide +kernel)))) (by decide +kernel) second_dash (.rest (n := 10) (by decide +kernel))))))
  · exact .skip (by decide +kernel) (.skip (by decide +kernel)
      (.dash ['a'] (by decide +kernel)
        (.cons _ (by decide +kernel) ' ' _ (by decide +kernel) (.cons _ (by decide +kernel) 'a' _ (by decide +kernel) (.at_end _ (by decide +kernel))))
        (by decide +kernel) (first_dash _ 'k' (by decide +kernel) (by decide +kernel)
          (by unfold isNsChar; decide) (by unfold isIndicatorProp; decide))
        (.rest (n := 10) (by decide +kernel))))

def pairInput := "key: !t &x\n  - a"
def pairEnd : SurfPos := ⟨"\n  - a".toList, 10⟩
def pairEvents : List Event := [.useTag "!", .defineAnchor "x"]

lemma pairProps :
    TCNsProperties 1 .flowOut ⟨"!t &x\n  - a".toList, 5⟩ pairEnd pairEvents := by
  refine .tagFirst _ ⟨" &x\n  - a".toList, 7⟩ _ [.useTag "!"] [.defineAnchor "x"] ⟨?_, rfl⟩
    (.some _ _ _ (.mk _ ⟨"&x\n  - a".toList, 8⟩ _ [] _ ⟨.inline _ _ _
      (.whites _ _ (.mk _ _ _ (.space _ 7) (.nil _))), rfl⟩ ⟨?_, rfl⟩))
  · exact .primary _ 5 _ (.mk _ _ _ (.mk 't' _ 6 (by decide)) (.nil _))
      (by intro q h; cases h with | mk _ _ _ h => exact absurd h (by decide)) ⟨['t'], rfl, by decide⟩
  · exact .mk _ 8 _ (.mk _ _ _ (.mk 'x' _ 9 (by unfold isNsAnchorChar isNsChar; decide)) (.nil _))
      (by intro q h; cases h with | mk _ _ _ h => exact absurd h (by unfold isNsAnchorChar isNsChar; decide))

lemma pairKey : TImplicitKey ⟨pairInput.toList, 0⟩ ⟨": !t &x\n  - a".toList, 3⟩ [] :=
  .yamlKey _ _ _ (SNsPlainOneLine.mk _ _ ⟨"ey: !t &x\n  - a".toList, 1⟩ _
    (.nonIndicator _ 'k' _ 0 (by exact (by unfold isNsChar; decide : isNsChar 'k')) (by unfold isIndicatorProp; decide))
    (.cons _ ⟨"y: !t &x\n  - a".toList, 2⟩ _
      (.mk _ _ _ _ (.nil _) (.safe _ 'e' _ 1 (by exact (by unfold isNsChar; decide : isNsChar 'e')) (by decide) (by decide)))
      (.cons _ _ _ (.mk _ _ _ _ (.nil _) (.safe _ 'y' _ 2 (by exact (by unfold isNsChar; decide : isNsChar 'y'))
        (by decide) (by decide))) (.nil _)))) (.none _)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma pair_scan : Covered pairInput (scanSeed pairInput) := by
  refine .skip (by decide +kernel) (.skip (by decide +kernel) (.skip (by decide +kernel)
    (.landing pairEnd pairEvents (by decide +kernel) ?_ ?_ (.rest (n := 8) (by decide +kernel)))))
  · change CharsFromOffset _ _ ['\n', ' ', ' ', '-', ' ', 'a']
    repeat' first | apply CharsFromOffset.at_end | apply CharsFromOffset.cons | decide +kernel
  · refine .pendingProps _ _ ⟨" !t &x\n  - a".toList, 4⟩ _ 1 [] [] pairEvents
      (.inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ 4) (.nil _)))) pairProps
      (fun e ev h => ?_) ⟨by decide +kernel, by decide +kernel⟩ ?_ (by decide +kernel) (by decide +kernel)
      (P165.not_entryLast_of_B (by decide +kernel)) (by decide)
    · exact mapRoute (i := pairInput) (n := 3) (cs := " !t &x\n  - a".toList)
        (by decide) pairKey (TBlockNode.blockOut_of_blockIn h)
    · have hp : (after (after (after (after (scanSeed pairInput))))).peek? = some '\n' := by decide +kernel
      simp [L4YAML.Proofs.StreamAccum.NextIsSep, hp, isBlankBool]
      decide


lemma residual_covered (i : String) (h : i ∈ residual) : Covered i (scanSeed i) := by
  have split : i ∈ ["a:\n- b", "a:\n- - b", "a:\n- b\n- c", "k:\n- a"] ∨
      i ∈ ["&x a: b", "!t a: b", "&x a:\n  b", "a:\n  &x b: *x"] ∨ i = pairInput := by
    simp only [residual, pairInput, List.mem_cons, List.not_mem_nil, or_false] at *
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases split with hd | hp | rfl
  · exact dash_scans i hd
  · exact property_scans i hp
  · exact pair_scan

/-- The colon census selects inputs. The conclusion covers every step of their scans. -/
lemma gap_of_mem {input : String} (mem : input ∈ inputs ++ otherInputs) :
    FramesColonGap (ScanPrefix input) ValueSide input := by
  have ok := List.all_eq_true.mp whole input mem
  simp only [paid, Bool.or_eq_true, List.contains_iff_mem] at ok
  exact ok.elim (fun h => (residual_covered input h).gap) gap

lemma trace_of_mem {input : String} (mem : input ∈ inputs ++ otherInputs)
    (tokens : Array (Positioned YamlToken)) (h : scan input = .ok tokens) :
    TraceOf input (tokenEvents tokens) :=
  scan_trace_of_gap input tokens (gap_of_mem mem).framesKeyGap.framesFlowGap.framesGap.gap h

end Tests.AdversarialInstantiation.P287
