/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.StreamGuardSource

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.StreamStamp
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.CloseStaleExplicitKey L4YAML.CharPredicates
  L4YAML.Proofs.FlowAdjacency

lemma skipToEndOfLineLoop_preserves_implicitValueLine (s : ScannerState) (fuel : Nat) :
    (skipToEndOfLineLoop s fuel).implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s with
  | zero => unfold skipToEndOfLineLoop; rfl
  | succ _ ih =>
    unfold skipToEndOfLineLoop; split
    · split
      · rfl
      · exact (ih _).trans (advance_preserves_implicitValueLine _)
    · rfl

lemma skipToEndOfLine_preserves_implicitValueLine (s : ScannerState) :
    (skipToEndOfLine s).implicitValueLine = s.implicitValueLine := by
  unfold skipToEndOfLine; exact skipToEndOfLineLoop_preserves_implicitValueLine s _

lemma collectVersionMinorLoop_preserves_implicitValueLine (s : ScannerState) (minor : String) (fuel : Nat) :
    (collectVersionMinorLoop s minor fuel).snd.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s minor with
  | zero => unfold collectVersionMinorLoop; rfl
  | succ fuel' ih =>
    unfold collectVersionMinorLoop; split
    · split
      · rw [ih]; exact advance_preserves_implicitValueLine s
      · rfl
    · rfl

lemma collectVersionMajorLoop_preserves_implicitValueLine (s : ScannerState) (major : String) (fuel : Nat) :
    (collectVersionMajorLoop s major fuel).snd.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s major with
  | zero => unfold collectVersionMajorLoop; rfl
  | succ fuel' ih =>
    unfold collectVersionMajorLoop; split
    · exact advance_preserves_implicitValueLine s
    · split
      · rw [ih]; exact advance_preserves_implicitValueLine s
      · rfl
    · rfl

lemma collectDirectiveNameLoop_preserves_implicitValueLine (s : ScannerState) (name : String) (fuel : Nat) :
    (collectDirectiveNameLoop s name fuel).snd.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s name with
  | zero => unfold collectDirectiveNameLoop; rfl
  | succ fuel' ih =>
    unfold collectDirectiveNameLoop; split
    · split
      · rw [ih]; exact advance_preserves_implicitValueLine s
      · rfl
    · rfl

lemma collectTagPrefixLoop_preserves_implicitValueLine (s : ScannerState) (pfx : String) (fuel : Nat) :
    (collectTagPrefixLoop s pfx fuel).snd.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s pfx with
  | zero => unfold collectTagPrefixLoop; rfl
  | succ fuel' ih =>
    unfold collectTagPrefixLoop; split
    · split
      · rw [ih]; exact advance_preserves_implicitValueLine s
      · rfl
    · rfl

lemma collectTagHandleDirectiveLoop_preserves_implicitValueLine (s : ScannerState) (handle : String) (fuel : Nat) :
    (collectTagHandleDirectiveLoop s handle fuel).snd.implicitValueLine = s.implicitValueLine := by
  induction fuel generalizing s handle with
  | zero => unfold collectTagHandleDirectiveLoop; rfl
  | succ fuel' ih =>
    unfold collectTagHandleDirectiveLoop; split
    · split
      · rw [ih]; exact advance_preserves_implicitValueLine s
      · rfl
    · rfl

lemma scanDirective_preserves_implicitValueLine (s : ScannerState) (s' : ScannerState)
    (h : scanDirective s = .ok s') : s'.implicitValueLine = s.implicitValueLine := by
  unfold scanDirective at h
  split at h
  · contradiction
  · simp only [] at h
    split at h
    · -- YAML directive (match wrapper)
      split at h
      · rename_i s_inner h_inner
        have h_eq := Except.ok.inj h; subst h_eq
        rw [skipToEndOfLine_preserves_implicitValueLine]
        unfold scanYamlDirective at h_inner
        simp only [bind, Except.bind] at h_inner
        split at h_inner <;> try contradiction
        repeat (any_goals (split at h_inner))
        all_goals (try contradiction)
        all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
        all_goals (try simp [emitAt_preserves_implicitValueLine, skipWhitespace_preserves_implicitValueLine,
              collectVersionMinorLoop_preserves_implicitValueLine,
              collectVersionMajorLoop_preserves_implicitValueLine])
        all_goals (rw [collectDirectiveNameLoop_preserves_implicitValueLine, advance_preserves_implicitValueLine])
      · contradiction
    · split at h
      · -- TAG directive (match wrapper)
        split at h
        · rename_i s_inner h_inner
          have h_eq := Except.ok.inj h; subst h_eq
          rw [skipToEndOfLine_preserves_implicitValueLine]
          unfold scanTagDirective at h_inner
          dsimp only [] at h_inner
          simp only [bind, Except.bind] at h_inner
          split at h_inner
          · contradiction  -- [89]: a malformed `%TAG` handle is refused
          split at h_inner
          · contradiction  -- [39]: a malformed `%` escape in the `%TAG` prefix is refused
          split at h_inner <;> try (split at h_inner <;> try contradiction)
          all_goals (try contradiction)
          all_goals (simp only [Except.ok.injEq] at h_inner; subst h_inner)
          all_goals simp [emitAt_preserves_implicitValueLine, collectTagPrefixLoop_preserves_implicitValueLine,
                skipWhitespace_preserves_implicitValueLine,
                collectTagHandleDirectiveLoop_preserves_implicitValueLine,
                collectDirectiveNameLoop_preserves_implicitValueLine,
                advance_preserves_implicitValueLine]
        · contradiction
      · simp only [Except.ok.injEq] at h; subst h
        simp [skipToEndOfLine_preserves_implicitValueLine, skipWhitespace_preserves_implicitValueLine,
              collectDirectiveNameLoop_preserves_implicitValueLine, advance_preserves_implicitValueLine]

lemma advanceNLoop_preserves_implicitValueLine (s : ScannerState) (n : Nat) :
    (s.advanceNLoop n).implicitValueLine = s.implicitValueLine := by
  induction n generalizing s with
  | zero => unfold ScannerState.advanceNLoop; rfl
  | succ _ ih =>
    unfold ScannerState.advanceNLoop
    exact (ih s.advance).trans (advance_preserves_implicitValueLine s)

lemma advanceN_preserves_implicitValueLine (s : ScannerState) (n : Nat) :
    (s.advanceN n).implicitValueLine = s.implicitValueLine := by
  unfold ScannerState.advanceN; exact advanceNLoop_preserves_implicitValueLine s n

lemma scanDocumentEnd_preserves_implicitValueLine (s : ScannerState) (s' : ScannerState)
    (h : scanDocumentEnd s = .ok s') : s'.implicitValueLine = s.implicitValueLine := by
  unfold scanDocumentEnd at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [advanceN_preserves_implicitValueLine, emit_preserves_implicitValueLine,
        unwindIndents_preserves_implicitValueLine]


lemma pushSequenceIndent_preserves_implicitValueLine (s : ScannerState) (col : Int) :
    (pushSequenceIndent s col).implicitValueLine = s.implicitValueLine := by
  unfold pushSequenceIndent; split
  · simp [emit_preserves_implicitValueLine]
  · rfl

lemma scanBlockEntry_preserves_implicitValueLine (s : ScannerState) (s' : ScannerState)
    (h : scanBlockEntry s = .ok s') : s'.implicitValueLine = s.implicitValueLine := by
  unfold scanBlockEntry at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [advance_preserves_implicitValueLine, emit_preserves_implicitValueLine,
                  pushSequenceIndent_preserves_implicitValueLine]

lemma pushMappingIndent_preserves_implicitValueLine (s : ScannerState) (col : Int) :
    (pushMappingIndent s col).implicitValueLine = s.implicitValueLine := by
  unfold pushMappingIndent; split
  · simp [emit_preserves_implicitValueLine]
  · rfl

lemma scanKey_preserves_implicitValueLine (s : ScannerState) (s' : ScannerState)
    (h : scanKey s = .ok s') : s'.implicitValueLine = s.implicitValueLine := by
  unfold scanKey at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [advance_preserves_implicitValueLine, emit_preserves_implicitValueLine,
                  pushMappingIndent_preserves_implicitValueLine]

lemma scanValuePrepare_preserves_implicitValueLine (s : ScannerState) :
    (scanValuePrepare s).implicitValueLine = s.implicitValueLine := by
  unfold scanValuePrepare
  split
  · split
    · split <;> rfl
    · rfl
  · split
    · rfl
    · split
      · exact pushMappingIndent_preserves_implicitValueLine s s.col
      · rfl

lemma dispatchFlow_stamp {s t : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some t)) :
    t.implicitValueLine = s.implicitValueLine := by
  rcases L4YAML.Proofs.StepFacts.flow_elim h with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,he⟩
  · unfold scanFlowSequenceStart; simp [advance_preserves_implicitValueLine,emit_preserves_implicitValueLine]
  · unfold scanFlowSequenceEnd; simp [advance_preserves_implicitValueLine,emit_preserves_implicitValueLine]
  · unfold scanFlowMappingStart; simp [advance_preserves_implicitValueLine,emit_preserves_implicitValueLine]
  · unfold scanFlowMappingEnd; simp [advance_preserves_implicitValueLine,emit_preserves_implicitValueLine]
  · unfold scanFlowEntry at he
    simp only [bind,Except.bind] at he
    repeat' split at he
    all_goals first | cases he | (simp at he; subst he)
    all_goals change (s.emit .flowEntry).advance.implicitValueLine = s.implicitValueLine
    all_goals rw [advance_preserves_implicitValueLine,emit_preserves_implicitValueLine]
def Writes (s : ScannerState) : Prop :=
  s.inFlow=false ∧ ((scanValueClearKey s).explicitKeyLine.isSome &&
    !(scanValueClearKey s).simpleKey.possible &&
    (s.inFlow || (s.col:Int) == (scanValueClearKey s).explicitKeyCol)) = false

lemma value_stamp {s t : ScannerState} (h : scanValue s=.ok t) :
    t.implicitValueLine=s.implicitValueLine ∨
    (Writes s ∧ t.implicitValueLine=some s.line) := by
  have hc : (scanValueClearKey s).implicitValueLine=s.implicitValueLine := by
    unfold scanValueClearKey
    repeat' split
    all_goals rfl
  unfold scanValue at h
  simp only [bind,Except.bind] at h
  repeat' split at h
  all_goals first | cases h | (simp at h; subst h)
  all_goals simp only [advance_preserves_implicitValueLine,emit_preserves_implicitValueLine,
    scanValuePrepare_preserves_implicitValueLine,hc]
  all_goals first | exact .inl trivial | exact .inr ⟨by simp_all [Writes],trivial⟩

open L4YAML.Tests.Guards.PositionalStepProofs

/-- A stamp is backed by an actual earlier successful block value indicator. -/
def Origin (i : String) (s : ScannerState) (l : Nat) :=
  ∃ u p t, ScanPrefix i u ∧ scanNextToken_preprocess u=.ok (some (p,':')) ∧
    scanNextToken u=.ok (some t) ∧ scanValue (adOf p)=.ok t ∧ Writes (adOf p) ∧
    (adOf p).line=l ∧ (skipSep (surf i s)).chars.length < (skipSep (surf i u)).chars.length

lemma origin {i : String} {s : ScannerState} (path : ScanPrefix i s)
    {l : Nat} (h : s.implicitValueLine=some l) : Origin i s l := by
  induction path with
  | seed =>
    unfold scanSeed at h
    split at h
    · simp only [ScannerState.consumeBOM,ScannerState.advance] at h
      repeat' split at h
      all_goals contradiction
    · contradiction
  | @step s t path hs ih =>
    obtain ⟨p,c,hp⟩ := successful_preprocess hs
    have hpre := L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp
    have had : (adOf p).implicitValueLine=s.implicitValueLine := by unfold adOf; split <;> exact hpre
    have hlt := (native_success_advance path hs).2
    have keep (he : t.implicitValueLine=s.implicitValueLine) : Origin i t l := by
      obtain ⟨u,v,w,hu,hv,hw,hc,hg,hl,hh⟩ := ih (he.symm.trans h)
      exact ⟨u,v,w,hu,hv,hw,hc,hg,hl,Nat.lt_trans hlt hh⟩
    cases recipe_of_success hs with
    | structural hp' _ hd =>
      rw [hp] at hp'; cases hp'
      rcases structural_elim hd with ⟨_,_,rfl⟩|he|he
      · apply keep
        simp only [scanDocumentStart,advanceN_preserves_implicitValueLine,emit_preserves_implicitValueLine,
          unwindIndents_preserves_implicitValueLine,hpre]
      · exact keep ((scanDocumentEnd_preserves_implicitValueLine _ _ he).trans hpre)
      · exact keep ((scanDirective_preserves_implicitValueLine _ _ he).trans hpre)
    | flow hp' _ _ _ hd =>
      rw [hp] at hp'; cases hp'
      exact keep ((dispatchFlow_stamp hd).trans had)
    | indicator hp' _ _ _ _ hd =>
      rw [hp] at hp'; cases hp'
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hd with ⟨_,hh⟩|⟨_,hh⟩|⟨rfl,hh⟩
      · exact keep ((scanBlockEntry_preserves_implicitValueLine _ _ hh).trans had)
      · exact keep ((scanKey_preserves_implicitValueLine _ _ hh).trans had)
      · rcases value_stamp hh with hk|⟨hg,hl⟩
        · exact keep (hk.trans had)
        · exact ⟨s,p,t,path,hp,hs,hh,hg,Option.some.inj (hl.symm.trans h),hlt⟩
    | content hp' _ _ _ _ _ _ hd =>
      rw [hp] at hp'; cases hp'
      exact keep ((dispatchContent_preserves_implicitValueLine _ _ _ hd).trans had)

end L4YAML.Tests.Guards.StreamStamp
