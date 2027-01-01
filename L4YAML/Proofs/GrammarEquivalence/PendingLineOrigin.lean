module
public import L4YAML.Proofs.GrammarEquivalence.BlockStartOrigin

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.PendingKeySound
open L4YAML.Proofs.PendingKeysStable
open L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ValueProducerOrigin
namespace L4YAML.Tests.Guards.PendingLineOrigin
set_option maxHeartbeats 6000000

/-- Stronger than MarksLe: every surviving pending mark retains its
exact source line and level, not merely existence of a mark. -/
def MarkLine (s : ScannerState) (i : Nat) (e : IndentEntry) (l : Nat) : Prop :=
  s.pendingKeys.size = s.indents.size ∧ s.indents[i]? = some e ∧
    s.pendingKeys[i]? = some (some l)

def MarkLineLe (q p : ScannerState) : Prop :=
  ∀ i e l, MarkLine q i e l → MarkLine p i e l

lemma MarkLineLe.trans {a b c : ScannerState} (hab : MarkLineLe a b) (hbc : MarkLineLe b c) :
    MarkLineLe a c := fun i e l h => hbc i e l (hab i e l h)

lemma MarkLineLe.of_eq {s q : ScannerState} (hi : q.indents = s.indents)
    (hp : q.pendingKeys = s.pendingKeys) : MarkLineLe q s := by
  intro i e l h; unfold MarkLine at h ⊢; rwa [hi,hp] at h

lemma MarkLineLe.of_drop {s q : ScannerState} (hi : q.indents = s.indents)
    (hsz : q.pendingKeys.size = s.pendingKeys.size)
    (h : ∀ (i l : Nat), q.pendingKeys[i]? = some (some l) → s.pendingKeys[i]? = some (some l)) :
    MarkLineLe q s := fun i e l ⟨h1,h2,h3⟩ =>
  ⟨by rw [←hsz,←hi]; exact h1,by rwa [←hi],h i l h3⟩

lemma MarkLineLe.push_none {s q : ScannerState} {x : IndentEntry}
    (hi : q.indents = s.indents.push x) (hp : q.pendingKeys = s.pendingKeys.push none) :
    MarkLineLe q s := by
  intro i e l ⟨h1,h2,h3⟩
  rw [hi,hp] at h1; rw [hi] at h2; rw [hp] at h3
  simp only [Array.size_push] at h1
  have hlt : i < s.pendingKeys.size := by
    rcases Nat.lt_trichotomy i s.pendingKeys.size with h | h | h
    · exact h
    · subst h; simp at h3
    · rw [Array.getElem?_eq_none (by simp; omega)] at h3; cases h3
  exact ⟨by omega,by simpa [Array.getElem?_push,show i ≠ s.indents.size by omega] using h2,
    by simpa [Array.getElem?_push,show i ≠ s.pendingKeys.size by omega] using h3⟩

lemma MarkLineLe.pop {s q : ScannerState}
    (hi : q.indents = s.indents.pop) (hp : q.pendingKeys = s.pendingKeys.pop) :
    MarkLineLe q s := by
  intro i e l ⟨h1,h2,h3⟩
  rw [hi,hp] at h1; rw [hi] at h2; rw [hp] at h3
  simp only [Array.size_pop] at h1
  rw [Array.getElem?_pop] at h2 h3
  split at h2
  · split at h3
    · exact ⟨by omega,h2,h3⟩
    · cases h3
  · cases h2

lemma unwind_marks {s : ScannerState} (col : Int) (fuel : Nat) :
    MarkLineLe (unwindIndentsLoop s col fuel) s := by
  induction fuel generalizing s with
  | zero => exact .of_eq (by simp [unwindIndentsLoop]) (by simp [unwindIndentsLoop])
  | succ n ih =>
    unfold unwindIndentsLoop
    split
    · obtain ⟨h1,h2,_⟩ := unwindPop_fields s
      exact MarkLineLe.trans (ih (s := _)) (.pop h1 h2)
    · exact .of_eq rfl rfl

lemma stale_marks (s : ScannerState) : MarkLineLe (closeStaleExplicitKey s) s := by
  refine .of_drop (closeStaleExplicitKey_indents s) ?_ (closeStaleExplicitKey_marked s)
  rcases closeStaleExplicitKey_cases s with h | ⟨c,_,h⟩
  · rw [h]
  · rw [h]; exact closeStale_size _ _ _ _ _

lemma preprocess_marks {s q : ScannerState} {c : Char}
    (h : scanNextToken_preprocess s = .ok (some (q,c))) : MarkLineLe q s := by
  unfold scanNextToken_preprocess at h
  simp only [bind,pure,Pure.pure,Except.pure,Except.bind] at h
  split at h
  · contradiction
  · rename_i p hp
    have hpk := skipToContent_preserves_pendingKeys s p hp
    have hind := L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents s p hp
    have h0 : MarkLineLe p s := .of_eq hind hpk
    split at h
    · simp at h
    · split at h
      · split at h
        · contradiction
        · split at h
          · simp at h
          · simp only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
            obtain ⟨rfl,rfl⟩ := h
            exact ((stale_marks _).trans
              (.of_eq (L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_preserves_indents _)
                (saveSimpleKey_preserves_pendingKeys _))).trans
              ((unwind_marks _ _).trans h0)
      · split at h
        · contradiction
        · split at h
          · simp at h
          · simp only [Except.ok.injEq,Option.some.injEq,Prod.mk.injEq] at h
            obtain ⟨rfl,rfl⟩ := h
            exact ((stale_marks _).trans
              (.of_eq (L4YAML.Proofs.PreprocessIndentStable.saveSimpleKey_preserves_indents _)
                (saveSimpleKey_preserves_pendingKeys _))).trans h0

lemma pushSeq_marks (s : ScannerState) (col : Int) :
    MarkLineLe (pushSequenceIndent s col) s := by
  unfold pushSequenceIndent; split
  · exact .push_none rfl rfl
  · exact .of_eq rfl rfl

lemma pushMap_marks (s : ScannerState) (col : Int) :
    MarkLineLe (pushMappingIndent s col) s := by
  unfold pushMappingIndent; split
  · exact .push_none rfl rfl
  · exact .of_eq rfl rfl

lemma key_marks {s q : ScannerState} (hf : s.inFlow = false) (h : scanKey s = .ok q)
    {i : Nat} {e : IndentEntry} {l : Nat} (hm : MarkLine q i e l) :
    MarkLine s i e l ∨ l = s.line := by
  have hi := L4YAML.Proofs.PreprocessIndentStable.scanKey_indents hf h
  have hp := scanKey_pendingKeys hf h
  obtain ⟨h1,h2,h3⟩ := hm
  have hlt : i < q.indents.size := by
    by_cases hlt : i < q.indents.size
    · exact hlt
    · rw [Array.getElem?_eq_none (by omega)] at h2; cases h2
  by_cases hlast : i+1 = q.indents.size
  · right
    rw [hp,Array.set!_eq_setIfInBounds] at h3
    have e : (pushMappingIndent s s.col).indents.size-1 = i := by rw [←hi]; omega
    rw [e,Array.getElem?_setIfInBounds] at h3
    have hh : i < (pushMappingIndent s s.col).pendingKeys.size := by
      rw [hp,hi,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] at h1
      rw [hi] at hlt
      omega
    simp [hh] at h3
    exact h3.symm
  · left
    refine pushMap_marks s _ i e l ⟨?_,by rwa [←hi],?_⟩
    · rw [hp,hi] at h1; simpa using h1
    · rw [hp,Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_ne (by rw [hi] at hlast hlt; omega)] at h3
      exact h3


lemma value_prepare_marks (s : ScannerState) : MarkLineLe (scanValuePrepare s) s := by
  unfold scanValuePrepare
  repeat' split
  all_goals first
    | exact .of_eq rfl rfl
    | exact .push_none rfl rfl
    | exact pushMap_marks _ _

lemma value_marks {s q : ScannerState} (h : scanValue s = .ok q) : MarkLineLe q s := by
  unfold scanValue at h
  simp only [bind,Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Except.ok.injEq] at h; subst h
  obtain ⟨hck1,hck2,_⟩ := scanValueClearKey_core s
  have hadv : MarkLineLe (((scanValuePrepare (scanValueClearKey s)).emit .value).advance) s :=
    (MarkLineLe.of_eq (by rw [L4YAML.Proofs.EmitterScannability.advance_preserves_indents]; rfl)
      (by rw [advance_preserves_pendingKeys,emit_pendingKeys])).trans
      ((value_prepare_marks _).trans (.of_eq hck1 hck2))
  refine MarkLineLe.trans (MarkLineLe.of_drop
    (s := ((scanValuePrepare (scanValueClearKey s)).emit .value).advance) rfl ?_ ?_) hadv
  · show (ite _ _ _ : Array (Option Nat) × Option Nat × Int).1.size = _
    split
    · rfl
    · split
      · rfl
      · exact closeAt_size _ _ _
  · intro i l hi
    change (ite _ _ _ : Array (Option Nat) × Option Nat × Int).1[i]? = _ at hi
    split at hi
    · exact hi
    · split at hi
      · exact hi
      · exact (closeAt_marked _ _ _ _ _ hi).1

lemma blockEntry_marks {s q : ScannerState} (hf : s.inFlow = false)
    (h : scanBlockEntry s = .ok q) : MarkLineLe q s :=
  (MarkLineLe.of_eq (L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_indents hf h)
    (scanBlockEntry_pendingKeys hf h)).trans (pushSeq_marks _ _)

lemma flow_marks {s q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some q)) :
    MarkLineLe q s :=
  .of_eq (L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents h)
    (dispatchFlowIndicators_preserves_pendingKeys h)

lemma content_marks {s q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent s c = .ok q) : MarkLineLe q s :=
  .of_eq (L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents h)
    (dispatchContent_pendingKeys h)

lemma structural_marks {s q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural s c = .ok (some q)) : MarkLineLe q s := by
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · have hm : MarkLineLe (scanDocumentStart s) (unwindIndents s (-1)) := by
      apply MarkLineLe.of_eq
      · unfold scanDocumentStart
        simp [L4YAML.Proofs.IndentStackBase.advanceN_preserves_indents, ScannerState.emit]
      · unfold scanDocumentStart
        simp [advanceN_preserves_pendingKeys,ScannerState.emit]
    exact hm.trans (unwind_marks _ _)
  · have hm : MarkLineLe q (unwindIndents s (-1)) := by
      apply MarkLineLe.of_eq
      · exact (L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields _ _ he).2.2.2.1
      · unfold scanDocumentEnd at he
        simp only [bind,Except.bind] at he
        repeat' split at he
        all_goals first | contradiction | (simp only [Except.ok.injEq] at he; subst he; simp [advanceN_preserves_pendingKeys,ScannerState.emit])
    exact hm.trans (unwind_marks _ _)
  · exact .of_eq (L4YAML.Proofs.IndentStackBase.scanDirective_preserves_indents hd)
      (scanDirective_preserves_pendingKeys hd)


open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.LineBoundClosure
open L4YAML.Tests.Guards.ValueStampPersistence
open L4YAML.Tests.Guards.FrozenBlockPrefix

/-- The only newly stamped pending key line is the actual source line of
a block explicit-key dispatch. All other marks retain their exact line
and level, including across nested flow and EOF-related directives. -/
lemma mark_step_origin {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (step : scanNextToken s = .ok (some q)) {i : Nat} {e : IndentEntry} {l : Nat}
    (hm : MarkLine q i e l) : MarkLine s i e l ∨ (s.line ≤ l ∧ l ≤ q.line) := by
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hprep := preprocess_marks hpre
  have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
  have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have prev (h : MarkLineLe q (adOf p)) := (h.trans (had.trans hprep)) i e l hm
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · exact .inl ((structural_marks hstr).trans hprep i e l hm)
  · exact .inl (prev (flow_marks hflow))
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨hc,he⟩ | ⟨hc,he⟩ | ⟨hc,he⟩
    · by_cases hf : (adOf p).inFlow = false
      · exact .inl (prev (blockEntry_marks hf he))
      · have hf' : (adOf p).inFlow = true := by simpa using hf
        rw [hc] at hblock
        unfold scanNextToken_dispatchBlockIndicators at hblock
        simp [hf',pure,Except.pure] at hblock
    · by_cases hf : (adOf p).inFlow = false
      · rcases key_marks hf he hm with hp | hl
        · exact .inl (hprep i e l (had i e l hp))
        · right
          rw [hadline] at hl
          have hsz := block_grows hblock
          rw [hadt] at hsz
          have hh := new_line hP hD (keysOK_of_prefix path) hsz hP.size_le
          have hpLine := lineBound_of_prefix (.step path step) p.tokens.size hsz p.line hh
          rw [hl]
          exact ⟨hP.line,hpLine⟩
      · have hf' : (adOf p).inFlow = true := by simpa using hf
        exact .inl (prev (.of_eq (L4YAML.Proofs.FlowIndentStable.scanKey_indents_of_inFlow hf' he)
          (scanKey_pendingKeys_of_inFlow hf' he)))
    · exact .inl (prev (value_marks he))
  · exact .inl (prev (content_marks hcontent))

/-- On a same-line scanner tail, a pending mark of a different line is
never invented. It was already present with its exact level and line
at the beginning of the tail. -/
lemma earlier_mark_tail {input : String} {start end_ : ScannerState}
    (path : ScanPrefix input start) (tail : Tail start end_)
    (hl : end_.line = start.line) {i : Nat} {e : IndentEntry} {l : Nat}
    (hm : MarkLine end_ i e l) (hne : l ≠ start.line) :
    MarkLine start i e l := by
  have mono (t : ScannerState) (h : Tail start t) : start.line ≤ t.line ∧ ScanPrefix input t := by
    induction h with
    | refl => exact ⟨Nat.le_refl _,path⟩
    | step _ h ih => exact ⟨Nat.le_trans ih.1 (step_line_le ih.2 h),.step ih.2 h⟩
  induction tail with
  | refl => exact hm
  | @step a b ht h ih =>
    have hp := mono a ht
    have hle := step_line_le hp.2 h
    have hal : a.line = start.line := by omega
    rcases mark_step_origin hp.2 h hm with hm' | hnew
    · exact ih hal hm'
    · exact (hne (by omega)).elim


/-- The explicit keyless colon that does not stamp its own line names
a concrete pending-key slot at the colon's exact column. -/
lemma explicit_mark_at_colon {input : String} {s p : ScannerState} {c : Char} {l : Nat}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false)
    (he : (scanValueClearKey (adOf p)).explicitKeyLine = some l)
    (hc : ((adOf p).col : Int) = (scanValueClearKey (adOf p)).explicitKeyCol) :
    ∃ i e, MarkLine p i e l ∧ e.column = (p.col : Int) := by
  have hS := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have hsp := preprocess_sound hpre hS.sound hS.mono
  have h0 := (inFlow_false_iff p).1 hf
  have hreg := hsp.reg h0
  have hclear := L4YAML.Proofs.PendingKeySound.scanValueClearKey_core (adOf p)
  have had : (adOf p).explicitKeyLine = p.explicitKeyLine ∧
      (adOf p).explicitKeyCol = p.explicitKeyCol ∧ (adOf p).col = p.col := by
    unfold adOf; split <;> exact ⟨rfl,rfl,rfl⟩
  have hline : p.explicitKeyLine = some l := by rwa [hclear.2.2.2.1,had.1] at he
  have hce : (p.col : Int) = p.explicitKeyCol := by
    rwa [hclear.2.2.2.2.1,had.2.1,had.2.2] at hc
  have hreg' : PendingKeys.innermost p.indentColumns p.pendingKeys = (some l,p.explicitKeyCol) := by
    rw [hline,innermostPendingKey_eq] at hreg; exact hreg.symm
  obtain ⟨i,hi,hmark,hc'⟩ := innermost_some_mem _ _ _ _ hreg'
  obtain ⟨col,hcolEq,hcolNN⟩ := hsp.slots.2 i l hmark
  rw [hcolEq] at hc'; simp at hc'
  rw [indentColumns_getElem?] at hcolEq
  obtain ⟨e,he' ,hecol⟩ := Option.map_eq_some_iff.mp hcolEq
  exact ⟨i,e,⟨hsp.slots.1,he',hmark⟩,hecol.trans (hc'.trans hce.symm)⟩

end L4YAML.Tests.Guards.PendingLineOrigin
