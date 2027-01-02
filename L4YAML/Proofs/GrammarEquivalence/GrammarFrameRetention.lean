module
public import L4YAML.Proofs.GrammarEquivalence.GrammarUnwindTrailing
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyGuardAll

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.FlowIndentStable
open L4YAML.Proofs.IndentStackBase L4YAML.Proofs.IndentStackMono L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Tests.Guards.GrammarUnwindTrailing
open L4YAML.Tests.Guards.PositionalStepProofs L4YAML.Tests.Guards.PositionalStepFacts
namespace L4YAML.Tests.Guards.GrammarFrameRetention

lemma preprocess_keeps_frame {s p : ScannerState} {c : Char} {e : IndentEntry}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hm : e∈s.indents) (hle : e.column≤(p.col:Int)) : e∈p.indents := by
  obtain ⟨u,k,hskip,hp',hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hi := skipToContent_preserves_indents s k hskip
  have hmem : e∈k.indents := by rwa [hi]
  have hpcol : p.col=u.col := by rw [hp',closeStaleExplicitKey_col,saveSimpleKey_col]
  have hpi : p.indents=u.indents := by rw [hp',closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]
  rcases hu with rfl|rfl
  · rwa [hpi]
  · have hku : k.col=p.col := by rw [hpcol]; exact (unwindIndents_col k k.col).symm
    rw [hpi]
    exact unwind_keeps_frame k.indents.size hmem (by rwa [hku])

lemma sequence_push_keeps {s : ScannerState} {col : Int} {e : IndentEntry}
    (hm : e∈s.indents) : e∈(pushSequenceIndent s col).indents := by
  unfold pushSequenceIndent
  split
  · exact Array.mem_push.mpr (.inl (by simpa [ScannerState.emit] using hm))
  · exact hm

lemma mapping_push_keeps {s : ScannerState} {col : Int} {e : IndentEntry}
    (hm : e∈s.indents) : e∈(pushMappingIndent s col).indents := by
  unfold pushMappingIndent
  split
  · exact Array.mem_push.mpr (.inl (by simpa [ScannerState.emit] using hm))
  · exact hm

lemma value_prepare_keeps {s : ScannerState} {e : IndentEntry}
    (hm : e∈s.indents) : e∈(scanValuePrepare s).indents := by
  unfold scanValuePrepare
  split
  · split
    · split
      · exact Array.mem_push.mpr (.inl hm)
      · exact hm
    · exact hm
  · split
    · exact hm
    · split
      · exact mapping_push_keeps hm
      · exact hm

lemma value_keeps {s t : ScannerState} {e : IndentEntry}
    (hd : scanValue s=.ok t) (hm : e∈s.indents) : e∈t.indents := by
  unfold scanValue at hd
  simp only [bind,Except.bind] at hd
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  split at hd <;> try contradiction
  simp only [Except.ok.injEq] at hd; subst hd
  have hck : (scanValueClearKey s).indents=s.indents := by
    unfold scanValueClearKey; split <;> try rfl
    split <;> try rfl
    split <;> rfl
  simp only [L4YAML.Proofs.ScannerLoopInvariant.advance_indents,emit_indents]
  exact value_prepare_keeps (by rwa [hck])

lemma block_dispatch_keeps {s t : ScannerState} {c : Char} {e : IndentEntry}
    (hd : scanNextToken_dispatchBlockIndicators s c=.ok (some t)) (hm : e∈s.indents) :
    e∈t.indents := by
  by_cases hf : s.inFlow=true
  · rwa [dispatchBlockIndicators_preserves_indents hf hd]
  · have hnf : s.inFlow=false := by cases h : s.inFlow <;> simp_all
    unfold scanNextToken_dispatchBlockIndicators at hd
    simp only [bind,pure,Pure.pure,Except.pure,Except.bind] at hd
    repeat (any_goals (split at hd))
    any_goals contradiction
    all_goals (try simp only [Except.ok.injEq,Option.some.injEq] at *)
    any_goals contradiction
    all_goals (try subst_vars)
    all_goals first
      | rw [scanBlockEntry_indents hnf (by assumption)]; exact sequence_push_keeps hm
      | rw [scanKey_indents hnf (by assumption)]; exact mapping_push_keeps hm
      | exact value_keeps (by assumption) hm

/-- A native body transition cannot silently retire an older frame at or
below its actual landing width. Document markers are explicitly excluded. -/
lemma body_step_keeps_frame {s p t : ScannerState} {c : Char} {e : IndentEntry}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hbody : scanNextToken_dispatchStructural p c=.ok none)
    (hm : e∈s.indents) (hle : e.column≤(p.col:Int)) : e∈t.indents := by
  have hmem := preprocess_keeps_frame hp hm hle
  have ha : e∈(adOf p).indents := by unfold adOf; split <;> exact hmem
  obtain ⟨p',c',hprep,harm⟩ := step_arms hs
  rw [hp] at hprep; cases hprep
  rcases harm with hstruct|hflow|hblock|hcontent
  · rw [hbody] at hstruct; cases hstruct
  · rw [dispatchFlowIndicators_preserves_indents hflow]; exact ha
  · exact block_dispatch_keeps hblock ha
  · rw [dispatchContent_preserves_indents hcontent.2]; exact ha

end L4YAML.Tests.Guards.GrammarFrameRetention
