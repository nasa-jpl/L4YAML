module
public import L4YAML.Proofs.GrammarEquivalence.RootAtomProducer

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.DirectiveReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Tests.Guards.RootAtomNext
open L4YAML.Tests.Guards.RootAtomColon
open L4YAML.Tests.Guards.DispatchRootEnd
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.RootBoundaryGuards
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Proofs.StreamShape
namespace L4YAML.Tests.Guards.RootAtomTransition

lemma nodeLast_allow_false {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (hn : NodeLast s) : s.allowDirectives = false := by
  obtain ⟨t,hback,hc⟩ := hn
  obtain ⟨a,b,he⟩ := Array.eq_push_of_size_ne_zero (xs := s.tokens) (by
    intro h; rw [Array.eq_empty_of_size_eq_zero h] at hback; cases hback)
  rw [he,Array.back?_push] at hback
  obtain rfl := Option.some.inj hback
  have hoff := allowReplay_of_prefix path
  unfold AllowReplay vals at hoff
  rw [he,show toks (a.push b) = toks a ++ [b.val] from by simp [toks],allowRun_snoc] at hoff
  rw [hoff]
  rcases hc with h | h | h
  · cases he' : b.val <;> simp_all [YamlToken.isNodeBody,allowStep]
  · rw [h]; rfl
  · rw [h]; rfl

lemma root_pre_ph_suffix {s p : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c))) (hb : s.indents.size ≤ 1) :
    ∃ E : List PT, p.tokens.toList = s.tokens.toList ++ E ∧ ∀ t ∈ E, t.val = .placeholder := by
  obtain ⟨u,skip,hsk,hsave,hcases⟩ := preprocess_save_elim hpre
  have htok := skipToContent_preserves_tokens s skip hsk
  have hind := L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents s skip hsk
  have hu : u.tokens = s.tokens := by
    rcases hcases with rfl | rfl
    · exact htok
    · have he : unwindIndents skip (skip.col : Int) = skip :=
        unwindIndents_of_size_le_one (by rwa [hind])
      change (unwindIndents skip (skip.col : Int)).tokens = s.tokens
      rw [he]; exact htok
  rw [hsave,closeStaleExplicitKey_tokens]
  unfold saveSimpleKey
  split
  · exact ⟨[],by simp [hu],by simp⟩
  · split
    · exact ⟨[⟨u.currentPos,.placeholder,u.currentPos⟩,⟨u.currentPos,.placeholder,u.currentPos⟩],
        by simp [hu,List.append_assoc],by simp⟩
    · exact ⟨[],by simp [hu],by simp⟩

lemma colon_not_structural {p q : ScannerState} (hpk : p.peek? = some ':') :
    scanNextToken_dispatchStructural p ':' ≠ .ok (some q) := by
  intro h
  have hn := not_boundary_of_peek hpk (by decide) (by decide)
  have hs : atDocumentStart p = false := by
    unfold atDocumentBoundary at hn
    cases he : atDocumentStart p <;> simp_all
  have he : atDocumentEnd p = false := by
    unfold atDocumentBoundary at hn
    rw [hs] at hn
    exact hn
  unfold scanNextToken_dispatchStructural at h
  simp only [bind,Except.bind,pure,Except.pure,hs,he] at h
  repeat' split at h
  all_goals simp_all

lemma root_atom_step_marker_or_depth {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q))
    (hb : s.indents.size ≤ 1) (hf : s.flowLevel = 0) (hn : NodeLast s) :
    (∃ E : List PT, ∃ t : PT, q.tokens.toList = s.tokens.toList ++ E ++ [t] ∧
      (∀ e ∈ E, e.val = .placeholder) ∧ (t.val = .documentStart ∨ t.val = .documentEnd) ∧
      Frozen q q.tokens.size) ∨
      df q.tokens 0 s.tokens.size = 1 := by
  have had := nodeLast_allow_false path hn
  have hdp : s.directivesPresent = false := by
    have hh := (dirInv_of_prefix path).2.dpAD
    cases h : s.directivesPresent
    · rfl
    · rw [had] at hh
      cases (hh h)
  have hpdp := (preprocess_preserves_directivesPresent s p c hpre).trans hdp
  have hpAD := (preprocess_preserves_allowDirectives s p c hpre).trans had
  rcases root_atom_next path hpre hstep hb hf hn with hstr | ⟨rfl,hval⟩
  · left
    have qpath : ScanPrefix input q := .step path hstep
    have hpbase : p.indents.size ≤ 1 := by
      rw [(preprocess_lastRealTokenVal_of_indents_le_one hb hn.completedTail.1.1 hpre).2]
      exact hb
    have hu : unwindIndents p (-1) = p := unwindIndents_of_size_le_one hpbase
    obtain ⟨E,hE,hph⟩ := root_pre_ph_suffix hpre hb
    rcases structural_elim hstr with ⟨_,_,rfl⟩ | he | hdir
    · let t : PT := ⟨p.currentPos,.documentStart,p.currentPos⟩
      have htok : (scanDocumentStart p).tokens = p.tokens.push t := by
        simp [scanDocumentStart,hu,advanceN_preserves_tokens,ScannerState.emit,ScannerState.currentPos,t]
      have hlast : (scanDocumentStart p).tokens.back? = some t := by rw [htok,Array.back?_push]
      exact ⟨E,t,by rw [htok,Array.toList_push,hE],hph,.inl rfl,
        frozen_document_marker qpath hlast (.inl rfl) (.inl rfl)⟩
    · let t : PT := ⟨p.currentPos,.documentEnd,p.currentPos⟩
      have htok : q.tokens = p.tokens.push t := by rw [scanDocumentEnd_tokens_eq _ _ he,hu]; rfl
      have hlast : q.tokens.back? = some t := by rw [htok,Array.back?_push]
      exact ⟨E,t,by rw [htok,Array.toList_push,hE],hph,.inr rfl,
        frozen_document_marker qpath hlast (.inr rfl) (.inr he)⟩
    · have ha := scanDirective_allowDirectives hdir
      rw [hpAD] at ha; cases ha
  · right
    have hflag : p.simpleKeyAllowed = false := by
      by_cases he : p.simpleKeyAllowed = true
      · obtain ⟨hr,t,ht,hc⟩ := hn.completedTail.1
        have hpflow : p.inFlow = false := by
          unfold ScannerState.inFlow
          rw [preprocess_preserves_flowLevel s p ':' hpre,hf]; rfl
        have hstr := root_complete_break_structural path hpre hstep hb hpflow hr he ht hc
        exact (colon_not_structural (preprocess_peek_eq s p ':' hpre) hstr).elim
      · simpa using he
    exact root_atom_colon_changes_depth path hpre hstep hval hb hf hn hpdp hflag

end L4YAML.Tests.Guards.RootAtomTransition
