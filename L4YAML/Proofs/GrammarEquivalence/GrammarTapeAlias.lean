module
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeNext

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.NodeProduction


open L4YAML.Tests.Guards.GrammarTapeNext
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarTapeAlias


lemma dispatch_alias_receipt {s t : ScannerState} {q r : SurfPos}
    (h : SCNsAliasNode q r) (hc : ScannerSurfCorr s q)
    (hpk : s.peek? = some '*') (hd : scanNextToken_dispatchContent s '*' = .ok t) :
    ScannerSurfCorr t r ∧ t.flowStack = s.flowStack := by
  have hstack := L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack s '*' t hd
  unfold scanNextToken_dispatchContent at hd
  simp only [bind, Except.bind, pure, Except.pure] at hd
  simp at hd
  split at hd
  · cases hd
  · split at hd
    · cases hd
    · split at hd
      · cases hd
      · rename_i u hu
        obtain ⟨r',hder,hc'⟩ := scanAnchorOrAlias_aliasNode_prod s q hc hpk u hu
        have he := alias_det h hder
        subst r'
        split at hd
        · cases hd
        · simp at hd
          subst t
          exact ⟨hc',hstack⟩





lemma native_alias_dispatch {s p t : ScannerState}
    (hp : scanNextToken_preprocess s = .ok (some (p,'*')))
    (hn : scanNextToken s = .ok (some t)) : scanNextToken_dispatchContent (adOf p) '*' = .ok t := by
  obtain ⟨pp,c,hpp,hh⟩ := step_kind hn
  rw [hp] at hpp
  obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj (Except.ok.inj hpp)))
  rcases hh with ⟨h,_,_,_⟩ | hm | ⟨_,hf⟩ | ⟨hg,hi⟩ | ⟨hg,_,hc⟩
  · cases h
  · have hzero : p.peekAt? 0 = p.peek? := rfl
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '*' hp
    simp [MarkerStep,atDocumentStart,atDocumentEnd,hzero,hpk] at hm
  · have h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hf
    simp [bind, Except.bind, pure, Except.pure] at h
  · exact ((IndicatorStep.char hi).elim (fun h => by rcases h <;> contradiction) (fun h => by rcases h <;> contradiction))
  · exact hc.2.2


end L4YAML.Tests.Guards.GrammarTapeAlias
