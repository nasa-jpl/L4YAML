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
namespace L4YAML.Tests.Guards.GrammarTapeAnchor







lemma native_anchor_dispatch {s p t : ScannerState}
    (hp : scanNextToken_preprocess s = .ok (some (p,'&')))
    (hn : scanNextToken s = .ok (some t)) : scanNextToken_dispatchContent (adOf p) '&' = .ok t := by
  obtain ⟨pp,c,hpp,hh⟩ := step_kind hn
  rw [hp] at hpp
  obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj (Except.ok.inj hpp)))
  rcases hh with ⟨h,_,_,_⟩ | hm | ⟨_,hf⟩ | ⟨hg,hi⟩ | ⟨hg,_,hc⟩
  · cases h
  · have hzero : p.peekAt? 0 = p.peek? := rfl
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '&' hp
    simp [MarkerStep,atDocumentStart,atDocumentEnd,hzero,hpk] at hm
  · have h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hf
    simp [bind, Except.bind, pure, Except.pure] at h
  · exact ((IndicatorStep.char hi).elim (fun h => by rcases h <;> contradiction) (fun h => by rcases h <;> contradiction))
  · exact hc.2.2


end L4YAML.Tests.Guards.GrammarTapeAnchor
