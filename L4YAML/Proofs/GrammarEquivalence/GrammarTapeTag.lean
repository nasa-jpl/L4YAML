module
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarActualStops
public import L4YAML.Proofs.Serialization.TraceOf.LeafBridge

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
namespace L4YAML.Tests.Guards.GrammarTapeTag


lemma dispatch_tag_receipt {s t : ScannerState} {q r : SurfPos}
    (h : SCNsTagProperty q r) (hm : TagStop r) (hc : ScannerSurfCorr s q)
    (hpk : s.peek? = some '!') (hd : scanNextToken_dispatchContent s '!' = .ok t) :
    ScannerSurfCorr t r ∧ t.flowStack = s.flowStack := by
  have hstack := L4YAML.Proofs.ScannerFlowStack.dispatchContent_preserves_flowStack s '!' t hd
  have h_esc := L4YAML.Proofs.StructureProduction.propertyScanEscapesOk_of_dispatch hd
  unfold scanNextToken_dispatchContent at hd
  simp only [bind, Except.bind, pure, Except.pure] at hd
  simp at hd
  split at hd
  · cases hd
  · rename_i hg
    have hfollow : propertyScanFollowerOk (scanTag s) = true := by
      simp [propertyScanOk] at hg
      exact hg.2.1
    cases ht : scanTag s with
    | error e => simp [ht] at hd
    | ok u =>
      simp [ht] at hd
      subst t
      rw [ht] at h_esc hfollow
      obtain ⟨r',_,_,_,hc',hder⟩ := L4YAML.Proofs.Serialization.TraceOf.LeafBridge.scanTag_trace s q hc hpk u ht h_esc
      have hs := L4YAML.Tests.Guards.GrammarActualStops.tagStop_of_property_follower hc' hfollow
      have he := tag_det h hder.1 hm hs
      subst r'
      exact ⟨hc',hstack⟩





lemma native_tag_dispatch {s p t : ScannerState}
    (hp : scanNextToken_preprocess s = .ok (some (p,'!')))
    (hn : scanNextToken s = .ok (some t)) : scanNextToken_dispatchContent (adOf p) '!' = .ok t := by
  obtain ⟨pp,c,hpp,hh⟩ := step_kind hn
  rw [hp] at hpp
  obtain ⟨rfl,rfl⟩ := (Prod.mk.inj (Option.some.inj (Except.ok.inj hpp)))
  rcases hh with ⟨h,_,_,_⟩ | hm | ⟨_,hf⟩ | ⟨hg,hi⟩ | ⟨hg,_,hc⟩
  · cases h
  · have hzero : p.peekAt? 0 = p.peek? := rfl
    have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p '!' hp
    simp [MarkerStep,atDocumentStart,atDocumentEnd,hzero,hpk] at hm
  · have h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hf
    simp [bind, Except.bind, pure, Except.pure] at h
  · exact ((IndicatorStep.char hi).elim (fun h => by rcases h <;> contradiction) (fun h => by rcases h <;> contradiction))
  · exact hc.2.2


end L4YAML.Tests.Guards.GrammarTapeTag
