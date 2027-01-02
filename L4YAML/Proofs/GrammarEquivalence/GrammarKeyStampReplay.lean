module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutKeyProgram
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedDispatch
public import L4YAML.Proofs.GrammarEquivalence.ValueStampPersistence

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarLayoutKeyProgram L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarBlockPlainSource L4YAML.Tests.Guards.GrammarPlainAcceptance
open L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ValueStampPersistence L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarKeyStampReplay

/-- A key's entry receipt remains attached to the entire one-line key
program. Its initial native stamp is retained through all key atoms. -/
def KeyHistory (i : String) (s : ScannerState) (A : Warrant) (key : SurfPos) : Prop :=
  ∃ u v c, ScanPrefix i u ∧ scanNextToken_preprocess u=.ok (some (v,c)) ∧
    ScannerSurfCorr v key ∧ AtBoundary i u A key ∧ s.implicitValueLine=u.implicitValueLine

lemma KeyHistory.transport {i : String} {s t : ScannerState} {A : Warrant} {key : SurfPos}
    (h : KeyHistory i s A key) (he : t.implicitValueLine=s.implicitValueLine) : KeyHistory i t A key := by
  obtain ⟨u,v,c,hu,hp,hc,hb,hs⟩ := h
  exact ⟨u,v,c,hu,hp,hc,hb,he.trans hs⟩

lemma no_block_value_stamp {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hs : scanNextToken s=.ok (some t))
    (hblock : ∀ u, scanNextToken_dispatchBlockIndicators (adOf p) c=.ok (some u) → (adOf p).inFlow=true) :
    t.implicitValueLine=s.implicitValueLine := by
  obtain ⟨p',c',he,harms⟩ := step_arms hs
  rw [hp] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hpre := preprocess_preserves_implicitValueLine _ _ _ hp
  have had : (adOf p).implicitValueLine=s.implicitValueLine := by rw [adOf_ivl,hpre]
  rcases harms with hstr|hflow|hbl|⟨_,hcontent⟩
  · exact (structural_ivl hstr).trans hpre
  · exact (dispatchFlow_ivl hflow).trans had
  · exact (dispatchBlock_ivl_flow hbl (hblock _ hbl)).trans had
  · exact (dispatchContent_implicitValueLine hcontent).trans had

lemma flow_stamp {i : String} {s t : ScannerState} (path : ScanPrefix i s)
    (hf : s.inFlow=true) (hs : scanNextToken s=.ok (some t)) :
    t.implicitValueLine=s.implicitValueLine := by
  obtain ⟨p,c,hp⟩ := successful_preprocess hs
  apply no_block_value_stamp hp hs
  intro _ _
  unfold ScannerState.inFlow at hf ⊢
  rwa [adOf_flowLevel,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]

lemma ordinary_not_indicator {q r : SurfPos} {c : Char}
    (ho : KeyOrdinary q r) (hh : q.chars.head?=some c) :
    c≠'-' ∧ c≠'?' ∧ c≠':' := by
  cases ho with
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh; subst c; decide
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh; subst c; decide
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh; subst c; decide
  | seq h _ _ => rw [(seq_source_head_strict h).1] at hh; cases hh; decide
  | map h _ _ => rw [(map_source_head_strict h).1] at hh; cases hh; decide
  | single h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh; subst c; decide
  | double h _ => cases h; cases ‹GLit '"' q _›; simp at hh; subst c; decide

lemma key_piece_stamp {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hprod : KeyProductive q r)
    (hs : scanNextToken s=.ok (some t)) : t.implicitValueLine=s.implicitValueLine := by
  obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path hb (KeyProductive.source (A:=A) hprod) hs
  apply no_block_value_stamp hp hs
  intro u he
  have hnf := ad_noflow (native_outside hb.depth hp)
  have hnone : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none := by
    cases hprod with
    | ordinary h _ _ =>
      obtain ⟨hd,hq,hv⟩ := ordinary_not_indicator h hh
      simp [scanNextToken_dispatchBlockIndicators,hd,hq,hv,pure,Except.pure]
    | plain h _ =>
      obtain ⟨d,rest,hq,hfacts⟩ := plain_facts (n:=0) (ctx:=.blockKey) h
      rw [hq] at hh
      simp at hh; subst d
      obtain ⟨hd,hk,hv⟩ := block_candidate (ad_corr hc) hq hnf
      by_cases hsel : c='-' ∨ c='?' ∨ c=':'
      · have hfalse := hfacts.attached hsel
        simp [scanNextToken_dispatchBlockIndicators,hnf,hd,hk,hv,hfalse,pure,Except.pure]
      · have hdn : c≠'-' := fun e => hsel (.inl e)
        have hkn : c≠'?' := fun e => hsel (.inr (.inl e))
        have hvn : c≠':' := fun e => hsel (.inr (.inr e))
        simp [scanNextToken_dispatchBlockIndicators,hdn,hkn,hvn,pure,Except.pure]
  rw [hnone] at he
  cases he

end L4YAML.Tests.Guards.GrammarKeyStampReplay
