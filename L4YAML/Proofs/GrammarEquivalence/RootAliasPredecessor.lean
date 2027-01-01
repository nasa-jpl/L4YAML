module
public import L4YAML.Proofs.GrammarEquivalence.RawAliasOrigin
public import L4YAML.Proofs.GrammarEquivalence.RootAliasDepth

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Proofs.ScannerDirectivesPresent
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.RootPropertyRun
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
namespace L4YAML.Tests.Guards.RootAliasPredecessor

lemma star_step_directives_false {s p q : ScannerState}
    (hpre : scanNextToken_preprocess s = .ok (some (p,'*')))
    (hstep : scanNextToken s = .ok (some q)) : p.directivesPresent = false := by
  have hpk := preprocess_peek_eq _ _ _ hpre
  have hn := not_boundary_of_peek hpk (by decide) (by decide)
  have hs : atDocumentStart p = false := by
    unfold atDocumentBoundary at hn
    cases he : atDocumentStart p <;> simp_all
  have he : atDocumentEnd p = false := by
    unfold atDocumentBoundary at hn
    rw [hs] at hn
    exact hn
  by_cases hd : p.directivesPresent = true
  · unfold scanNextToken at hstep
    simp only [bind,Except.bind,pure,Except.pure,hpre] at hstep
    unfold scanNextToken_dispatchStructural at hstep
    simp only [bind,Except.bind,pure,Except.pure,hs,he] at hstep
    repeat' split at hstep
    all_goals simp_all [scanNextToken_checkNoPendingDirectives]
    rename_i hh
    split at hh <;> simp at hh
  · simpa using hd

/-- The last-real positioned reader agrees with the previous-property
index when the only intervening slots are at most one key reservation. -/
lemma previous_property_reader {a : Array PT} {j : Nat} (hj : j < a.size)
    (hprop : a[j].val.isNodeProperty = true)
    (hsize : a.size = j+1 ∨ a.size = j+3)
    (hgap : ∀ k, j < k → k < a.size → a[k]!.val = .placeholder) :
    ∃ t, lastRealTokenBefore? a a.size = some t ∧ t.val.isNodeProperty = true := by
  have hn : a[j]!.val ≠ .placeholder := by
    rw [getElem!_pos a j hj]
    intro he; rw [he] at hprop; cases hprop
  refine ⟨a[j],?_,hprop⟩
  unfold lastRealTokenBefore?
  rcases hsize with hs | hs
  · have hne : a[j].val ≠ .placeholder := by rwa [getElem!_pos a j hj] at hn
    simp [hs,show j+1-1=j by omega,getElem!_pos a j hj,hne]
  · have h1 := hgap (j+1) (by omega) (by omega)
    have h2 := hgap (j+2) (by omega) (by omega)
    simp only [hs,show j+3>0 by omega,↓reduceIte,show j+3-1=j+2 by omega,h2,
      beq_self_eq_true,Bool.true_and,show j+2>0 by omega,
      show j+2-1=j+1 by omega,h1,show j+2>1 by omega,
      show j+2-2=j by omega,getElem!_pos a j hj]
    simp

/-- If a property is the final real token before an actual alias, the
preprocess can have added only its two reservation slots, not a block
close. This derives the bounded-reader premise of item 931. -/
lemma alias_prev_reader {input : String} {s p q end_ : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,'*')))
    (hstep : scanNextToken s = .ok (some q)) (htail : Tail q end_)
    (hpref : end_.tokens.toList <+: raw.toList)
    {j k : Nat} (hj : j < raw.size) (hjk : k = p.tokens.size)
    (hgap : Gap raw j k) (hprop : raw[j].val.isNodeProperty = true) :
    ∃ t, lastRealTokenBefore? (adOf p).tokens (adOf p).tokens.size = some t ∧
      t.val.isNodeProperty = true := by
  have hpj : j < p.tokens.size := by have := hgap.1; omega
  have hslots := exact_slots_at_property path hstep hpre htail hpref
  have hpropP : p.tokens[j].val.isNodeProperty = true := by
    rw [property_exact_back hslots hpj hj hprop]; exact hprop
  have hp_gap : ∀ l, j < l → l < p.tokens.size → p.tokens[l]!.val = .placeholder := by
    intro l h1 h2; exact exact_gap_placeholder hslots hgap (by omega) l h1 (by omega)
  obtain ⟨p',c,n,hpre',hP,hD⟩ := actual_halves path hstep
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  have hsj : j < s.tokens.size := by
    by_cases he : j < s.tokens.size
    · exact he
    obtain ⟨t,hget,hv,_⟩ := hP.mid (by omega) hpj
    rw [Array.getElem?_eq_getElem hpj] at hget
    rw [Option.some.inj hget] at hpropP
    rcases hv with he | he <;> rw [he] at hpropP <;> cases hpropP
  have hd := star_step_directives_false hpre hstep
  have hds : s.directivesPresent = false := by
    rwa [←preprocess_preserves_directivesPresent s p '*' hpre]
  have hreal := lastReal_of_prefix path hds
  have hjs : s.tokens.size = j+1 := by
    by_cases he : s.tokens.size = j+1
    · exact he
    have hl : j < s.tokens.size-1 := by omega
    have hsz := hP.size_le
    have hlt : s.tokens.size-1 < s.tokens.size := by omega
    have hlp : s.tokens.size-1 < p.tokens.size := by omega
    have hph := hp_gap (s.tokens.size-1) hl hlp
    have heq := hP.old (s.tokens.size-1) hlt
    rw [Array.getElem?_eq_getElem hlp,Array.getElem?_eq_getElem hlt] at heq
    rw [getElem!_pos p.tokens (s.tokens.size-1) hlp,Option.some.inj heq,←getElem!_pos s.tokens (s.tokens.size-1) hlt] at hph
    exact (hreal.2 hph).elim
  obtain ⟨E,P,hE,hEb,hPp⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_preExt hpre
  have hE0 : E = [] := by
    cases he : E with
    | nil => rfl
    | cons x xs =>
      have hsize := congrArg List.length hE
      simp [vals,toks,he] at hsize
      have hidx : s.tokens.size < p.tokens.size := by omega
      have hph := hp_gap s.tokens.size (by omega) hidx
      have hx := hEb x (by simp [he])
      have hEa := hE
      rw [List.append_assoc] at hEa
      have hget := congrArg (fun l : List YamlToken => l[s.tokens.size]?) hEa
      rw [List.getElem?_append_right (by simp [vals,toks])] at hget
      simp only [vals,toks,List.getElem?_map,Array.getElem?_toList,
        Array.getElem?_eq_getElem hidx,Option.map_some,List.length_map,Array.length_toList] at hget
      rw [show s.tokens.size-s.tokens.size=0 by omega,he] at hget
      simp at hget
      rw [getElem!_pos p.tokens s.tokens.size hidx,hget,hx] at hph
      cases hph
  have hsize := congrArg List.length hE
  simp [vals,toks,hE0,hjs] at hsize
  have hlen : p.tokens.size = j+1 ∨ p.tokens.size = j+3 := by
    rcases hPp with rfl | rfl <;> simp_all
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  rw [hadt]
  exact previous_property_reader hpj hpropP hlen hp_gap

end L4YAML.Tests.Guards.RootAliasPredecessor
