module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalBlockHead

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarRenewalBlockHead L4YAML.Tests.Guards.GrammarRenewalStreamRun
open L4YAML.Tests.Guards.GrammarRenewalBodyRun L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarSignificant
open L4YAML.Tests.Guards.GrammarRoleTape (Read Need)
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarRenewalNative
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.FlowPlainExactMarker L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarRenewalFlowHead





lemma significant_no_block_scalar {q r : SurfPos} {a b ps qs : List Bool} {u v : L4YAML.Tests.Guards.GrammarRoleTape.Role}
    {c : Char} (hne : a≠[]) (h : Significant q r a b u v ps qs)
    (hc : q.chars.head?=some c) (hscalar : c='|' ∨ c='>') : False := by
  have hm : (!a.isEmpty)=true := by cases a <;> simp_all
  cases h with
  | neutral hread hneed hphase hsig hout =>
    cases hread with
    | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact hsig rfl
    | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ => simp [Need,hm] at hneed
    | plain h _ _ =>
      obtain ⟨d,cs,he,hfacts⟩ := plain_facts h
      rw [he] at hc; simp at hc; subst c
      exact hfacts.noScalar hscalar
    | quotedSingle h _ _ =>
      cases h; cases ‹GLit '\'' q _›; simp at hc; subst c; simp at hscalar
    | quotedDouble h _ =>
      cases h; cases ‹GLit '"' q _›; simp at hc; subst c; simp at hscalar
    | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hc; subst c; simp at hscalar
    | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hc; subst c; simp at hscalar
    | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hc; subst c; simp at hscalar
    | dash h | question h _ | colon h _ | gluedColon h | comma h =>
      cases h <;> simp at hc <;> subst c <;> simp at hscalar
  | seqOpen hl _ | seqClose hl _ | mapOpen hl _ | mapClose hl _ =>
    cases hl <;> simp at hc <;> subst c <;> simp at hscalar

lemma floor_no_block_scalar {i : String} {s p : ScannerState} {m r : SurfPos}
    {kind : Bool} {endPS : List Bool} {locked : Bool} {c : Char}
    (path : ScanPrefix i s) (h : FloorUntil i s m [kind] endPS 1 locked)
    (hl : GLit (if kind then ']' else '}') m r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c='|' ∨ c='>') : False := by
  have hhash : c≠'#' := by rcases hc with rfl|rfl <;> decide
  by_cases hend : skipSep (surf i s)=skipSep m
  · have hh : skipSep m=m := by cases kind <;> cases hl <;> rfl
    have hhead := prepared_head path hp hend.symm hh hhash
    cases kind <;> cases hl <;> simp at hhead <;> subst c <;> simp at hc
  · have hpos := floor_native_depth path h
    have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
    have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
    have hne : s.flowStack.toList.reverse≠[] := by
      intro he
      have hsz : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
      rw [he] at hsz; simp at hsz; omega
    obtain ⟨step⟩ := floor_source_step path h hf hend hp hhash
    exact significant_no_block_scalar hne step.fragment step.byte hc

lemma collection_no_block_scalar {i : String} {s p : ScannerState} {r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c='|' ∨ c='>') : False := by
  cases h with
  | seq hl ht => exact floor_no_block_scalar (kind:=true) path ht hl hp hc
  | map hl ht => exact floor_no_block_scalar (kind:=false) path ht hl hp hc






end L4YAML.Tests.Guards.GrammarRenewalFlowHead
