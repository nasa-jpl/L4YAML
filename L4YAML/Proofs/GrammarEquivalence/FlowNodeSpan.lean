module
public import L4YAML.Proofs.GrammarEquivalence.FlowNodeNoKey

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FlowInterior
open L4YAML.Tests.Guards.FlowNodeFollower
open L4YAML.Tests.Guards.FlowPropertyLayout
open L4YAML.Tests.Guards.FlowPropertyTransport
namespace L4YAML.Tests.Guards.FlowNodeSpan

def NotMarker (t : YamlToken) : Prop :=
  t ≠ .key ∧ t ≠ .value ∧ t ≠ .flowEntry

/-- A node span may contain markers in nested frames, but never one at
its own starting depth. -/
def Clean (p q : ParseState) : Prop :=
  Span p q ∧ ∀ i, p.pos ≤ i → i < q.pos →
    flowNesting p.tokens i = flowNesting p.tokens p.pos →
    NotMarker p.tokens[i]!.val

lemma Clean.refl (p : ParseState) : Clean p p :=
  ⟨Span.refl p,fun _ h1 h2 _ => (by omega : False).elim⟩

lemma Clean.of_eq {p q : ParseState} (ht : q.tokens = p.tokens) (hp : q.pos = p.pos) : Clean p q :=
  ⟨Span.of_eq ht hp,fun _ h1 h2 _ => (by omega : False).elim⟩

lemma Clean.trans {p q r : ParseState} (h1 : Clean p q) (h2 : Clean q r) : Clean p r := by
  refine ⟨Span.trans h1.1 h2.1,?_⟩
  intro i hi hj hd
  by_cases hlt : i < q.pos
  · exact h1.2 i hi hlt hd
  · have ht := h1.1.1
    have he := h1.1.2.2.1
    have hq : flowNesting q.tokens i = flowNesting q.tokens q.pos := by rw [ht,he,hd]
    have hh := h2.2 i (by omega) hj hq
    rwa [ht] at hh

lemma Clean.advance {p : ParseState} {t : YamlToken}
    (hp : p.peek? = some t) (hn : neutral t = true) (hm : NotMarker t) :
    Clean p p.advance := by
  refine ⟨Span.advance_neutral hp hn,?_⟩
  intro i hi hj hd
  have hpos : p.advance.pos = p.pos+1 := rfl
  have he : i = p.pos := by omega
  subst i
  have hi' := pos_lt_of_peek hp
  rw [getElem!_pos p.tokens p.pos hi',peek_val hp]
  exact hm

lemma clean_props {p q : ParseState} {props : NodeProperties}
    (h : parseNodeProperties p = .ok (props,q)) : Clean p q := by
  have hspan := parseNodeProperties_floor p props q h
  obtain ⟨ht,hl⟩ := properties_layout p props q h
  have prop_clean : ∀ (r : ParseState), isProp r.peek? = true → Clean r r.advance := by
    intro r hp
    cases he : r.peek? with
    | none => simp [isProp,he] at hp
    | some t =>
      have hpt : t.isNodeProperty = true := by simpa [isProp,he] using hp
      have hn : neutral t = true := by cases t <;> simp_all [neutral,YamlToken.isNodeProperty]
      have hm : NotMarker t := by cases t <;> simp_all [NotMarker,YamlToken.isNodeProperty]
      exact Clean.advance he hn hm
  rcases hl with ⟨hpos,_⟩ | ⟨hpos,hp1,_⟩ | ⟨hpos,hp1,hp2⟩
  · exact Clean.of_eq ht hpos
  · exact Clean.trans (prop_clean p hp1) (Clean.of_eq ht hpos)
  · exact Clean.trans (Clean.trans (prop_clean p hp1) (prop_clean p.advance hp2)) (Clean.of_eq ht hpos)

lemma clean_wrap {p r : ParseState} {b : Bool}
    (ho : p.peek? = some (if b then .flowSequenceStart else .flowMappingStart))
    (hc : r.peek? = some (if b then .flowSequenceEnd else .flowMappingEnd))
    (h : Span p.advance r) : Clean p r.advance := by
  refine ⟨Span.wrap ho hc h,?_⟩
  intro i hi hj hd
  by_cases he : i = p.pos
  · subst i
    rw [getElem!_pos p.tokens p.pos (pos_lt_of_peek ho),peek_val ho]
    cases b <;> simp [NotMarker]
  · have hr : i ≤ r.pos := by change i < r.pos+1 at hj; omega
    have hp : p.advance.pos ≤ i := by change p.pos+1 ≤ i; omega
    have hf := h.2.2.2 i hp hr
    change flowNesting p.tokens p.advance.pos ≤ flowNesting p.tokens i at hf
    have hpos := pos_lt_of_peek ho
    have hdstep := L4YAML.Tests.Guards.TypedDepthBridge.depth_step p.pos hpos
    rw [peek_val ho] at hdstep
    have hstep : flowNesting p.tokens p.advance.pos = flowNesting p.tokens p.pos+1 := by
      cases b <;> simpa [ParseState.advance,L4YAML.Tests.Guards.TopDepthBasis.depthStep] using hdstep
    omega

lemma clean_seq {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (hp : p.peek? = some .flowSequenceStart)
    (h : parseFlowSequence p fuel = .ok (val,q)) : Clean p q := by
  unfold parseFlowSequence at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i k
    split at h
    · simp at h
    · rename_i r hr
      obtain ⟨items,pr⟩ := r
      dsimp only [] at h
      have hspan := parseFlowSequenceLoop_floor (parseNode_floor_all k) p.advance k #[] (by omega) items pr hr
      split at h
      · rename_i he
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h
        exact clean_wrap (b:=true) hp he hspan
      · simp at h

lemma clean_map {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (hp : p.peek? = some .flowMappingStart)
    (h : parseFlowMapping p fuel = .ok (val,q)) : Clean p q := by
  unfold parseFlowMapping at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i k
    split at h
    · simp at h
    · rename_i r hr
      obtain ⟨pairs,pr⟩ := r
      dsimp only [] at h
      have hspan := parseFlowMappingLoop_floor (parseNode_floor_all k) p.advance k #[] (by omega) pairs pr hr
      split at h
      · rename_i he
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h
        exact clean_wrap (b:=false) hp he hspan
      · simp at h

lemma clean_content {input : String} {ts : Array PT} {p q : ParseState} {fuel : Nat}
    {props : NodeProperties} {isSeq : Bool} {val : YamlValue}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (h : parseNodeContent p fuel props isSeq = .ok (val,q)) : Clean p q := by
  have hinside := inside_before_end hs ht hf
  unfold parseNodeContent at h
  split at h
  · rename_i hp
    simp only [Except.ok.injEq] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj h
    exact Clean.advance hp rfl (by simp [NotMarker])
  · rename_i hp; exact (hinside.2.1 hp).elim
  · rename_i hp; exact (hinside.2.2.1 hp).elim
  · rename_i hp
    obtain ⟨t,htp,ha,_⟩ := peek_allowed hs ht hf
    rw [hp] at htp
    have he := Option.some.inj htp
    rw [←he] at ha
    simp [FlowAlphabet.Allowed,L4YAML.Proofs.FlowReplay.plainTok,L4YAML.Proofs.FlowReplay.isBracket] at ha
  · rename_i hp; exact clean_seq hp h
  · rename_i hp; exact clean_map hp h
  · simp only [Except.ok.injEq] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj h
    exact Clean.refl p

lemma clean_node {input : String} {ts : Array PT} {p q : ParseState}
    {fuel : Nat} {val : YamlValue} (hs : scanFiltered input = .ok ts)
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (h : parseNode p fuel = .ok (val,q)) : Clean p q := by
  cases fuel with
  | zero => simp [parseNode] at h
  | succ k =>
    unfold parseNode at h
    simp only [bind,Except.bind,pure,Except.pure] at h
    split at h
    · rename_i _ name hp
      split at h <;> first | contradiction | skip
      split at h <;> (
        simp only [Except.ok.injEq] at h
        obtain ⟨_,rfl⟩ := Prod.mk.inj h)
      · exact Clean.trans (Clean.advance hp rfl (by simp [NotMarker])) (Clean.of_eq rfl rfl)
      · exact Clean.advance hp rfl (by simp [NotMarker])
    · split at h
      · simp at h
      · rename_i r hr
        obtain ⟨props,pp⟩ := r
        dsimp only [] at h
        have hprops := clean_props hr
        have ht' := hprops.1.1.trans ht
        have hf' : 0 < flowNesting ts pp.pos := by
          have he := hprops.1.2.2.1; rw [ht] at he; rwa [he]
        split at h <;> first | contradiction | skip
        split at h
        · simp at h
        · rename_i cr hcr
          obtain ⟨v,pc⟩ := cr
          dsimp only [] at h
          have hc := clean_content hs ht' hf' hcr
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          have hfinal := applyNodeFinalization_floor v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})
          have he : (applyNodeFinalization v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2.pos = pc.pos := by
            unfold applyNodeFinalization; dsimp only []; split <;> split <;> rfl
          exact Clean.trans hprops (Clean.trans hc (Clean.of_eq hfinal.1 he))

end L4YAML.Tests.Guards.FlowNodeSpan
