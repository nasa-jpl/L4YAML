module
public import L4YAML.Proofs.GrammarEquivalence.FilteredRootAtomFollower

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.FlowReplay
open L4YAML.Tests.Guards.FlowAlphabet
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.TypedDepthBridge
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.FilteredRootAtomFollower
namespace L4YAML.Tests.Guards.RootAtomicParser

lemma inside_flow_weightless {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (i : Nat) (hi : i < ts.size)
    (hf : 0 < flowNesting ts i) : wt (some ts[i].val) = 0 := by
  have ha := alphabet_filtered hs i hi hf
  cases h : ts[i].val <;> simp_all [Allowed,plainTok,isBracket,wt]

lemma flat_span {a : Array (Positioned YamlToken)} {i j : Nat}
    (hij : i ≤ j) (hj : j ≤ a.size)
    (hflat : ∀ k (hk : k < a.size), i ≤ k → k < j → wt (some a[k].val) = 0) :
    df a 0 j = df a 0 i := by
  induction j with
  | zero =>
    have he : i = 0 := by omega
    rw [he]
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    have hj' : j < a.size := by omega
    rw [df_step_token _ _ hj',hflat j hj' (by omega) (by omega)]
    simp only [Int.add_zero]
    exact ih (by omega) (by omega) (fun k hk ha hb => hflat k hk ha (by omega))

/-- All successful root flow collections end at a document boundary.
The loop's actual scanner span is inside flow, so it changes no block
depth and the final close is a completed root atom. -/
lemma root_flow_wrap_boundary {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) {p r : ParseState} {b : Bool}
    (ht : p.tokens = ts)
    (hp : p.peek? = some (if b then .flowSequenceStart else .flowMappingStart))
    (hr : r.peek? = some (if b then .flowSequenceEnd else .flowMappingEnd))
    (hw : Span p.advance r) (hblock : df ts 0 p.pos = 0)
    (hflow : flowNesting ts p.pos = 0) :
    isBoundary (tok ts r.advance.pos) = true := by
  have hrt : r.tokens = ts := hw.1.trans ht
  have hpi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hri : r.pos < ts.size := by rw [←hrt]; exact pos_lt_of_peek hr
  have hspan := Span.wrap hp hr hw
  have hpos : p.pos ≤ r.pos+1 := hspan.2.1
  have hpval : ts[p.pos].val = (if b then .flowSequenceStart else .flowMappingStart) := by simpa [←ht] using peek_val hp
  have hrval : ts[r.pos].val = (if b then .flowSequenceEnd else .flowMappingEnd) := by simpa [←hrt] using peek_val hr
  have hflow1 : flowNesting ts (p.pos+1) = 1 := by
    have he := L4YAML.Tests.Guards.TypedDepthBridge.depth_step p.pos hpi
    rw [hpval,hflow] at he
    cases b <;> simpa [depthStep] using he
  have hflat : ∀ k (hk : k < ts.size), p.pos ≤ k → k < r.pos+1 → wt (some ts[k].val) = 0 := by
    intro k hk h1 h2
    by_cases he : k = p.pos
    · subst k; rw [hpval]; cases b <;> rfl
    · have hle := hw.2.2.2 k (by change p.pos+1 ≤ k; omega) (by omega)
      change flowNesting p.tokens (p.pos+1) ≤ flowNesting p.tokens k at hle
      rw [ht,hflow1] at hle
      exact inside_flow_weightless hs k hk (by omega)
  have hblockR := flat_span hpos (by omega) hflat
  rw [hblock] at hblockR
  have hflowR := hspan.2.2.1
  rw [ht,hflow] at hflowR
  change flowNesting ts (r.pos+1) = 0 at hflowR
  exact filtered_root_atom_follower hs hri (by rw [hrval]; cases b <;> rfl) hblockR hflowR

lemma root_sequence_boundary {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .flowSequenceStart)
    (h : parseFlowSequence p fuel = .ok (v,q))
    (hb : df ts 0 p.pos = 0) (hf : flowNesting ts p.pos = 0) :
    isBoundary (tok ts q.pos) = true := by
  unfold parseFlowSequence at h
  simp only [bind,Except.bind] at h
  split at h
  · contradiction
  · rename_i k
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      dsimp only [] at h
      have hw := parseFlowSequenceLoop_floor (parseNode_floor_all k) p.advance k #[] (by omega) items s hr
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact root_flow_wrap_boundary (b:=true) hs ht hp he hw hb hf
      · contradiction

lemma root_mapping_boundary {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .flowMappingStart)
    (h : parseFlowMapping p fuel = .ok (v,q))
    (hb : df ts 0 p.pos = 0) (hf : flowNesting ts p.pos = 0) :
    isBoundary (tok ts q.pos) = true := by
  unfold parseFlowMapping at h
  simp only [bind,Except.bind] at h
  split at h
  · contradiction
  · rename_i k
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      dsimp only [] at h
      have hw := parseFlowMappingLoop_floor (parseNode_floor_all k) p.advance k #[] (by omega) items s hr
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact root_flow_wrap_boundary (b:=false) hs ht hp he hw hb hf
      · contradiction

lemma root_body_boundary {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) {p : ParseState} {t : YamlToken}
    (ht : p.tokens = ts) (hp : p.peek? = some t) (hc : t.isNodeBody = true)
    (hb : df ts 0 p.pos = 0) (hf : flowNesting ts p.pos = 0) :
    isBoundary (tok ts p.advance.pos) = true := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hv : ts[p.pos].val = t := by simpa [←ht] using peek_val hp
  have hw : wt (some t) = 0 := by cases t <;> simp_all [YamlToken.isNodeBody,wt]
  have hfd : flowNesting ts (p.pos+1) = 0 := by
    have he := depth_step p.pos hi
    rw [hv,hf] at he
    cases t <;> simp_all [YamlToken.isNodeBody,depthStep]
  have hbd : df ts 0 (p.pos+1) = 0 := by rw [df_step_token _ _ hi,hb,hv,hw]; rfl
  exact filtered_root_atom_follower hs hi (by rw [hv]; cases t <;> simp_all [YamlToken.isNodeBody,YamlToken.completesFlowValue]) hbd hfd

end L4YAML.Tests.Guards.RootAtomicParser
