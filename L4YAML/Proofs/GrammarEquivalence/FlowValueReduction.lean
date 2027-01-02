module
public import L4YAML.Proofs.GrammarEquivalence.FlowNodeSpan
public import L4YAML.Proofs.GrammarEquivalence.FlowEntryReduction

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FlowInterior
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowKeyPrevious
open L4YAML.Tests.Guards.FlowNodeNoKey
open L4YAML.Tests.Guards.FlowNodeSpan
open L4YAML.Tests.Guards.FlowEntryReduction
open L4YAML.Tests.Guards.TypedDepthBridge
open L4YAML.Tests.Guards.TopDepthBasis
namespace L4YAML.Tests.Guards.FlowValueReduction

/-- A value marker belongs to a preceding key at its own flow depth, in a
single entry without another same-frame comma or value marker. -/
def ValueWitness (ts : Array PT) : Prop :=
  ∀ j, j < ts.size → 0 < flowNesting ts j → ts[j]!.val = .value →
    ∃ i, i < j ∧ ts[i]!.val = .key ∧ flowNesting ts i = flowNesting ts j ∧
      (∀ k, i ≤ k → k ≤ j → flowNesting ts j ≤ flowNesting ts k) ∧
      (∀ k, i < k → k < j → flowNesting ts k = flowNesting ts j →
        ts[k]!.val ≠ .flowEntry ∧ ts[k]!.val ≠ .value)

def Break (t : YamlToken) : Prop :=
  t = .flowSequenceStart ∨ t = .flowMappingStart ∨ t = .flowEntry ∨ t = .value

def AfterBreak (ts : Array PT) (p : ParseState) : Prop :=
  ∃ prev : ParseState, prev.tokens = ts ∧ prev.advance.pos = p.pos ∧
    ∃ t, prev.peek? = some t ∧ Break t

lemma site_after_break {ts : Array PT} {b : Bool} {p : ParseState}
    (h : Site ts b p) : AfterBreak ts p := by
  obtain ⟨_,prev,ht,hp,hpk | hpk⟩ := h
  · exact ⟨prev,ht,hp,_,hpk,by cases b <;> simp [Break]⟩
  · exact ⟨prev,ht,hp,_,hpk,.inr (.inr (.inl rfl))⟩

lemma no_value_after_break {ts : Array PT} (hw : ValueWitness ts) {p q : ParseState}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (hb : AfterBreak ts p) (hc : Clean p q) (hq : q.pos < ts.size) :
    q.peek? ≠ some .value := by
  intro hvalue
  have hqt := hc.1.1.trans ht
  have hs := hc.1.2.2.1
  rw [ht] at hs
  have hqf : 0 < flowNesting ts q.pos := by rwa [hs]
  have hval : ts[q.pos]!.val = .value := by
    rw [←hqt,getElem!_pos q.tokens q.pos (pos_lt_of_peek hvalue),peek_val hvalue]
  obtain ⟨i,hij,hkey,hdepth,hfloor,hbetween⟩ := hw q.pos hq hqf hval
  have hip : i < p.pos := by
    by_cases he : i < p.pos
    · exact he
    · have hc := hc.2 i (by omega) hij (by rw [ht,hdepth,hs])
      rw [ht,hkey] at hc
      exact (hc.1 rfl).elim
  obtain ⟨prev,hprev,hpos,t,hpk,hbt⟩ := hb
  have hpos' : prev.pos+1 = p.pos := hpos
  have hpl := pos_lt_of_peek hpk
  have hpl' : prev.pos < ts.size := by rwa [←hprev]
  have hv : ts[prev.pos]!.val = t := by
    rw [←hprev,getElem!_pos prev.tokens prev.pos hpl,peek_val hpk]
  have hi : i < prev.pos := by
    by_cases he : i < prev.pos
    · exact he
    · have heq : i = prev.pos := by omega
      rw [heq,hv] at hkey
      rcases hbt with hb | hb | hb | hb <;> rw [hb] at hkey <;> cases hkey
  have hj : prev.pos < q.pos := by have := hc.1.2.1; omega
  have hfl := hfloor prev.pos (by omega) (by omega)
  have step := depth_step prev.pos hpl'
  rw [←getElem!_pos ts prev.pos hpl',hv] at step
  rw [hpos'] at step
  rcases hbt with he | he | he | he
  · rw [he] at step
    simp [depthStep] at step
    omega
  · rw [he] at step
    simp [depthStep] at step
    omega
  · rw [he] at step
    simp [depthStep] at step
    have hbad := hbetween prev.pos hi hj (by omega)
    rw [hv,he] at hbad
    exact hbad.1 rfl
  · rw [he] at step
    simp [depthStep] at step
    have hbad := hbetween prev.pos hi hj (by omega)
    rw [hv,he] at hbad
    exact hbad.2 rfl

lemma boundary_of_node_after_break {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (hw : ValueWitness ts)
    {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (hb : AfterBreak ts p) (hn : p.peek? ≠ some .key)
    (h : parseNode p fuel = .ok (val,q)) : Boundary q := by
  have hc := clean_node hs ht hf h
  have hqt := hc.1.1.trans ht
  have hsame := hc.1.2.2.1
  rw [ht] at hsame
  have hqf : 0 < flowNesting ts q.pos := by rwa [hsame]
  have hql : q.pos < ts.size := by have := inside_before_end hs hqt hqf; omega
  have hnov := no_value_after_break hw ht hf hb hc hql
  have hnok := node_no_key hs ht hf hn h
  obtain ⟨t,hpk,hd⟩ := node_delimiter hs ht hf h
  rcases hd with he | he | he | he | he
  · exact .inl (he ▸ hpk)
  · exact .inr (.inl (he ▸ hpk))
  · exact .inr (.inr (he ▸ hpk))
  · exact (hnov (he ▸ hpk)).elim
  · exact (hnok (he ▸ hpk)).elim

lemma bare_seq_entry {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (hw : ValueWitness ts) {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (hsite : Site ts true p) (hn : p.peek? ≠ some .key)
    (h : parseNode p fuel = .ok (val,q)) : Boundary q :=
  boundary_of_node_after_break hs hw hsite.1.1
    (frame_positive hs hsite.1 (Nat.le_of_lt (frame_inside hs hsite.1))) (site_after_break hsite) hn h

lemma bare_map_key {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (hw : ValueWitness ts) {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (hsite : Site ts false p) (hn : p.peek? ≠ some .key)
    (h : parseNode p fuel = .ok (val,q)) : Boundary q :=
  boundary_of_node_after_break hs hw hsite.1.1
    (frame_positive hs hsite.1 (Nat.le_of_lt (frame_inside hs hsite.1))) (site_after_break hsite) hn h


def KeyEnd (p : ParseState) : Prop :=
  Boundary p ∨ p.peek? = some .value

lemma keyEnd_not_key {p : ParseState} (h : KeyEnd p) : p.peek? ≠ some .key := by
  intro hkey
  rcases h with (he | he | he) | he <;> rw [he] at hkey <;> cases hkey

lemma boundary_not_value {p : ParseState} (h : Boundary p) : p.peek? ≠ some .value := by
  intro hval
  rcases h with he | he | he <;> rw [he] at hval <;> cases hval

lemma after_nonentry_marker_not_key {input : String} {ts : Array PT} {p : ParseState} {t : YamlToken}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hf : 0 < flowNesting ts p.advance.pos) (hpk : p.peek? = some t)
    (hn : t.opensFlowEntry = false) :
    p.advance.peek? ≠ some .key := by
  intro he
  have ht' : p.advance.tokens = ts := ht
  have he' := (key_after_entry hs ht' hf he).2
  change ts[p.pos+1-1]!.val.opensFlowEntry = true at he'
  rw [show p.pos+1-1=p.pos by omega,←ht,getElem!_pos p.tokens p.pos (pos_lt_of_peek hpk),peek_val hpk,hn] at he'
  cases he'

lemma node_keyEnd {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (hn : p.peek? ≠ some .key) (h : parseNode p fuel = .ok (val,q)) : KeyEnd q := by
  have hnk := node_no_key hs ht hf hn h
  obtain ⟨t,hpk,hd⟩ := node_delimiter hs ht hf h
  rcases hd with he | he | he | he | he
  · exact .inl (.inl (he ▸ hpk))
  · exact .inl (.inr (.inl (he ▸ hpk)))
  · exact .inl (.inr (.inr (he ▸ hpk)))
  · exact .inr (he ▸ hpk)
  · exact (hnk (he ▸ hpk)).elim

lemma after_neutral_pos {ts : Array PT} {p : ParseState} {t : YamlToken}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (hp : p.peek? = some t) (hn : neutral t = true) :
    0 < flowNesting ts p.advance.pos := by
  have he := (Span.advance_neutral hp hn).2.2.1
  rw [ht] at he
  rwa [he]



/-- The shared parser finalizer with the exact optional-colon branches,
factored without changing token consumption. -/
def finishValue (p : ParseState) (fuel : Nat) (b : Bool) (savedPath : YamlPath)
    (f : YamlValue → YamlValue) : Except ScanError (YamlValue × ParseState) := do
  let (consumed,p) := p.tryConsume .value
  let (v,p) ← if consumed then
    if b then
      match p.peek? with
      | some .flowEntry | some .flowSequenceEnd | none => Except.ok (emptyNode,p)
      | _ => parseNode p fuel
    else
      match p.peek? with
      | some .flowEntry | some .flowMappingEnd | none => Except.ok (emptyNode,p)
      | _ => parseNode p fuel
  else Except.ok (emptyNode,p)
  Except.ok (f v,{p with currentPath:=savedPath})

lemma finish_value_boundary {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (hw : ValueWitness ts) {p q : ParseState} {fuel : Nat} {b : Bool} {val : YamlValue}
    {savedPath : YamlPath} {f : YamlValue → YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos) (hend : KeyEnd p)
    (h : finishValue p fuel b savedPath f = .ok (val,q)) :
    Boundary q := by
  rcases hend with hbound | hpval
  · have hnv := boundary_not_value hbound
    have he : p.tryConsume .value = (false,p) := by
      unfold ParseState.tryConsume
      cases he : p.peek? with
      | none => rfl
      | some t =>
        have hn : t ≠ .value := fun hh => hnv (hh ▸ he)
        simp [hn]
    unfold finishValue at h
    rw [he] at h
    simp only [Bool.false_eq_true,↓reduceIte,bind,Except.bind,Except.ok.injEq] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj h
    exact hbound
  · have he : p.tryConsume .value = (true,p.advance) := by simp [ParseState.tryConsume,hpval]
    have hfa := after_neutral_pos ht hf hpval rfl
    have hta : p.advance.tokens = ts := ht
    have hba : AfterBreak ts p.advance := ⟨p,ht,rfl,.value,hpval,.inr (.inr (.inr rfl))⟩
    have hnk := after_nonentry_marker_not_key hs ht hfa hpval rfl
    have hgo : ∀ v r, parseNode p.advance fuel = .ok (v,r) → Boundary r :=
      fun v r hr => boundary_of_node_after_break hs hw hta hfa hba hnk hr
    have hn : p.advance.peek? ≠ none := by
      have hi := inside_before_end hs hta hfa
      have hl : p.advance.pos < p.advance.tokens.size := by rw [hta]; omega
      change p.advance.pos < p.tokens.size at hl
      simp [ParseState.peek?,hl]
    unfold finishValue at h
    rw [he] at h
    cases b <;> simp only [Bool.true_eq,↓reduceIte,Bool.false_eq_true,bind,Except.bind] at h
    all_goals split at h
    all_goals first
      | (rename_i hp; simp only [Except.ok.injEq] at h; obtain ⟨_,rfl⟩ := Prod.mk.inj h;
         first | exact .inl hp | exact .inr (.inl hp) | exact .inr (.inr hp) | exact (hn hp).elim)
      | (split at h
         · simp at h
         · rename_i rr hrr
           obtain ⟨v,s⟩ := rr
           have hbd := hgo v s hrr
           simp only [Except.ok.injEq] at h
           obtain ⟨_,rfl⟩ := Prod.mk.inj h
           exact hbd)

lemma map_value_boundary {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (hw : ValueWitness ts) {p q : ParseState} {fuel : Nat} {val : YamlValue}
    {savedPath : YamlPath} {keyContent : String}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos) (hend : KeyEnd p)
    (h : parseFlowMappingValue p fuel savedPath keyContent = .ok (val,q)) : Boundary q := by
  let r := {p with currentPath := savedPath.push (.key keyContent)}
  have hrend : KeyEnd r := hend
  have hnk := keyEnd_not_key hrend
  have he : r.tryConsume .key = (false,r) := by
    unfold ParseState.tryConsume
    cases he : r.peek? with
    | none => rfl
    | some t =>
      have hn : t ≠ .key := fun hh => hnk (hh ▸ he)
      simp [hn]
  unfold parseFlowMappingValue at h
  change (do let (_,s) := r.tryConsume .key
             let (consumed,s) := s.tryConsume .value
             let (v,s) ← if consumed then
               match s.peek? with
               | some .flowEntry | some .flowMappingEnd | none => Except.ok (emptyNode,s)
               | _ => parseNode s fuel
             else Except.ok (emptyNode,s)
             Except.ok (v,{s with currentPath:=savedPath})) = Except.ok (val,q) at h
  rw [he] at h
  change finishValue r fuel false savedPath id = .ok (val,q) at h
  exact finish_value_boundary (p:=r) hs hw ht hf hrend h

lemma explicit_key_end {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos) (hp : p.peek? = some .key)
    (h : parseExplicitKey p.advance fuel = .ok (val,q)) : KeyEnd q := by
  have hfa := after_neutral_pos ht hf hp rfl
  have hta : p.advance.tokens = ts := ht
  have hnk := after_nonentry_marker_not_key hs ht hfa hp rfl
  unfold parseExplicitKey at h
  split at h
  · rename_i he
    simp only [Except.ok.injEq] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj h
    exact .inr he
  · rename_i he
    simp only [Except.ok.injEq] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj h
    exact .inl (.inl he)
  · rename_i he
    simp only [Except.ok.injEq] at h
    obtain ⟨_,rfl⟩ := Prod.mk.inj h
    exact .inl (.inr (.inr he))
  · exact node_keyEnd hs hta hfa hnk h



lemma single_pair_boundary {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (hw : ValueWitness ts) {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos) (hp : p.peek? = some .key)
    (h : parseSinglePairMapping p fuel = .ok (val,q)) : Boundary q := by
  have hfa := after_neutral_pos ht hf hp rfl
  have hta : p.advance.tokens = ts := ht
  have hnk := after_nonentry_marker_not_key hs ht hfa hp rfl
  cases fuel with
  | zero => simp [parseSinglePairMapping] at h
  | succ k =>
    have finish (key : YamlValue) (r : ParseState) (hend : KeyEnd r) (hspan : Span p.advance r)
        (hr : finishValue {r with currentPath:=r.currentPath.push (.key (keyPathSegment key))}
          k true r.currentPath (fun v => YamlValue.mapping .flow #[(key,v)]) = .ok (val,q)) :
        Boundary q := by
      have hrt := hspan.1.trans hta
      have hrf : 0 < flowNesting ts r.pos := by
        have he := hspan.2.2.1; rw [hta] at he; rwa [he]
      exact finish_value_boundary (p:={r with currentPath:=r.currentPath.push (.key (keyPathSegment key))}) hs hw hrt hrf hend hr
    unfold parseSinglePairMapping at h
    simp only [bind,Except.bind] at h
    split at h
    · rename_i he
      change finishValue {p.advance with currentPath:=p.advance.currentPath.push (.key (keyPathSegment emptyNode))}
        k true p.advance.currentPath (fun v => YamlValue.mapping .flow #[(emptyNode,v)]) = .ok (val,q) at h
      exact finish emptyNode p.advance (.inr he) (Span.refl _) h
    · rename_i he
      change finishValue {p.advance with currentPath:=p.advance.currentPath.push (.key (keyPathSegment emptyNode))}
        k true p.advance.currentPath (fun v => YamlValue.mapping .flow #[(emptyNode,v)]) = .ok (val,q) at h
      exact finish emptyNode p.advance (.inl (.inl he)) (Span.refl _) h
    · rename_i he
      change finishValue {p.advance with currentPath:=p.advance.currentPath.push (.key (keyPathSegment emptyNode))}
        k true p.advance.currentPath (fun v => YamlValue.mapping .flow #[(emptyNode,v)]) = .ok (val,q) at h
      exact finish emptyNode p.advance (.inl (.inr (.inl he))) (Span.refl _) h
    · split at h
      · simp at h
      · rename_i rr hr
        obtain ⟨key,r⟩ := rr
        dsimp only [] at h
        have hend := node_keyEnd hs hta hfa hnk hr
        have hspan := parseNode_floor _ k key r hr
        change finishValue {r with currentPath:=r.currentPath.push (.key (keyPathSegment key))}
          k true r.currentPath (fun v => YamlValue.mapping .flow #[(key,v)]) = .ok (val,q) at h
        exact finish key r hend hspan h

lemma entries_of_valueWitness {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (hw : ValueWitness ts) : SeqEntries ts ∧ MapEntries ts := by
  constructor
  · constructor
    · intro p k v q hsite hp hr
      exact single_pair_boundary hs hw hsite.1.1
        (frame_positive hs hsite.1 (Nat.le_of_lt (frame_inside hs hsite.1))) hp hr
    · intro p k v q hsite hn _ hr
      exact bare_seq_entry hs hw hsite hn hr
  · constructor
    · intro p k key r val q path content hsite hp hr hv
      have hpf := frame_positive hs hsite.1 (Nat.le_of_lt (frame_inside hs hsite.1))
      have hkeyEnd := explicit_key_end hs hsite.1.1 hpf hp hr
      have hsp := Span.trans (Span.advance_neutral hp rfl)
        (parseExplicitKey_floor (parseNode_floor_all k) p.advance k (by omega) key r hr)
      have hrt := hsp.1.trans hsite.1.1
      have hrf : 0 < flowNesting ts r.pos := by
        have he := hsp.2.2.1; rw [hsite.1.1] at he; rwa [he]
      exact map_value_boundary hs hw hrt hrf hkeyEnd hv
    · intro p k key r val q path content hsite hn _ hr hv
      have hbd := bare_map_key hs hw hsite hn hr
      have hpf := frame_positive hs hsite.1 (Nat.le_of_lt (frame_inside hs hsite.1))
      have hsp := parseNode_floor p k key r hr
      have hrt := hsp.1.trans hsite.1.1
      have hrf : 0 < flowNesting ts r.pos := by
        have he := hsp.2.2.1; rw [hsite.1.1] at he; rwa [he]
      exact map_value_boundary hs hw hrt hrf (.inl hbd) hv

lemma closers_of_valueWitness {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) (hw : ValueWitness ts) :
    L4YAML.Tests.Guards.FlowCloseReduction.FlowClosers ts := by
  obtain ⟨hseq,hmap⟩ := entries_of_valueWitness hs hw
  exact L4YAML.Tests.Guards.FlowFloorPayer.closers_of_any hs (any_of_entries hs hseq hmap)

end L4YAML.Tests.Guards.FlowValueReduction
