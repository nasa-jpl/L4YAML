module
public import L4YAML.Proofs.GrammarEquivalence.ActualMapFlag

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.FlowReplay
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.BlockOwnerSpan
open L4YAML.Tests.Guards.ActualBlockOwner
open L4YAML.Tests.Guards.ActualIndentlessReceipt
open L4YAML.Tests.Guards.ActualBalanceComposition
open L4YAML.Tests.Guards.ActualMapFlag
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.FlowAlphabet
open L4YAML.Tests.Guards.FlowPropertyTransport
namespace L4YAML.Tests.Guards.ActualClosedSpan

def ClosedFlag (ts : Array PT) (c : Nat) (i : Nat) : Prop :=
  ((ts.toList.take i).foldl (seqOpenStep (c : Int)) false) = false

def NestedDashes (ts : Array PT) (a b : Nat) : Prop :=
  ∀ i (hi : i < ts.size), a ≤ i → i < b → ts[i].val = .blockEntry → 0 < df ts a i

def EndToken (ts : Array PT) (b : Nat) : Prop :=
  ∃ i, ∃ hi : i < ts.size, b = i+1 ∧ (ts[i].val.completesFlowValue = true ∨ ts[i].val = .blockEnd)

lemma flag_preserved {ts : Array PT} {a b c : Nat} (hab : a ≤ b) (hb : b ≤ ts.size)
    (hflag : ClosedFlag ts c a)
    (hne : ∀ i (hi : i < ts.size), a ≤ i → i < b → ts[i].val ≠ .blockEntry ∨ ts[i].pos.col ≠ c) :
    ClosedFlag ts c b := by
  induction b with
  | zero =>
    have he : a = 0 := by omega
    simpa [he] using hflag
  | succ b ih =>
    by_cases hEq : a = b+1
    · simpa [hEq] using hflag
    have hi : b < ts.size := by omega
    have hprior := ih (by omega) (by omega) (fun i hi h1 h2 => hne i hi h1 (by omega))
    unfold ClosedFlag at hprior ⊢
    rw [List.take_succ_eq_append_getElem (by simpa using hi),List.foldl_append,hprior]
    simp only [Array.getElem_toList,List.foldl_cons,List.foldl_nil]
    apply seqOpenStep_preserve_false
    rcases hne b hi (by omega) (by omega) with h | h
    · exact .inl h
    · exact .inr (fun he => h (Int.ofNat_inj.mp he))

lemma no_entry_from_flag {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {i c : Nat} (hi : i < ts.size) (howner : (R ts i).getLast? = some ((c : Int),false))
    (hflag : ClosedFlag ts c i) (hend : EndToken ts i) : ts[i].val ≠ .blockEntry := by
  intro he
  obtain ⟨kind,hown,hrem⟩ := filtered_entry_receipt hs hi he
  rw [howner] at hown
  have hpair := Prod.mk.inj (Option.some.inj hown)
  obtain ⟨p,hprefix,hcol,hallow⟩ := hrem hpair.2.symm
  have hcol' : p.col = c := by rw [hcol]; exact Int.ofNat_inj.mp hpair.1.symm
  obtain ⟨j,hj,hij,hbody⟩ := hend
  have hl : (ts.toList.take i).getLast? = some ts[j] := by
    rw [hij,List.take_succ_eq_append_getElem (by simpa using hj)]
    simp [List.getLast?_append]
  have hlast' : (p.tokens.filter keep).toList.getLast? = some ts[j] := by rwa [hprefix]
  have hnp : ts[j].val.isNodeProperty = false := by
    cases h : ts[j].val <;> simp_all [YamlToken.completesFlowValue,YamlToken.isNodeProperty]
  have hno : ts[j].val.offersNodeSlot = false := by
    cases h : ts[j].val <;> simp_all [YamlToken.completesFlowValue,YamlToken.offersNodeSlot]
  have hslot := not_awaited_of_last hlast' hnp hno
  have hseq : sameIndentSequenceOpen p.tokens (p.col : Int) = false := by
    rw [same_indent_filter,hprefix,hcol']; exact hflag
  rcases hallow with h | h
  · rw [hslot] at h; cases h
  · rw [hseq] at h; cases h

/-- The scanner's closed flag and nested-only dash span exclude a sibling
entry at the actual completed node. No parser branch is assumed here. -/
lemma completed_span_no_entry {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {p q : ParseState} {c : Nat} (ht : p.tokens = ts) (hq : q.pos ≤ ts.size)
    (howner : (R ts p.pos).getLast? = some ((c : Int),false))
    (hflag : ClosedFlag ts c p.pos) (hnest : NestedDashes ts p.pos q.pos)
    (hend : EndToken ts q.pos) (hspan : BlockParserFloor.Span p q)
    (hr : Receipt ts p q) : q.peek? ≠ some .blockEntry := by
  intro he
  have hi : q.pos < ts.size := by rw [←hr.1]; exact pos_lt_of_peek he
  have hval : ts[q.pos].val = .blockEntry := by simpa [←hr.1] using ParserFloor.peek_val he
  have hR := owner_of_balanced_span ht hq hspan hr.2.1
  have hown : (R ts q.pos).getLast? = some ((c : Int),false) := by rwa [hR]
  have hflag' := flag_preserved hspan.2.1 hq hflag (fun i hi h1 h2 => by
    by_cases hd : ts[i].val = .blockEntry
    · right
      have hfloor : ∀ k, p.pos ≤ k → k ≤ i → 0 ≤ df ts p.pos k := fun k hk1 hk2 => by rw [←ht]; exact hspan.2.2 k hk1 (by omega)
      have hgt := nested_entry_gt hs h1 hi hd howner hfloor (hnest i hi h1 h2 hd)
      omega
    · exact .inl hd)
  exact no_entry_from_flag hs hi hown hflag' hend hval

lemma body_completed {ts : Array PT} {p : ParseState} {t : YamlToken}
    (ht : p.tokens = ts) (hp : p.peek? = some t) (hb : t.isNodeBody = true) :
    NestedDashes ts p.pos p.advance.pos ∧ EndToken ts p.advance.pos := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hv : ts[p.pos].val = t := by simpa [←ht] using ParserFloor.peek_val hp
  refine ⟨?_,⟨p.pos,hi,rfl,.inl ?_⟩⟩
  · intro i hlt h1 h2 hd
    change i < p.pos+1 at h2
    have he : i=p.pos := by omega
    subst i; rw [hv] at hd; rw [hd] at hb; cases hb
  · rw [hv]; cases t <;> simp_all [YamlToken.isNodeBody,YamlToken.completesFlowValue]

lemma explicit_wrap_completed {ts : Array PT} {p s : ParseState} {b : Bool}
    (ht : p.tokens = ts)
    (hp : p.peek? = some (if b then .blockSequenceStart else .blockMappingStart))
    (hs : s.peek? = some .blockEnd) (hw : BlockParserFloor.Span p.advance s) :
    NestedDashes ts p.pos s.advance.pos ∧ EndToken ts s.advance.pos := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hst : s.tokens = ts := hw.1.trans ht
  have hsi : s.pos < ts.size := by rw [←hst]; exact pos_lt_of_peek hs
  have hv : ts[p.pos].val = (if b then .blockSequenceStart else .blockMappingStart) := by simpa [←ht] using ParserFloor.peek_val hp
  have hsv : ts[s.pos].val = .blockEnd := by simpa [←hst] using ParserFloor.peek_val hs
  refine ⟨?_,⟨s.pos,hsi,rfl,.inr hsv⟩⟩
  intro i hlt h1 h2 hd
  by_cases h0 : i = p.pos
  · subst i; rw [hv] at hd; cases b <;> cases hd
  by_cases hlast : i = s.pos
  · subst i; rw [hsv] at hd; cases hd
  have hstart : df ts p.pos (p.pos+1) = 1 := by
    rw [df_one]; change wt (ts[p.pos]?.map Positioned.val) = 1
    rw [Array.getElem?_eq_getElem hi]; simp only [Option.map_some,hv]; cases b <;> rfl
  have hfl := hw.2.2 i (by change p.pos+1 ≤ i; omega) (by change i < s.pos+1 at h2; omega)
  change 0 ≤ df p.tokens (p.pos+1) i at hfl
  rw [ht] at hfl
  rw [df_add ts (show p.pos ≤ p.pos+1 by omega) (by omega : p.pos+1 ≤ i),hstart]
  omega

lemma flow_wrap_completed {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {p s : ParseState} {b : Bool} (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hp : p.peek? = some (if b then .flowSequenceStart else .flowMappingStart))
    (he : s.peek? = some (if b then .flowSequenceEnd else .flowMappingEnd))
    (hw : ParserFloor.Span p.advance s) :
    NestedDashes ts p.pos s.advance.pos ∧ EndToken ts s.advance.pos := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hst : s.tokens = ts := hw.1.trans ht
  have hsi : s.pos < ts.size := by rw [←hst]; exact pos_lt_of_peek he
  have hv : ts[p.pos].val = (if b then .flowSequenceStart else .flowMappingStart) := by simpa [←ht] using ParserFloor.peek_val hp
  have hsv : ts[s.pos].val = (if b then .flowSequenceEnd else .flowMappingEnd) := by simpa [←hst] using ParserFloor.peek_val he
  refine ⟨?_,⟨s.pos,hsi,rfl,.inl ?_⟩⟩
  · intro i hlt h1 h2 hd
    by_cases h0 : i = p.pos
    · subst i; rw [hv] at hd; cases b <;> cases hd
    have hflow1 : flowNesting ts (p.pos+1) = 1 := by
      have h := TypedDepthBridge.depth_step p.pos hi
      rw [hv,hf] at h
      cases b <;> simpa [depthStep] using h
    have hfl := hw.2.2.2 i (by change p.pos+1 ≤ i; omega) (by change i < s.pos+1 at h2; omega)
    change flowNesting p.tokens (p.pos+1) ≤ flowNesting p.tokens i at hfl
    rw [ht,hflow1] at hfl
    have hallow := alphabet_filtered hs i hlt (by omega)
    rw [hd] at hallow
    simp [Allowed,plainTok,isBracket] at hallow
  · rw [hsv]; cases b <;> rfl

lemma explicit_sequence_completed {ts : Array PT} {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .blockSequenceStart)
    (hbal : df ts 0 q.pos = df ts 0 p.pos) (h : parseBlockSequence p fuel = .ok (v,q)) :
    NestedDashes ts p.pos q.pos ∧ EndToken ts q.pos := by
  unfold parseBlockSequence at h
  cases fuel with
  | zero => simp at h
  | succ k =>
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      dsimp only [] at h
      have hw := BlockParserFloor.parseBlockSequenceLoop_floor (BlockParserFloor.parseNode_floor_all k) p.advance k #[] (by omega) items s hr
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact explicit_wrap_completed (b:=true) ht hp he hw
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
        have hv : ts[p.pos].val = .blockSequenceStart := by simpa [←ht] using ParserFloor.peek_val hp
        have hbal1 : df ts 0 (p.pos+1) = df ts 0 p.pos + 1 := by rw [PreRootBlockEnd.df_step_token _ _ hi,hv]; rfl
        have hf := hw.2.2 s.pos hw.2.1 (Nat.le_refl _)
        change 0 ≤ df p.tokens (p.pos+1) s.pos at hf
        rw [ht] at hf
        have hd := df_add ts (Nat.zero_le (p.pos+1)) hw.2.1
        change df ts 0 s.pos = df ts 0 (p.pos+1) + df ts (p.pos+1) s.pos at hd
        omega

lemma explicit_mapping_completed {ts : Array PT} {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .blockMappingStart)
    (hbal : df ts 0 q.pos = df ts 0 p.pos) (h : parseBlockMapping p fuel = .ok (v,q)) :
    NestedDashes ts p.pos q.pos ∧ EndToken ts q.pos := by
  unfold parseBlockMapping at h
  cases fuel with
  | zero => simp at h
  | succ k =>
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      dsimp only [] at h
      have hw := BlockParserFloor.parseBlockMappingLoop_floor (BlockParserFloor.parseNode_floor_all k) p.advance k #[] (by omega) items s hr
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact explicit_wrap_completed (b:=false) ht hp he hw
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
        have hv : ts[p.pos].val = .blockMappingStart := by simpa [←ht] using ParserFloor.peek_val hp
        have hbal1 : df ts 0 (p.pos+1) = df ts 0 p.pos + 1 := by rw [PreRootBlockEnd.df_step_token _ _ hi,hv]; rfl
        have hf := hw.2.2 s.pos hw.2.1 (Nat.le_refl _)
        change 0 ≤ df p.tokens (p.pos+1) s.pos at hf
        rw [ht] at hf
        have hd := df_add ts (Nat.zero_le (p.pos+1)) hw.2.1
        change df ts 0 s.pos = df ts 0 (p.pos+1) + df ts (p.pos+1) s.pos at hd
        omega

lemma flow_sequence_completed {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {p q : ParseState} {fuel : Nat} {v : YamlValue} (ht : p.tokens = ts)
    (hp : p.peek? = some .flowSequenceStart) (hf : flowNesting ts p.pos = 0)
    (h : parseFlowSequence p fuel = .ok (v,q)) : NestedDashes ts p.pos q.pos ∧ EndToken ts q.pos := by
  unfold parseFlowSequence at h
  simp only [bind,Except.bind] at h
  split at h
  · contradiction
  · rename_i k
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      try dsimp only [] at h
      have hw := ParserFloor.parseFlowSequenceLoop_floor (ParserFloor.parseNode_floor_all k) p.advance k #[] (by omega) items s hr
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact flow_wrap_completed (b:=true) hs ht hf hp he hw
      · contradiction

lemma flow_mapping_completed {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {p q : ParseState} {fuel : Nat} {v : YamlValue} (ht : p.tokens = ts)
    (hp : p.peek? = some .flowMappingStart) (hf : flowNesting ts p.pos = 0)
    (h : parseFlowMapping p fuel = .ok (v,q)) : NestedDashes ts p.pos q.pos ∧ EndToken ts q.pos := by
  unfold parseFlowMapping at h
  simp only [bind,Except.bind] at h
  split at h
  · contradiction
  · rename_i k
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      try dsimp only [] at h
      have hw := ParserFloor.parseFlowMappingLoop_floor (ParserFloor.parseNode_floor_all k) p.advance k #[] (by omega) items s hr
      split at h
      · rename_i he
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        exact flow_wrap_completed (b:=false) hs ht hf hp he hw
      · contradiction

end L4YAML.Tests.Guards.ActualClosedSpan
