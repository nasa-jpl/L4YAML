module
public import L4YAML.Proofs.GrammarEquivalence.FlowValueWitness

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.FlowFollowTransport
namespace L4YAML.Tests.Guards.BlockOpeningFollower
set_option maxHeartbeats 4000000

def IsStart (t : YamlToken) : Prop := t = .blockSequenceStart ∨ t = .blockMappingStart
def Valid (t u : YamlToken) : Prop :=
  (t = .blockSequenceStart ∧ u = .blockEntry) ∨
  (t = .blockMappingStart ∧ (u = .key ∨ u = .value))

/-- Each block opener has its first entry marker immediately after it.
A placeholder may not be that follower. -/
def First (a : Array PT) : Prop :=
  ∀ i (hi : i < a.size), IsStart a[i].val →
    ∃ hj : i+1 < a.size, Valid a[i].val a[i+1].val

lemma valid_notph {t u : YamlToken} (h : Valid t u) : u ≠ .placeholder := by
  rcases h with ⟨_,rfl⟩ | ⟨_,rfl | rfl⟩ <;> simp

lemma notph_kept {a b : Array PT} (h : SlotTransport a b) {i : Nat} (hi : i < a.size)
    (hn : a[i].val ≠ .placeholder) : (b[i]'(by obtain ⟨h,_⟩ := h; omega)).val = a[i].val := by
  rcases h.2 i hi with e | ⟨hp,_⟩
  · exact e
  · exact (hn hp).elim

lemma First.transport {a b : Array PT} (h : SlotTransport a b) (ha : First a)
    (hnew : ∀ i (hi : i < b.size), IsStart b[i].val →
      (i ≥ a.size ∨ ∃ ha : i < a.size, a[i].val = .placeholder) →
      ∃ hj : i+1 < b.size, Valid b[i].val b[i+1].val) : First b := by
  intro i hi hs
  obtain ⟨hm,ht⟩ := h
  by_cases ho : i < a.size
  · rcases ht i ho with e | ⟨hp,_⟩
    · have hsa : IsStart a[i].val := e ▸ hs
      obtain ⟨hj,hv⟩ := ha i ho hsa
      have hkeep := notph_kept ⟨hm,ht⟩ hj (valid_notph hv)
      refine ⟨by omega,?_⟩
      rw [e,hkeep]
      exact hv
    · exact hnew i hi hs (.inr ⟨ho,hp⟩)
  · exact hnew i hi hs (.inl (by omega))

lemma First.no_start {a b : Array PT} (h : SlotTransport a b) (ha : First a)
    (hnew : ∀ i (hi : i < b.size), (i ≥ a.size ∨ ∃ ha : i < a.size, a[i].val = .placeholder) →
      ¬ IsStart b[i].val) : First b :=
  ha.transport h fun i hi hs hc => (hnew i hi hc hs).elim

lemma First.pre {s p : ScannerState} {n : Nat} (h : Pre s p n) (ha : First s.tokens) :
    First p.tokens := by
  apply First.no_start (pre_slots h) ha
  intro i hi hc hs
  rcases hc with hge | ⟨ha,hph⟩
  · obtain ⟨t,ht,hv,_⟩ := h.mid hge hi
    rw [Array.getElem?_eq_getElem hi] at ht
    rw [Option.some.inj ht] at hs
    rcases hv with hv | hv <;> rw [hv] at hs <;> simp [IsStart] at hs
  · have he := h.old i ha
    rw [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem ha] at he
    rw [Option.some.inj he,hph] at hs
    simp [IsStart] at hs

lemma First.push {a : Array PT} {t : PT} (h : First a) (hn : ¬ IsStart t.val) :
    First (a.push t) := by
  apply First.no_start (a:=a) (by
    refine ⟨by simp,?_⟩; intro i hi; left; simp [Array.getElem_push,hi]) h
  intro i hi hc hs
  rcases hc with hge | ⟨ha,hph⟩
  · have : i = a.size := by simp at hi; omega
    subst i
    simp [Array.getElem_push] at hs
    exact hn hs
  · simp [Array.getElem_push,ha,hph,IsStart] at hs

lemma First.push_pair {a : Array PT} {t u : PT} (h : First a) (hv : Valid t.val u.val) :
    First ((a.push t).push u) := by
  apply First.transport (a:=a) (by
    refine ⟨by simp; omega,?_⟩; intro i hi; left; simp [Array.getElem_push,hi,show i < a.size+1 by omega]) h
  intro i hi hs hc
  rcases hc with hge | ⟨ha,hph⟩
  · have hcases : i = a.size ∨ i = a.size+1 := by simp at hi; omega
    rcases hcases with rfl | rfl
    · refine ⟨by simp,?_⟩
      simp [Array.getElem_push,hv]
    · have he : ((a.push t).push u)[a.size+1].val = u.val := by
        rw [Array.getElem_push]
        split
        · rename_i hlt; simp only [Array.size_push] at hlt; omega
        · rfl
      rw [he] at hs
      rcases hv with ⟨_,hv⟩ | ⟨_,hv | hv⟩ <;> rw [hv] at hs <;> simp [IsStart] at hs
  · simp [Array.getElem_push,ha,hph,IsStart,show i < a.size+1 by omega] at hs

lemma First.set_key {a : Array PT} {i : Nat} {t : PT} (hi : i < a.size)
    (hp : a[i].val = .placeholder) (ht : t.val = .key) (h : First a) :
    First (a.setIfInBounds i t) := by
  have hs : SlotTransport a (a.setIfInBounds i t) := by
    refine ⟨by simp,?_⟩
    intro j hj
    rw [Array.getElem_setIfInBounds hj]
    by_cases he : i = j
    · subst j
      simp [hp,ht]
    · simp [he]
  apply First.no_start hs h
  intro j hj hc hs'
  have hja : j < a.size := by simpa using hj
  rw [Array.getElem_setIfInBounds hja] at hs'
  rcases hc with hge | ⟨_,hph⟩
  · omega
  · by_cases he : i = j <;> simp [he,ht,hph,IsStart] at hs'

lemma First.set_pair {a : Array PT} {i : Nat} {t u : PT} (hi : i+1 < a.size)
    (hp : (a[i]'(by omega)).val = .placeholder) (hp' : a[i+1].val = .placeholder)
    (ht : t.val = .blockMappingStart) (hu : u.val = .key) (h : First a) :
    First ((a.setIfInBounds i t).setIfInBounds (i+1) u) := by
  have hs : SlotTransport a ((a.setIfInBounds i t).setIfInBounds (i+1) u) := by
    refine ⟨by simp,?_⟩
    intro j hj
    rw [Array.getElem_setIfInBounds (by simpa using hj : j < (a.setIfInBounds i t).size)]
    by_cases he : i+1 = j
    · subst j
      simp [hu,hp']
    · simp only [if_neg he]
      rw [Array.getElem_setIfInBounds hj]
      by_cases he' : i = j
      · subst j; simp [ht,hp]
      · simp [he']
  apply First.transport hs h
  intro j hj hs' hc
  have hja : j < a.size := by simpa using hj
  rcases hc with hge | ⟨_,hph⟩
  · omega
  · by_cases he : i+1 = j
    · have hv : ((a.setIfInBounds i t).setIfInBounds (i+1) u)[j].val = .key := by
        rw [Array.getElem_setIfInBounds (by simpa using hja : j < (a.setIfInBounds i t).size)]
        simp [he,hu]
      rw [hv] at hs'; simp [IsStart] at hs'
    · by_cases he' : i = j
      · subst j
        refine ⟨by simpa using hi,?_⟩
        rw [Array.getElem_setIfInBounds (by simpa using hja : i < (a.setIfInBounds i t).size)]
        simp only [if_neg (by omega : i+1 ≠ i),Array.getElem_setIfInBounds (by omega : i < a.size),if_pos rfl]
        rw [Array.getElem_setIfInBounds (by simpa using hi : i+1 < (a.setIfInBounds i t).size)]
        simp [Valid,ht,hu]
      · rw [Array.getElem_setIfInBounds (by simpa using hja : j < (a.setIfInBounds i t).size),
          if_neg he,Array.getElem_setIfInBounds hja,if_neg he',hph] at hs'
        simp [IsStart] at hs'

open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.FlowValueWitness

lemma blockEntry_first {p q : ScannerState} (h : scanBlockEntry p = .ok q)
    (hp : First p.tokens) : First q.tokens := by
  rw [scanBlockEntry_tokens _ _ h]
  change First ((if !p.inFlow then pushSequenceIndent p p.col else p).tokens.push _)
  split
  · rcases (pushSeq_toks p p.col).2 with he | he
    · rw [he]; exact hp.push (by simp [IsStart])
    · rw [he]; exact hp.push_pair (by left; exact ⟨rfl,rfl⟩)
  · exact hp.push (by simp [IsStart])

lemma key_first {p q : ScannerState} (h : scanKey p = .ok q)
    (hp : First p.tokens) : First q.tokens := by
  rw [scanKey_tokens _ _ h]
  change First ((if !p.inFlow then pushMappingIndent p p.col else p).tokens.push _)
  split
  · rcases (pushMap_toks p p.col).2 with he | he
    · rw [he]; exact hp.push (by simp [IsStart])
    · rw [he]; exact hp.push_pair (by right; exact ⟨rfl,.inl rfl⟩)
  · exact hp.push (by simp [IsStart])

lemma value_first {p q : ScannerState} (h : scanValue p = .ok q)
    (ha : AllKeysPlaceholderInv p) (hp : First p.tokens) : First q.tokens := by
  obtain ⟨t, ht, hv⟩ := scanValue_tokens _ _ h
  have he : q.tokens = (scanValuePrepare (scanValueClearKey p)).tokens.push t := by
    apply Array.toList_inj.mp; simpa using ht
  rw [he]
  let k := scanValueClearKey p
  have hkt : k.tokens = p.tokens := scanValueClearKey_preserves_tokens p
  have hk (hposs : k.simpleKey.possible = true) : SimpleKeyPlaceholderInv k := by
    have he : k.simpleKey = p.simpleKey := scanValueClearKey_keeps p hposs
    intro hh
    have hp' : p.simpleKey.possible = true := he ▸ hh
    rw [he,hkt]
    exact ha.1 hp'
  change First ((scanValuePrepare k).tokens.push t)
  unfold scanValuePrepare
  split
  · rename_i hposs
    have hh := hk hposs hposs
    have hph0 := hh.2.2.1 (by have := hh.2.1; omega)
    have hph1 := hh.2.2.2 hh.2.1
    split
    · split
      · apply First.push
        · exact First.set_pair hh.2.1 hph0 hph1 rfl rfl (hkt ▸ hp)
        · simp [IsStart,hv]
      · apply First.push
        · exact First.set_key hh.2.1 hph1 rfl (hkt ▸ hp)
        · simp [IsStart,hv]
    · apply First.push
      · exact First.set_key hh.2.1 hph1 rfl (hkt ▸ hp)
      · simp [IsStart,hv]
  · split
    · exact First.push (hkt ▸ hp) (by simp [IsStart,hv])
    · split
      · rcases (pushMap_toks k k.col).2 with he | he
        · rw [he,hkt]; exact hp.push (by simp [IsStart,hv])
        · rw [he,hkt]; exact hp.push_pair (by right; exact ⟨rfl,.inr hv⟩)
      · exact First.push (hkt ▸ hp) (by simp [IsStart,hv])


lemma First.append_values {a b : Array PT} {L : List YamlToken}
    (he : toks b = toks a ++ L) (hn : ∀ t ∈ L, ¬ IsStart t) (h : First a) : First b := by
  have hsz : b.size = a.size + L.length := by
    have hh := congrArg List.length he
    simpa [toks] using hh
  have hold : ∀ i (hi : i < a.size), (b[i]'(by omega)).val = a[i].val := by
    intro i hi
    have e := congrArg (fun l : List YamlToken => l[i]?) he
    rw [List.getElem?_append_left (by simpa [toks] using hi)] at e
    simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hi,
      Array.getElem?_eq_getElem (by omega : i < b.size),Option.map_some] at e
    exact Option.some.inj e
  apply First.no_start (⟨by omega,fun i hi => .inl (hold i hi)⟩ : SlotTransport a b) h
  intro i hi hc hs
  rcases hc with hge | ⟨hia,hph⟩
  · have eq := congrArg (fun l : List YamlToken => l[i]?) he
    rw [List.getElem?_append_right (by simpa [toks] using hge)] at eq
    simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hi,
      Option.map_some,List.length_map,Array.length_toList] at eq
    exact hn _ (List.mem_of_getElem? eq.symm) hs
  · rw [hold i hia,hph] at hs
    simp [IsStart] at hs

lemma First.append_tokens {a b : Array PT} {L : List PT}
    (he : b.toList = a.toList ++ L) (hn : ∀ t ∈ L, ¬ IsStart t.val) (h : First a) :
    First b := by
  apply First.append_values (L := L.map Positioned.val) (by simp [toks,he]) ?_ h
  intro t hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
  exact hn u hu

lemma dispatch_content_first {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent p c = .ok q) (hp : First p.tokens) :
    First q.tokens := by
  obtain ⟨t,he,hplain⟩ := L4YAML.Proofs.FlowReplay.dispatchContent_pushPlain p c q h
  apply First.append_values he ?_ hp
  intro u hu
  have : u = t := by simpa using hu
  subst u
  intro hs
  rcases hs with hs | hs <;> rw [hs] at hplain <;> cases hplain

lemma dispatch_flow_first {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some q)) (hp : First p.tokens) :
    First q.tokens := by
  obtain ⟨t,he,ht⟩ := L4YAML.Tests.Guards.FlowPropertyTransport.flow_push_mark h
  apply First.append_values he ?_ hp
  intro u hu
  have : u = t := by simpa using hu
  subst u
  intro hs
  rcases hs with hs | hs <;> rw [hs] at ht <;> simp [L4YAML.Proofs.FlowReplay.isBracket] at ht

lemma dispatch_block_first {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchBlockIndicators p c = .ok (some q))
    (hk : AllKeysPlaceholderInv p) (hp : First p.tokens) : First q.tokens := by
  rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim h with ⟨_,e⟩ | ⟨_,e⟩ | ⟨_,e⟩
  · exact blockEntry_first e hp
  · exact key_first e hp
  · exact value_first e hk hp


lemma unwind_first (p : ScannerState) (h : First p.tokens) : First (unwindIndents p (-1)).tokens := by
  obtain ⟨E,he,hE⟩ := unwind_toks p (-1)
  apply First.append_tokens he ?_ h
  intro t ht
  rw [(hE t ht).1]; simp [IsStart]

lemma dispatch_structural_first {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some q))
    (hp : First p.tokens) : First q.tokens := by
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · unfold scanDocumentStart
    simp only [advanceN_preserves_tokens]
    exact (unwind_first p hp).push (by simp [IsStart])
  · rw [scanDocumentEnd_tokens_eq _ _ he]
    exact (unwind_first p hp).push (by simp [IsStart])
  · rcases scanDirective_toks hd with he | ⟨t,he,_,hv⟩
    · rwa [he]
    · rw [he]
      exact hp.push (by intro h; exact h.elim hv.2.1 hv.2.2)

lemma first_step {input : String} {s q : ScannerState}
    (path : ScanPrefix input s) (hs : First s.tokens)
    (h : scanNextToken s = .ok (some q)) : First q.tokens := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨_,_,hak⟩ := fn_inv_of_prefix path
  have hp := hs.pre hP
  have hkaP := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have had : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hk : AllKeysPlaceholderInv (adOf p) := by
    unfold adOf; split <;> exact hkaP
  rcases harm with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · exact dispatch_structural_first hstruct hp
  · exact dispatch_flow_first hflow (had ▸ hp)
  · exact dispatch_block_first hblock hk (had ▸ hp)
  · exact dispatch_content_first hcontent (had ▸ hp)

lemma first_seed (input : String) : First (scanSeed input).tokens := by
  have hs : First ((ScannerState.mk' input).emit .streamStart).tokens := by
    intro i hi h
    have he : i = 0 := by simp [ScannerState.emit,ScannerState.mk'] at hi; omega
    subst i
    simp [ScannerState.emit,ScannerState.mk',IsStart] at h
  unfold scanSeed
  split
  · rw [consumeBOM_preserves_tokens]
    exact hs
  · exact hs

lemma first_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    First s.tokens := by
  induction path with
  | seed => exact first_seed input
  | step prev h ih => exact first_step prev ih h

lemma first_raw {input : String} {ts : Array PT} (h : scan input = .ok ts) : First ts := by
  change scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok ts at h
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) h
  apply First.append_tokens he ?_ (first_of_prefix path)
  intro t ht
  rcases hE t ht with he | he <;> rw [he] <;> simp [IsStart]

open L4YAML.Tests.Guards.FlowPropertyTransport
lemma first_filter {a : Array PT} (h : First a) : First (a.filter keep) := by
  intro i hi hs
  obtain ⟨j,hj,he,hkeep,hcount,_⟩ := filter_site a i hi
  rw [getElem!_pos (a.filter keep) i hi,getElem!_pos a j hj] at he
  rw [he] at hs
  obtain ⟨hn,hv⟩ := h j hj hs
  have hkeepN : keep a[j+1] = true := by simp [keep,valid_notph hv]
  obtain ⟨hm,hval⟩ := array_filter_getElem_correspondence a keep (j+1) hn hkeepN
  have hkeep' : keep a.toList[j] = true := by rw [getElem!_pos a j hj] at hkeep; exact hkeep
  have hc := count_succ_true a.toList keep j (by simpa using hj) hkeep'
  change countBefore a.toList keep (j+1) < (a.filter keep).size at hm
  change (a.filter keep)[countBefore a.toList keep (j+1)] = a[j+1] at hval
  have hh : countBefore a.toList keep (j+1) = i+1 := by omega
  refine ⟨by omega,?_⟩
  rw [he]
  have hf : (a.filter keep)[i+1].val = a[j+1].val := by
    exact congrArg Positioned.val (by simpa only [←hh] using hval)
  rw [hf]
  exact hv

lemma first_filtered {input : String} {ts : Array PT} (h : scanFiltered input = .ok ts) : First ts := by
  unfold scanFiltered at h
  split at h
  · rename_i raw hr
    cases h
    exact first_filter (first_raw hr)
  · cases h


open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.ParserFloor
/-- Read the scanner fact at the actual parser cursor. There is no need
to infer the next entry from bounded replay or an idealized parser. -/
lemma seq_next {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (p : ParseState) (ht : p.tokens = ts) (hp : p.peek? = some .blockSequenceStart) :
    p.advance.peek? = some .blockEntry := by
  have hi := pos_lt_of_peek hp
  have hi' : p.pos < ts.size := by rwa [←ht]
  have hv : ts[p.pos].val = .blockSequenceStart := by
    simpa [←ht] using peek_val hp
  obtain ⟨hn,hv'⟩ := first_filtered hs p.pos hi' (.inl hv)
  have he : ts[p.pos+1].val = .blockEntry := by
    rcases hv' with ⟨_,he⟩ | ⟨he,_⟩
    · exact he
    · rw [hv] at he; cases he
  rw [peek_eq_tok]
  change tok p.tokens (p.pos+1) = some .blockEntry
  rw [ht]
  change ts[p.pos+1]?.map Positioned.val = _
  simp [Array.getElem?_eq_getElem hn,he]

lemma map_next {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    (p : ParseState) (ht : p.tokens = ts) (hp : p.peek? = some .blockMappingStart) :
    p.advance.peek? = some .key ∨ p.advance.peek? = some .value := by
  have hi := pos_lt_of_peek hp
  have hi' : p.pos < ts.size := by rwa [←ht]
  have hv : ts[p.pos].val = .blockMappingStart := by
    simpa [←ht] using peek_val hp
  obtain ⟨hn,hv'⟩ := first_filtered hs p.pos hi' (.inr hv)
  have he : ts[p.pos+1].val = .key ∨ ts[p.pos+1].val = .value := by
    rcases hv' with ⟨he,_⟩ | ⟨_,he⟩
    · rw [hv] at he; cases he
    · exact he
  have eq : p.advance.peek? = some ts[p.pos+1].val := by
    rw [peek_eq_tok]
    change tok p.tokens (p.pos+1) = _
    rw [ht]
    change ts[p.pos+1]?.map Positioned.val = _
    simp [Array.getElem?_eq_getElem hn]
  rw [eq]
  exact he.imp (congrArg some) (congrArg some)

end L4YAML.Tests.Guards.BlockOpeningFollower
