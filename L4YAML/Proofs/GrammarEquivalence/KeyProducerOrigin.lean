module
public import L4YAML.Proofs.GrammarEquivalence.PendingLineOrigin

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowValueWitness
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.FrozenBlockPrefix
namespace L4YAML.Tests.Guards.KeyProducerOrigin
set_option maxHeartbeats 5000000

/-- Every append-only dispatch preserves the value at each existing index. -/
lemma append_old {a b : Array PT} {L : List YamlToken} (h : toks b = toks a ++ L)
    {j : Nat} (hj : j < a.size) (hb : j < b.size) :
    b[j].val = a[j].val := by
  have eq := congrArg (fun l : List YamlToken => l[j]?) h
  rw [List.getElem?_append_left (by simpa [toks] using hj)] at eq
  simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj,
    Array.getElem?_eq_getElem hb,Option.map_some] at eq
  exact Option.some.inj eq

lemma append_new_not_key {a b : Array PT} {L : List YamlToken} (h : toks b = toks a ++ L)
    (hn : ∀ t ∈ L, t ≠ .key) {j : Nat} (hlo : a.size ≤ j) (hb : j < b.size) :
    b[j].val ≠ .key := by
  intro hv
  have eq := congrArg (fun l : List YamlToken => l[j]?) h
  rw [List.getElem?_append_right (by simpa [toks] using hlo)] at eq
  simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hb,
    Option.map_some,List.length_map,Array.length_toList,hv] at eq
  exact hn _ (List.mem_of_getElem? eq.symm) rfl

lemma structural_append {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some q)) :
    ∃ L, vals q = vals p ++ L ∧ ∀ t ∈ L, t ≠ .key := by
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · obtain ⟨E,hE,hall⟩ := unwindIndents_vals p (-1)
    refine ⟨E++[.documentStart],?_,?_⟩
    · rw [(scanDocumentStart_fields p).1,hE,List.append_assoc]
    · intro t hm
      rcases List.mem_append.mp hm with hm | hm
      · rw [hall t hm]; simp
      · simp at hm; subst t; simp
  · obtain ⟨E,hE,hall⟩ := unwindIndents_vals p (-1)
    refine ⟨E++[.documentEnd],?_,?_⟩
    · rw [(scanDocumentEnd_fields _ _ he).1,hE,List.append_assoc]
    · intro t hm
      rcases List.mem_append.mp hm with hm | hm
      · rw [hall t hm]; simp
      · simp at hm; subst t; simp
  · rcases (scanDirective_fields _ _ hd).1 with he | ⟨t,ht,hdir⟩
    · exact ⟨[],by simpa using he,by simp⟩
    · refine ⟨[t],ht,?_⟩
      intro u hu hu'
      obtain rfl : u = t := by simpa using hu
      rw [hu'] at hdir
      cases hdir

lemma blockEntry_append {p q : ScannerState} (h : scanBlockEntry p = .ok q) :
    ∃ L, vals q = vals p ++ L ∧ ∀ t ∈ L, t ≠ .key := by
  have ht := scanBlockEntry_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushSeq_toks p p.col).2 with he | he
    · exact ⟨[.blockEntry],by simp [vals,toks,ht,ScannerState.emit,he],by simp⟩
    · exact ⟨[.blockSequenceStart,.blockEntry],by simp [vals,toks,ht,ScannerState.emit,he,List.append_assoc],by simp⟩
  · rw [if_neg hf] at ht
    exact ⟨[.blockEntry],by simp [vals,toks,ht,ScannerState.emit],by simp⟩

lemma key_append {p q : ScannerState} (h : scanKey p = .ok q) :
    vals q = vals p ++ [.key] ∨ vals q = vals p ++ [.blockMappingStart,.key] := by
  have ht := scanKey_tokens _ _ h
  by_cases hf : (!p.inFlow) = true
  · rw [if_pos hf] at ht
    rcases (pushMap_toks p p.col).2 with he | he
    · exact .inl (by simp [vals,toks,ht,ScannerState.emit,he])
    · exact .inr (by simp [vals,toks,ht,ScannerState.emit,he,List.append_assoc])
  · rw [if_neg hf] at ht
    exact .inl (by simp [vals,toks,ht,ScannerState.emit])

lemma key_last {p q : ScannerState} (h : scanKey p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) (hk : q.tokens[j].val = .key) :
    j+1 = q.tokens.size := by
  rcases key_append h with he | he
  · have hn := congrArg List.length he
    simp [vals,toks] at hn
    omega
  · have hn := congrArg List.length he
    simp [vals,toks] at hn
    have hcases : j = p.tokens.size ∨ j = p.tokens.size+1 := by omega
    rcases hcases with rfl | e
    · have eq := congrArg (fun l : List YamlToken => l[p.tokens.size]?) he
      rw [List.getElem?_append_right (by simp [vals,toks])] at eq
      simp [vals,toks,Array.getElem?_eq_getElem hj,hk] at eq
    · omega

lemma prepare_no_new_key {p : ScannerState} {j : Nat}
    (hlo : p.tokens.size ≤ j) (hj : j < (scanValuePrepare p).tokens.size) :
    (scanValuePrepare p).tokens[j]!.val ≠ .key := by
  by_cases hk : p.simpleKey.possible = true
  · by_cases hf : p.inFlow = false
    · by_cases hc : (p.simpleKey.pos.col : Int) > p.currentIndent
      · simp [scanValuePrepare,hk,hf,hc] at hj; omega
      · simp [scanValuePrepare,hk,hf,hc] at hj; omega
    · have ht : p.inFlow = true := by simpa using hf
      simp [scanValuePrepare,hk,ht] at hj; omega
  · cases he : p.explicitKeyLine with
    | some _ => simp [scanValuePrepare,hk,he] at hj; omega
    | none =>
      by_cases hf : p.inFlow = false
      · simp [scanValuePrepare,hk,he,hf] at hj ⊢
        rcases (pushMap_toks p p.col).2 with he | he
        · rw [he] at hj; omega
        · rw [he] at hj ⊢
          have e : j = p.tokens.size := by simp at hj; omega
          subst j
          rw [push_getElem!_top]
          simp
      · have ht : p.inFlow = true := by simpa using hf
        simp [scanValuePrepare,hk,he,ht] at hj; omega

lemma value_no_append_key {p q : ScannerState} (h : scanValue p = .ok q)
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size) : q.tokens[j].val ≠ .key := by
  intro hk
  have hk' : q.tokens[j]!.val = .key := by rwa [getElem!_pos q.tokens j hj]
  let r := scanValueClearKey p
  have htok : r.tokens = p.tokens := scanValueClearKey_preserves_tokens p
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h] at hj hk'
  change j < ((scanValuePrepare r).tokens.push _).size at hj
  change ((scanValuePrepare r).tokens.push _)[j]!.val = .key at hk'
  by_cases he : j < (scanValuePrepare r).tokens.size
  · rw [push_getElem!_below _ he] at hk'
    exact prepare_no_new_key (p:=r) (by rwa [htok]) he hk'
  · have ej : j = (scanValuePrepare r).tokens.size := by simp at hj; omega
    rw [ej,push_getElem!_top] at hk'
    cases hk'


lemma cleared_value_old {p q : ScannerState} (h : scanValue p = .ok q)
    (hc : (scanValueClearKey p).simpleKey.possible = false)
    {j : Nat} (hj : j < p.tokens.size) :
    q.tokens[j]? = p.tokens[j]? := by
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h]
  unfold scanValuePrepare
  simp only [hc,Bool.false_eq_true,↓reduceIte]
  split
  · simp [ScannerState.emit,scanValueClearKey_preserves_tokens,Array.getElem?_push_lt hj]
  · split
    · rcases (pushMap_toks (scanValueClearKey p) (scanValueClearKey p).col).2 with he | he
      · simp [ScannerState.emit,he,scanValueClearKey_preserves_tokens,Array.getElem?_push_lt hj]
      · simp only [ScannerState.emit,he,scanValueClearKey_preserves_tokens]
        rw [Array.getElem?_push_lt (by simp; omega)]; simp [Array.getElem_push,hj,Array.getElem?_eq_getElem hj]
    · simp [ScannerState.emit,scanValueClearKey_preserves_tokens,Array.getElem?_push_lt hj]

lemma appended_key_producer {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hk : q.tokens[j].val = .key) :
    scanKey (adOf p) = .ok q ∧ c = '?' ∧ j+1 = q.tokens.size := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hlo' : (adOf p).tokens.size ≤ j := by rwa [hadt]
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · obtain ⟨L,he,hn⟩ := structural_append hstr
    exact (append_new_not_key he hn hlo hj hk).elim
  · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
    have hn : ∀ u ∈ [t], u ≠ .key := by
      intro u hu he
      obtain rfl : u = t := by simpa using hu
      rw [he] at hm
      simp [L4YAML.Proofs.FlowReplay.isBracket] at hm
    exact (append_new_not_key ht hn hlo' hj hk).elim
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,he⟩ | ⟨hc,he⟩ | ⟨_,he⟩
    · obtain ⟨L,he',hn⟩ := blockEntry_append he
      exact (append_new_not_key he' hn hlo' hj hk).elim
    · exact ⟨he,hc,key_last he hlo' hj hk⟩
    · exact (value_no_append_key he hlo' hj hk).elim
  · obtain ⟨t,ht,hplain⟩ := L4YAML.Proofs.FlowReplay.dispatchContent_pushPlain (adOf p) c q hcontent
    have hn : ∀ u ∈ [t], u ≠ .key := by
      intro u hu he
      obtain rfl : u = t := by simpa using hu
      rw [he] at hplain
      cases hplain
    exact (append_new_not_key ht hn hlo' hj hk).elim

lemma rewritten_key_producer {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    {j : Nat} (hj : j < q.tokens.size) (hp : j < p.tokens.size)
    (hph : p.tokens[j].val = .placeholder) (hk : q.tokens[j].val = .key) :
    scanValue (adOf p) = .ok q ∧ c = ':' ∧
      (scanValueClearKey (adOf p)).simpleKey.possible = true := by
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hp' : j < (adOf p).tokens.size := by rwa [hadt]
  have hph' : (adOf p).tokens[j].val = .placeholder := by
    have he : (adOf p).tokens[j]!.val = .placeholder := by
      rw [hadt,getElem!_pos p.tokens j hp,hph]
    rwa [getElem!_pos (adOf p).tokens j hp'] at he
  have nope {L : List YamlToken} (he : vals q = vals (adOf p) ++ L) : False := by
    have heq := append_old he hp' hj
    rw [hk,hph'] at heq; cases heq
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · obtain ⟨L,he,_⟩ := structural_append hstr
    have heq := append_old he hp hj; rw [hk,hph] at heq; cases heq
  · obtain ⟨t,ht,_⟩ := flow_push_mark hflow
    exact (nope ht).elim
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,he⟩ | ⟨_,he⟩ | ⟨hc,he⟩
    · obtain ⟨L,he',_⟩ := blockEntry_append he
      exact (nope he').elim
    · rcases key_append he with he' | he' <;> exact (nope he').elim
    · refine ⟨he,hc,?_⟩
      cases hposs : (scanValueClearKey (adOf p)).simpleKey.possible with
      | true => rfl
      | false =>
        have ee := cleared_value_old he hposs hp'
        rw [Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem hp'] at ee
        have e := congrArg Positioned.val (Option.some.inj ee)
        rw [hk,hph'] at e; cases e
  · obtain ⟨t,ht,_⟩ := L4YAML.Proofs.FlowReplay.dispatchContent_pushPlain (adOf p) c q hcontent
    exact (nope ht).elim


lemma explicit_token {p q : ScannerState} (h : scanKey p = .ok q) :
    q.tokens.back? = some ⟨p.currentPos,.key,p.currentPos⟩ := by
  rw [scanKey_tokens _ _ h]
  change ((if !p.inFlow then pushMappingIndent p p.col else p).tokens.push _).back? = _
  split
  · simp only [Array.back?_push,Option.some.injEq]
    rw [(pushMap_toks p p.col).1]
  · simp [Array.back?_push]

def KeyProduced (input : String) (end_ : ScannerState) (j : Nat) (v : PT) : Prop :=
  ∃ s p q c, ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
    scanNextToken_preprocess s = .ok (some (p,c)) ∧ q.tokens[j]? = some v ∧ Tail q end_ ∧
    ((c = '?' ∧ scanKey (adOf p) = .ok q ∧ j+1 = q.tokens.size ∧ v.pos = p.currentPos) ∨
     (c = ':' ∧ scanValue (adOf p) = .ok q ∧
      (scanValueClearKey (adOf p)).simpleKey.possible = true ∧
      j = p.simpleKey.tokenIndex+1 ∧ v.pos = p.simpleKey.pos))

def KeyOrigins (input : String) (s : ScannerState) : Prop :=
  ∀ j v, s.tokens[j]? = some v → v.val = .key → KeyProduced input s j v

lemma key_origins_seed (input : String) : KeyOrigins input (scanSeed input) := by
  intro j v hv ht
  have he : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
    unfold scanSeed; split
    · exact consumeBOM_preserves_tokens _
    · rfl
  rw [he] at hv
  have hj : j < ((ScannerState.mk' input).emit .streamStart).tokens.size := by
    by_cases h : j < ((ScannerState.mk' input).emit .streamStart).tokens.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega : ((ScannerState.mk' input).emit .streamStart).tokens.size ≤ j)] at hv
      cases hv
  have e : j = 0 := by simp [ScannerState.emit,ScannerState.mk'] at hj; omega
  subst j
  simp [ScannerState.emit,ScannerState.mk'] at hv
  subst v; cases ht

lemma key_origins_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (hs : KeyOrigins input s) (step : scanNextToken s = .ok (some q)) :
    KeyOrigins input q := by
  intro j v hv ht
  have hj : j < q.tokens.size := by
    by_cases h : j < q.tokens.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega : q.tokens.size ≤ j)] at hv; cases hv
  have hkey : q.tokens[j].val = .key := by
    have hve := hv
    rw [Array.getElem?_eq_getElem hj] at hve
    rw [Option.some.inj hve,ht]
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
  by_cases hold : j < p.tokens.size
  · rcases hD.old j hold with he | ⟨hposs,t,he,htv⟩
    · have hprev : p.tokens[j]? = some v := he.symm.trans hv
      by_cases hjold : j < s.tokens.size
      · have hvold := (hP.old j hjold).symm.trans hprev
        obtain ⟨s0,p0,q0,c0,hr,hstep,hprep,hv0,htail,hcase⟩ := hs j v hvold ht
        exact ⟨s0,p0,q0,c0,hr,hstep,hprep,hv0,.step htail step,hcase⟩
      · obtain ⟨t,hget,hval,_⟩ := hP.mid (by omega) hold
        have hve := Option.some.inj (hget.symm.trans hprev)
        rw [←hve] at ht
        rcases hval with he | he <;> rw [he] at ht <;> cases ht
    · have hve := Option.some.inj (hv.symm.trans he)
      have hph : p.tokens[j].val = .placeholder := by
        obtain ⟨_,_,hak⟩ := fn_inv_of_prefix path
        have hka := preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hak
        rcases htv with ⟨_,hj'⟩ | ⟨_,hj',_,_⟩
        · subst j; exact (hka.1 hposs).2.2.2 (by omega)
        · subst j; exact (hka.1 hposs).2.2.1 (by omega)
      rcases htv with ⟨rfl,hidx⟩ | ⟨rfl,hidx,_,_⟩
      · obtain ⟨hscan,hc,hk⟩ := rewritten_key_producer hpre step hj hold hph hkey
        exact ⟨s,p,q,c,path,step,hpre,hv,.refl,.inr ⟨hc,hscan,hk,hidx,by rw [hve]⟩⟩
      · rw [hve] at ht; cases ht
  · obtain ⟨hscan,hc,hend⟩ := appended_key_producer hpre step (by omega) hj hkey
    have hw := explicit_token hscan
    rw [Array.back?_eq_getElem?,show q.tokens.size-1=j by omega] at hw
    have hve := Option.some.inj (hv.symm.trans hw)
    have hadpos : (adOf p).currentPos = p.currentPos := by unfold adOf; split <;> rfl
    exact ⟨s,p,q,c,path,step,hpre,hv,.refl,.inl ⟨hc,hscan,hend,by rw [hve]; exact hadpos⟩⟩

lemma key_origins_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    KeyOrigins input s := by
  induction path with
  | seed => exact key_origins_seed input
  | step p h ih => exact key_origins_step p ih h


/-- The actual producer of a depth-zero key was itself outside flow.
For retroactive writes this follows from the saved-key depth invariant,
not from the current cursor's depth after the write. -/
lemma block_key_origin {input : String} {end_ : ScannerState}
    (path : ScanPrefix input end_) {j : Nat} {v : PT}
    (hv : end_.tokens[j]? = some v) (ht : v.val = .key)
    (hz : flowNesting end_.tokens j = 0) :
    ∃ s p q c, ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
      scanNextToken_preprocess s = .ok (some (p,c)) ∧ q.tokens[j]? = some v ∧ Tail q end_ ∧
      p.inFlow = false ∧
      ((c = '?' ∧ scanKey (adOf p) = .ok q ∧ j+1 = q.tokens.size ∧ v.pos = p.currentPos) ∨
       (c = ':' ∧ scanValue (adOf p) = .ok q ∧
        (scanValueClearKey (adOf p)).simpleKey.possible = true ∧
        j = p.simpleKey.tokenIndex+1 ∧ v.pos = p.simpleKey.pos)) := by
  obtain ⟨s,p,q,c,hpath,hstep,hpre,hqv,htail,hcase⟩ := key_origins_of_prefix path j v hv ht
  have hqpath : ScanPrefix input q := .step hpath hstep
  have hj : j < q.tokens.size := by
    by_cases h : j < q.tokens.size
    · exact h
    · rw [Array.getElem?_eq_none (by omega : q.tokens.size ≤ j)] at hqv
      cases hqv
  have hqz := depth_kept (tail_depth hqpath htail).2 j (by omega)
  rw [hz] at hqz
  have hqkey : q.tokens[j].val = .key := by
    rw [Array.getElem?_eq_getElem hj] at hqv
    rw [Option.some.inj hqv,ht]
  have hadlev : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  refine ⟨s,p,q,c,hpath,hstep,hpre,hqv,htail,?_,hcase⟩
  rcases hcase with ⟨_,hscan,hjlast,_⟩ | ⟨_,hscan,hposs,hidx,_⟩
  · have hfn := (fn_inv_of_prefix hqpath).2.1
    have hstepDepth := L4YAML.Proofs.ParserWellBehaved.flowNesting_non_flow_step q.tokens j hj
      (by rw [hqkey]; decide) (by rw [hqkey]; decide) (by rw [hqkey]; decide) (by rw [hqkey]; decide)
    have hlev : q.flowLevel = 0 := by rw [←hfn,←hjlast,hstepDepth,←hqz]
    have he := scanKey_preserves_flowLevel _ _ hscan
    unfold ScannerState.inFlow
    rw [←hadlev,←he,hlev]; rfl
  · by_cases hf : p.inFlow = false
    · exact hf
    · have hf' : p.inFlow = true := by simpa using hf
      have hkey := scanValueClearKey_keeps (adOf p) hposs
      have hadkey : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
      have hposs' : p.simpleKey.possible = true := by rwa [hkey,hadkey] at hposs
      obtain ⟨p',c',n,he,hP,hD⟩ := actual_halves hpath hstep
      rw [hpre] at he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
      have hready := pre_frame hpath hP hpre (frame_of_prefix hpath)
      have hquiet := hready.simple hf' hposs'
      have hdepth := hquiet.2.1
      obtain ⟨_,_,hak⟩ := fn_inv_of_prefix hpath
      have hk := preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hak
      have hbounds := (hk.1 hposs').2.1
      have hph := (hk.1 hposs').2.2.1 (by omega)
      have hne := L4YAML.Proofs.ParserWellBehaved.flowNesting_non_flow_step p.tokens p.simpleKey.tokenIndex
        (by omega) (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide) (by rw [hph]; decide)
      have he := depth_kept (disp_depth hD hk) j (by omega)
      rw [hidx,hne,hdepth] at he
      rw [hidx] at hqz
      have : 0 < p.flowLevel := by simpa [ScannerState.inFlow] using hf'
      omega

end L4YAML.Tests.Guards.KeyProducerOrigin
