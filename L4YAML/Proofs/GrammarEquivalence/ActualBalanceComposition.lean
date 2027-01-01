module
public import L4YAML.Proofs.GrammarEquivalence.ActualIndentlessReceipt
public import L4YAML.Proofs.GrammarEquivalence.RootAtomicParser

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.RootAtomicParser
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.RootIndicatorExclusion
open L4YAML.Tests.Guards.RootDepthBasis
open L4YAML.Tests.Guards.ActualAtomFollower
open L4YAML.Tests.Guards.ActualUnwindFollower
open L4YAML.Tests.Guards.ActualBlockOwner
open L4YAML.Tests.Guards.BlockOwnerSpan
open L4YAML.Tests.Guards.FrozenKeyPrefix
open L4YAML.Tests.Guards.FuelClosure
open L4YAML.Tests.Guards.BlockLoopStops
open L4YAML.Tests.Guards.BlockOpeningFollower
namespace L4YAML.Tests.Guards.ActualBalanceComposition
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- Successful parses preserve an enclosing owner exactly when their
block balance returns to its original level. -/
lemma owner_of_balanced_span {ts : Array PT} {p q : ParseState}
    (ht : p.tokens = ts) (hq : q.pos ≤ ts.size)
    (hspan : BlockParserFloor.Span p q)
    (hbal : df ts 0 q.pos = df ts 0 p.pos) : R ts q.pos = R ts p.pos := by
  have hf : ∀ i, p.pos ≤ i → i ≤ q.pos → 0 ≤ df ts p.pos i := by
    intro i hi hj; simpa [←ht] using hspan.2.2 i hi hj
  obtain ⟨extra,hR,hle⟩ := preserves_owner hspan.2.1 hq hf
  have hd := df_add ts (Nat.zero_le p.pos) hspan.2.1
  rw [hbal] at hd
  have hz : extra.length = 0 := by omega
  rw [List.length_eq_zero_iff] at hz
  simp [hR,hz]

lemma key_owner_at_cut {input : String} {ts : Array PT} {i : Nat}
    (hs : scanFiltered input = .ok ts) (hi : i < ts.size)
    (hk : ts[i].val = .key) (hf : flowNesting ts i = 0) :
    (R ts i).getLast? = some ((ts[i].pos.col : Int),false) := by
  have ho := filtered_key_owner hs hi hk hf
  change (R ts (i+1)).getLast? = _ at ho
  rwa [R_succ hi,act,hk] at ho

lemma positive_owner_depth {input : String} {ts : Array PT} {i : Nat} {c : Int} {b : Bool}
    (hs : scanFiltered input = .ok ts) (hi : i ≤ ts.size)
    (ho : (R ts i).getLast? = some (c,b)) : 0 < df ts 0 i := by
  have hn : R ts i ≠ [] := by intro he; simp [he] at ho
  have hlen := replay_prefix_len hs i hi
  change ((R ts i).length : Int) = df ts 0 i at hlen
  have hpos : 0 < (R ts i).length := by cases hR : R ts i <;> simp_all
  omega

/-- A delimiter which is reached at the active sequence frame cannot
belong to a mapping or terminate a document. -/
lemma sequence_delimiter {input : String} {ts : Array PT} {i : Nat} {c : Int}
    (hs : scanFiltered input = .ok ts) (hf : flowNesting ts i = 0)
    (ho : (R ts i).getLast? = some (c,true)) (hd : AtomDelimiter (tok ts i)) :
    tok ts i = some .blockEntry ∨ tok ts i = some .blockEnd := by
  rcases hd with he | he | he | he | he | he | he
  · exact .inr he
  · have hi := tok_lt he
    have hv : ts[i].val = .key := by simpa [tok,Array.getElem?_eq_getElem hi] using he
    have hm := key_owner_at_cut hs hi hv hf
    rw [ho] at hm; cases hm
  · have hi := tok_lt he
    have hv : ts[i].val = .value := by simpa [tok,Array.getElem?_eq_getElem hi] using he
    obtain ⟨col,hm⟩ := filtered_value_owner hs hi hv hf
    rw [ho] at hm; cases hm
  · exact .inl he
  all_goals
    have hi := tok_lt he
    have hpos := positive_owner_depth hs (by omega) ho
    have hz := boundary_block_zero hs (i:=i) (by rw [he]; rfl)
    omega

/-- A completed flow collection, at any block depth, has zero block
balance and a genuine next block delimiter. -/
lemma flow_wrap_balance {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p r : ParseState} {b : Bool}
    (ht : p.tokens = ts)
    (hp : p.peek? = some (if b then .flowSequenceStart else .flowMappingStart))
    (hr : r.peek? = some (if b then .flowSequenceEnd else .flowMappingEnd))
    (hw : ParserFloor.Span p.advance r) (hflow : flowNesting ts p.pos = 0) :
    df ts 0 r.advance.pos = df ts 0 p.pos ∧ flowNesting ts r.advance.pos = 0 ∧
      AtomDelimiter (tok ts r.advance.pos) := by
  have hrt : r.tokens = ts := hw.1.trans ht
  have hpi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hri : r.pos < ts.size := by rw [←hrt]; exact pos_lt_of_peek hr
  have hspan := ParserFloor.Span.wrap hp hr hw
  have hpos : p.pos ≤ r.pos+1 := hspan.2.1
  have hpval : ts[p.pos].val = (if b then .flowSequenceStart else .flowMappingStart) := by
    simpa [←ht] using ParserFloor.peek_val hp
  have hrval : ts[r.pos].val = (if b then .flowSequenceEnd else .flowMappingEnd) := by
    simpa [←hrt] using ParserFloor.peek_val hr
  have hflow1 : flowNesting ts (p.pos+1) = 1 := by
    have he := TypedDepthBridge.depth_step p.pos hpi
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
  have hflowR := hspan.2.2.1
  rw [ht,hflow] at hflowR
  change flowNesting ts (r.pos+1) = 0 at hflowR
  exact ⟨hblockR,hflowR,filtered_atom_follower_all hs hri (by rw [hrval]; cases b <;> rfl) hflowR⟩

lemma flow_sequence_balance {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .flowSequenceStart)
    (h : parseFlowSequence p fuel = .ok (v,q)) (hf : flowNesting ts p.pos = 0) :
    df ts 0 q.pos = df ts 0 p.pos ∧ flowNesting ts q.pos = 0 ∧ AtomDelimiter (tok ts q.pos) := by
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
        exact flow_wrap_balance (b:=true) hs ht hp he hw hf
      · contradiction

lemma flow_mapping_balance {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .flowMappingStart)
    (h : parseFlowMapping p fuel = .ok (v,q)) (hf : flowNesting ts p.pos = 0) :
    df ts 0 q.pos = df ts 0 p.pos ∧ flowNesting ts q.pos = 0 ∧ AtomDelimiter (tok ts q.pos) := by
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
        exact flow_wrap_balance (b:=false) hs ht hp he hw hf
      · contradiction

/-- A child parse returns to the same block and flow level and stops
at a parser-facing delimiter (or the physical end of the token array). -/
def Receipt (ts : Array PT) (p q : ParseState) : Prop :=
  q.tokens = ts ∧ df ts 0 q.pos = df ts 0 p.pos ∧ flowNesting ts q.pos = 0 ∧
    (AtomDelimiter (tok ts q.pos) ∨ tok ts q.pos = none)

lemma body_receipt {input : String} {ts : Array PT} (hs : scanFiltered input = .ok ts)
    {p : ParseState} {t : YamlToken} (ht : p.tokens = ts) (hp : p.peek? = some t)
    (hc : t.isNodeBody = true) (hf : flowNesting ts p.pos = 0) : Receipt ts p p.advance := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hv : ts[p.pos].val = t := by simpa [←ht] using ParserFloor.peek_val hp
  have hw : wt (some t) = 0 := by cases t <;> simp_all [YamlToken.isNodeBody,wt]
  have hfd : flowNesting ts (p.pos+1) = 0 := by
    have he := TypedDepthBridge.depth_step p.pos hi
    rw [hv,hf] at he
    cases t <;> simp_all [YamlToken.isNodeBody,depthStep]
  have hbd : df ts 0 (p.pos+1) = df ts 0 p.pos := by rw [PreRootBlockEnd.df_step_token _ _ hi,hv,hw]; simp
  exact ⟨ht,hbd,hfd,.inl (filtered_atom_follower_all hs hi (by rw [hv]; cases t <;> simp_all [YamlToken.isNodeBody,YamlToken.completesFlowValue]) hfd)⟩

lemma Receipt.trans {ts : Array PT} {p q r : ParseState}
    (h : Receipt ts p q) (h' : Receipt ts q r) : Receipt ts p r :=
  ⟨h'.1,h'.2.1.trans h.2.1,h'.2.2⟩

lemma EntryReceipt {ts : Array PT} {p : ParseState}
    (ht : p.tokens = ts) (hp : p.peek? = some .blockEntry)
    (hf : flowNesting ts p.pos = 0) :
    df ts 0 p.advance.pos = df ts 0 p.pos ∧ flowNesting ts p.advance.pos = 0 := by
  have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
  have hv : ts[p.pos].val = .blockEntry := by simpa [←ht] using ParserFloor.peek_val hp
  change df ts 0 (p.pos+1) = df ts 0 p.pos ∧ flowNesting ts (p.pos+1) = 0
  constructor
  · rw [PreRootBlockEnd.df_step_token _ _ hi,hv]; simp [wt]
  · have he := TypedDepthBridge.depth_step p.pos hi
    rw [hv,hf] at he
    simpa [depthStep] using he

/-- Induction hypothesis for actual parseNode calls from a dash. -/
def EntryChild (ts : Array PT) (n : Nat) : Prop :=
  ∀ p q : ParseState, ∀ k : Nat, ∀ v : YamlValue,
    k ≤ n → p.tokens = ts → flowNesting ts p.pos = 0 → Bound p k 4 →
    0 < p.pos → tok ts (p.pos-1) = some .blockEntry →
    parseNode p k = .ok (v,q) → Receipt ts p q

lemma entry_loop_balance {ts : Array PT} {n : Nat} (hc : EntryChild ts n)
    {p q : ParseState} {fuel : Nat} {items vals : Array YamlValue}
    (hfu : fuel ≤ n+1) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 1) (hd : AtomDelimiter (tok ts p.pos) ∨ tok ts p.pos = none)
    (h : parseBlockSequenceLoop p fuel items = .ok (vals,q)) : Receipt ts p q := by
  induction fuel generalizing p items with
  | zero => unfold Bound at hb; omega
  | succ k ih =>
    unfold parseBlockSequenceLoop at h
    simp only [bind,Except.bind] at h
    split at h
    · rename_i hp
      have ha := EntryReceipt ht hp hf
      have hpi := pos_lt_of_peek hp
      have hA : Bound p.advance k 4 := by unfold Bound rem at *; simp [ParseState.advance]; omega
      have hb' : Bound p.advance k 1 := by unfold Bound at *; omega
      have prep : ∀ r, Receipt ts p.advance r → Receipt ts p r := by
        intro r hr
        exact ⟨hr.1,hr.2.1.trans ha.1,hr.2.2⟩
      try dsimp only [] at h
      split at h
      · rename_i he
        apply prep
        exact ih (by omega) ht ha.2 hb' (.inl (by have he' := he; rw [peek_eq_tok p.advance] at he'; change tok p.tokens (p.pos+1) = _ at he'; rw [ht] at he'; exact .inr (.inr (.inr (.inl he'))))) h
      · rename_i he
        apply prep
        exact ih (by omega) ht ha.2 hb' (.inl (by have he' := he; rw [peek_eq_tok p.advance] at he'; change tok p.tokens (p.pos+1) = _ at he'; rw [ht] at he'; exact .inl he')) h
      · rename_i he
        apply prep
        exact ih (by omega) ht ha.2 hb' (.inr (by rw [peek_eq_tok p.advance] at he; change tok p.tokens (p.pos+1) = _ at he; rwa [ht] at he)) h
      · split at h
        · contradiction
        · rename_i r hr
          obtain ⟨v,s⟩ := r
          dsimp only [] at h
          have hprev : tok ts (p.advance.pos-1) = some .blockEntry := by
            change tok ts (p.pos+1-1) = _
            rw [Nat.add_sub_cancel]; simpa [peek_eq_tok p,ht] using hp
          have hchild := hc {p.advance with currentPath := p.advance.currentPath.push (.index items.size)} s k v (by omega) ht ha.2 hA (by change 0 < p.pos+1; omega) hprev hr
          have cf := parseNode_cf _ _ _ _ hr
          have hB : Bound {s with currentPath := p.advance.currentPath} k 1 := bound_mono hb' cf.1 cf.2.1
          have hrest := ih (p := {s with currentPath := p.advance.currentPath}) (items := items.push v)
            (by omega) hchild.1 hchild.2.2.1 hB hchild.2.2.2 h
          exact ⟨hrest.1,hrest.2.1.trans (hchild.2.1.trans ha.1),hrest.2.2⟩
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨ht,rfl,hf,hd⟩

lemma implicit_entry_loop_balance {ts : Array PT} {n : Nat} (hc : EntryChild ts n)
    {p q : ParseState} {fuel : Nat} {items vals : Array YamlValue}
    (hfu : fuel ≤ n+1) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 1) (hd : AtomDelimiter (tok ts p.pos) ∨ tok ts p.pos = none)
    (h : parseImplicitBlockSequenceLoop p fuel items = .ok (vals,q)) : Receipt ts p q := by
  induction fuel generalizing p items with
  | zero => unfold Bound at hb; omega
  | succ k ih =>
    unfold parseImplicitBlockSequenceLoop at h
    simp only [bind,Except.bind] at h
    split at h
    · rename_i hp
      have ha := EntryReceipt ht hp hf
      have hpi := pos_lt_of_peek hp
      have hA : Bound p.advance k 4 := by unfold Bound rem at *; simp [ParseState.advance]; omega
      have hb' : Bound p.advance k 1 := by unfold Bound at *; omega
      have prep : ∀ r, Receipt ts p.advance r → Receipt ts p r := by
        intro r hr
        exact ⟨hr.1,hr.2.1.trans ha.1,hr.2.2⟩
      try dsimp only [] at h
      split at h
      · rename_i he
        apply prep
        exact ih (by omega) ht ha.2 hb' (.inl (by have he' := he; rw [peek_eq_tok p.advance] at he'; change tok p.tokens (p.pos+1) = _ at he'; rw [ht] at he'; exact .inr (.inr (.inr (.inl he'))))) h
      · rename_i he
        apply prep
        exact ih (by omega) ht ha.2 hb' (.inl (by have he' := he; rw [peek_eq_tok p.advance] at he'; change tok p.tokens (p.pos+1) = _ at he'; rw [ht] at he'; exact .inl he')) h
      · rename_i he
        apply prep
        exact ih (by omega) ht ha.2 hb' (.inl (by have he' := he; rw [peek_eq_tok p.advance] at he'; change tok p.tokens (p.pos+1) = _ at he'; rw [ht] at he'; exact .inr (.inl he'))) h
      · rename_i he
        apply prep
        exact ih (by omega) ht ha.2 hb' (.inr (by rw [peek_eq_tok p.advance] at he; change tok p.tokens (p.pos+1) = _ at he; rwa [ht] at he)) h
      · split at h
        · contradiction
        · rename_i r hr
          obtain ⟨v,s⟩ := r
          dsimp only [] at h
          have hprev : tok ts (p.advance.pos-1) = some .blockEntry := by
            change tok ts (p.pos+1-1) = _
            rw [Nat.add_sub_cancel]; simpa [peek_eq_tok p,ht] using hp
          have hchild := hc {p.advance with currentPath := p.advance.currentPath.push (.index items.size)} s k v (by omega) ht ha.2 hA (by change 0 < p.pos+1; omega) hprev hr
          have cf := parseNode_cf _ _ _ _ hr
          have hB : Bound {s with currentPath := p.advance.currentPath} k 1 := bound_mono hb' cf.1 cf.2.1
          have hrest := ih (p := {s with currentPath := p.advance.currentPath}) (items := items.push v)
            (by omega) hchild.1 hchild.2.2.1 hB hchild.2.2.2 h
          exact ⟨hrest.1,hrest.2.1.trans (hchild.2.1.trans ha.1),hrest.2.2⟩
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨ht,rfl,hf,hd⟩

/-- Fully fuelled explicit sequence closes its own frame, provided its
recursive child calls have the entry receipt. This is the recursive
induction step, not an assumption that the collection returned at a close. -/
lemma explicit_sequence_balance {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {n : Nat} (hc : EntryChild ts n)
    {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (hlen : fuel ≤ n+2) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 3) (hp : p.peek? = some .blockSequenceStart)
    (h : parseBlockSequence p fuel = .ok (v,q)) : Receipt ts p q := by
  cases fuel with
  | zero => simp [parseBlockSequence] at h
  | succ k =>
    unfold parseBlockSequence at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      try dsimp only [] at h
      have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
      have hv : ts[p.pos].val = .blockSequenceStart := by simpa [←ht] using ParserFloor.peek_val hp
      have hb' : Bound p.advance k 1 := by
        have hpi := pos_lt_of_peek hp
        unfold Bound rem at *; simp [ParseState.advance]; omega
      have hfp : flowNesting ts p.advance.pos = 0 := by
        change flowNesting ts (p.pos+1) = 0
        have he := TypedDepthBridge.depth_step p.pos hi
        rw [hv,hf] at he
        simpa [depthStep] using he
      have hnext := seq_next hs p ht hp
      have hd : AtomDelimiter (tok ts p.advance.pos) ∨ tok ts p.advance.pos = none := by
        apply Or.inl
        rw [peek_eq_tok p.advance] at hnext
        change tok p.tokens (p.pos+1) = _ at hnext
        rw [ht] at hnext
        exact .inr (.inr (.inr (.inl hnext)))
      have hreceipt := entry_loop_balance hc (p:=p.advance) (fuel:=k) (by omega) ht hfp hb' hd hr
      have hown : (R ts p.advance.pos).getLast? = some ((ts[p.pos].pos.col : Int),true) := by
        change (R ts (p.pos+1)).getLast? = _
        rw [R_succ hi,act,hv]; simp
      have hcf := parseBlockSequenceLoop_cf (parseNode_cf_all k) p.advance k #[] (by omega) items s hr
      have hsi : s.pos ≤ ts.size := by
        have hB : p.advance.pos ≤ p.advance.tokens.size := by change p.pos+1 ≤ p.tokens.size; rw [ht]; omega
        simpa [ht] using hcf.2.2.2.1 hB
      have hspan := BlockParserFloor.parseBlockSequenceLoop_floor (BlockParserFloor.parseNode_floor_all k) p.advance k #[] (by omega) items s hr
      have hR := owner_of_balanced_span (p:=p.advance) ht hsi hspan hreceipt.2.1
      have hOS : (R ts s.pos).getLast? = some ((ts[p.pos].pos.col : Int),true) := by rwa [hR]
      have hdel : AtomDelimiter (tok ts s.pos) := by
        rcases hreceipt.2.2.2 with hd | hnone
        · exact hd
        · have hb0 := boundary_block_zero hs (i:=s.pos) (by rw [hnone]; rfl)
          have hp0 := positive_owner_depth hs hsi hOS
          omega
      have he := sequence_delimiter hs hreceipt.2.2.1 hOS hdel
      have hstop := block_seq_stop hb' hr
      rw [peek_eq_tok s,hreceipt.1] at hstop
      have hclose := he.resolve_left hstop
      have hpeek : s.peek? = some .blockEnd := by rwa [peek_eq_tok,hreceipt.1]
      split at h
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hsj := tok_lt hclose
        have hsv : ts[s.pos].val = .blockEnd := by simpa [tok,Array.getElem?_eq_getElem hsj] using hclose
        have hfb : flowNesting ts (s.pos+1) = 0 := by
          have he := TypedDepthBridge.depth_step s.pos hsj
          rw [hsv,hreceipt.2.2.1] at he
          simpa [depthStep] using he
        have hbp : df ts 0 (p.pos+1) = df ts 0 p.pos + 1 := by rw [PreRootBlockEnd.df_step_token _ _ hi,hv]; rfl
        have hbs : df ts 0 (s.pos+1) = df ts 0 s.pos - 1 := by rw [PreRootBlockEnd.df_step_token _ _ hsj,hsv]; rfl
        refine ⟨hreceipt.1,?_,hfb,.inl (filtered_blockEnd_follower_all hs hsj hsv)⟩
        change df ts 0 (s.pos+1) = df ts 0 p.pos
        have hbalance := hreceipt.2.1
        change df ts 0 s.pos = df ts 0 (p.pos+1) at hbalance
        omega
      · contradiction

lemma implicit_sequence_balance {ts : Array PT} {n : Nat} (hc : EntryChild ts n)
    {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (hlen : fuel ≤ n+2) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 2) (hp : p.peek? = some .blockEntry)
    (h : parseImplicitBlockSequence p fuel = .ok (v,q)) : Receipt ts p q ∧ q.peek? ≠ some .blockEntry := by
  cases fuel with
  | zero => simp [parseImplicitBlockSequence] at h
  | succ k =>
    unfold parseImplicitBlockSequence at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨items,s⟩ := r
      try dsimp only [] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      have hbk : Bound p k 1 := by unfold Bound at *; omega
      have hd : AtomDelimiter (tok ts p.pos) ∨ tok ts p.pos = none := by
        apply Or.inl
        have hp' := hp
        rw [peek_eq_tok p,ht] at hp'
        exact .inr (.inr (.inr (.inl hp')))
      exact ⟨implicit_entry_loop_balance hc (by omega) ht hf hbk hd hr,implicit_seq_stop hbk hr⟩

/-- The real mapping loop has just two recursive transitions. Both must
return to the same frame with the next key/value or block close. -/
def MapDelimiter (ts : Array PT) (i : Nat) : Prop :=
  tok ts i = some .key ∨ tok ts i = some .value ∨ tok ts i = some .blockEnd

lemma map_delimiter {input : String} {ts : Array PT} {i : Nat} {c : Int}
    (hs : scanFiltered input = .ok ts) (hi : i ≤ ts.size)
    (ho : (R ts i).getLast? = some (c,false))
    (hd : AtomDelimiter (tok ts i) ∨ tok ts i = none)
    (hn : tok ts i ≠ some .blockEntry) : MapDelimiter ts i := by
  have hpos := positive_owner_depth hs hi ho
  rcases hd with hd | he
  · rcases hd with he | he | he | he | he | he | he
    · exact .inr (.inr he)
    · exact .inl he
    · exact .inr (.inl he)
    · exact (hn he).elim
    all_goals
      have hz := boundary_block_zero hs (i:=i) (by rw [he]; rfl)
      omega
  · have hz := boundary_block_zero hs (i:=i) (by rw [he]; rfl)
    omega

def MapReceipt (ts : Array PT) (p q : ParseState) : Prop :=
  q.tokens = ts ∧ df ts 0 q.pos = df ts 0 p.pos ∧ flowNesting ts q.pos = 0 ∧ MapDelimiter ts q.pos

lemma map_receipt_of_balanced_node {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {c : Int}
    (ht : p.tokens = ts) (hq : q.pos ≤ ts.size)
    (howner : (R ts p.pos).getLast? = some (c,false))
    (hspan : BlockParserFloor.Span p q) (hr : Receipt ts p q)
    (hne : q.peek? ≠ some .blockEntry) : MapReceipt ts p q := by
  have hR := owner_of_balanced_span ht hq hspan hr.2.1
  have hqowner : (R ts q.pos).getLast? = some (c,false) := by rwa [hR]
  have hn : tok ts q.pos ≠ some .blockEntry := by rwa [peek_eq_tok,hr.1] at hne
  exact ⟨hr.1,hr.2.1,hr.2.2.1,map_delimiter hs hq hqowner hr.2.2.2 hn⟩

def MappingStep (ts : Array PT) (n : Nat) : Prop :=
  ∀ p q : ParseState, ∀ fuel j : Nat, fuel ≤ n → p.tokens = ts →
    flowNesting ts p.pos = 0 → Bound p fuel 0 →
    ((p.peek? = some .key ∧ ∃ key val, handleBlockMappingKeyEntry p fuel j = .ok (key,val,q)) ∨
     (p.peek? = some .value ∧ ∃ val, handleBlockMappingValueEntry p fuel j = .ok (val,q))) →
    MapReceipt ts p q

lemma mapping_loop_balance {ts : Array PT} {n : Nat} (hc : MappingStep ts n)
    {p q : ParseState} {fuel : Nat} {pairs vals : Array (YamlValue × YamlValue)}
    (hlen : fuel ≤ n+1) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 1) (hd : MapDelimiter ts p.pos)
    (h : parseBlockMappingLoop p fuel pairs = .ok (vals,q)) : MapReceipt ts p q := by
  induction fuel generalizing p pairs with
  | zero => unfold Bound at hb; omega
  | succ k ih =>
    unfold parseBlockMappingLoop at h
    simp only [bind,Except.bind] at h
    have h0 : Bound p k 0 := by unfold Bound at *; omega
    split at h
    · rename_i hp
      split at h
      · contradiction
      · rename_i r hr
        obtain ⟨key,val,s⟩ := r
        dsimp only [] at h
        have hc' := hc p s k pairs.size (by omega) ht hf h0 (.inl ⟨hp,key,val,hr⟩)
        have hq := keyEntry_progress _ _ _ _ _ _ hr
        have hA : Bound p.advance k 1 := bound_adv h0 (pos_lt_of_peek hp) (by decide)
        have hB := bound_mono hA hq.1 hq.2.1
        have hrest := ih (by omega) hc'.1 hc'.2.2.1 hB hc'.2.2.2 h
        exact ⟨hrest.1,hrest.2.1.trans hc'.2.1,hrest.2.2⟩
    · rename_i hp
      split at h
      · contradiction
      · rename_i r hr
        obtain ⟨val,s⟩ := r
        dsimp only [] at h
        have hc' := hc p s k pairs.size (by omega) ht hf h0 (.inr ⟨hp,val,hr⟩)
        have hq := valueEntry_progress _ _ _ _ _ hr
        have hA : Bound p.advance k 1 := bound_adv h0 (pos_lt_of_peek hp) (by decide)
        have hB := bound_mono hA hq.1 hq.2.1
        have hrest := ih (by omega) hc'.1 hc'.2.2.1 hB hc'.2.2.2 h
        exact ⟨hrest.1,hrest.2.1.trans hc'.2.1,hrest.2.2⟩
    · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact ⟨ht,rfl,hf,hd⟩

lemma explicit_mapping_balance {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {n : Nat} (hc : MappingStep ts n)
    {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (hlen : fuel ≤ n+2) (ht : p.tokens = ts) (hf : flowNesting ts p.pos = 0)
    (hb : Bound p fuel 3) (hp : p.peek? = some .blockMappingStart)
    (h : parseBlockMapping p fuel = .ok (v,q)) : Receipt ts p q := by
  cases fuel with
  | zero => simp [parseBlockMapping] at h
  | succ k =>
    unfold parseBlockMapping at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i r hr
      obtain ⟨pairs,s⟩ := r
      try dsimp only [] at h
      have hi : p.pos < ts.size := by rw [←ht]; exact pos_lt_of_peek hp
      have hv : ts[p.pos].val = .blockMappingStart := by simpa [←ht] using ParserFloor.peek_val hp
      have hb' : Bound p.advance k 1 := by
        have hpi := pos_lt_of_peek hp
        unfold Bound rem at *; simp [ParseState.advance]; omega
      have hfp : flowNesting ts p.advance.pos = 0 := by
        change flowNesting ts (p.pos+1) = 0
        have he := TypedDepthBridge.depth_step p.pos hi
        rw [hv,hf] at he
        simpa [depthStep] using he
      have hnext := map_next hs p ht hp
      have hd : MapDelimiter ts p.advance.pos := by
        unfold MapDelimiter
        rcases hnext with he | he
        · apply Or.inl
          rw [peek_eq_tok p.advance] at he
          change tok p.tokens (p.pos+1) = _ at he
          rwa [ht] at he
        · apply Or.inr; apply Or.inl
          rw [peek_eq_tok p.advance] at he
          change tok p.tokens (p.pos+1) = _ at he
          rwa [ht] at he
      have hreceipt := mapping_loop_balance hc (p:=p.advance) (fuel:=k) (by omega) ht hfp hb' hd hr
      have hstop := block_map_stop hb' hr
      rw [peek_eq_tok s,hreceipt.1] at hstop
      have he := hreceipt.2.2.2
      have hclose := (he.resolve_left hstop.1).resolve_left hstop.2
      have hpeek : s.peek? = some .blockEnd := by rwa [peek_eq_tok,hreceipt.1]
      split at h
      · obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj h)
        have hsj := tok_lt hclose
        have hsv : ts[s.pos].val = .blockEnd := by simpa [tok,Array.getElem?_eq_getElem hsj] using hclose
        have hfb : flowNesting ts (s.pos+1) = 0 := by
          have he := TypedDepthBridge.depth_step s.pos hsj
          rw [hsv,hreceipt.2.2.1] at he
          simpa [depthStep] using he
        have hbp : df ts 0 (p.pos+1) = df ts 0 p.pos + 1 := by rw [PreRootBlockEnd.df_step_token _ _ hi,hv]; rfl
        have hbs : df ts 0 (s.pos+1) = df ts 0 s.pos - 1 := by rw [PreRootBlockEnd.df_step_token _ _ hsj,hsv]; rfl
        refine ⟨hreceipt.1,?_,hfb,.inl (filtered_blockEnd_follower_all hs hsj hsv)⟩
        change df ts 0 (s.pos+1) = df ts 0 p.pos
        have hbalance := hreceipt.2.1
        change df ts 0 s.pos = df ts 0 (p.pos+1) at hbalance
        omega
      · contradiction

/-- The root collection proof has now been reduced to child and mapping
transition receipts at strictly smaller fuel, with no separate root case. -/
lemma root_balance_from_steps {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {v : YamlValue}
    (he : EntryChild ts fuel) (hm : MappingStep ts fuel)
    (ht : p.tokens = ts) (hb : df ts 0 p.pos = 0)
    (hf : flowNesting ts p.pos = 0) (hfu : Bound p fuel 3)
    (h : (p.peek? = some .blockSequenceStart ∧ parseBlockSequence p fuel = .ok (v,q)) ∨
         (p.peek? = some .blockMappingStart ∧ parseBlockMapping p fuel = .ok (v,q))) : df ts 0 q.pos = 0 := by
  rcases h with ⟨hp,hp'⟩ | ⟨hp,hp'⟩
  · exact (explicit_sequence_balance hs he (by omega) ht hf hfu hp hp').2.1.trans hb
  · exact (explicit_mapping_balance hs hm (by omega) ht hf hfu hp hp').2.1.trans hb

end L4YAML.Tests.Guards.ActualBalanceComposition
