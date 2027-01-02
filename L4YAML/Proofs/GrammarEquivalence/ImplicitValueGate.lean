module
public import L4YAML.Proofs.GrammarEquivalence.KeySiteCoordinateReduction
public import L4YAML.Proofs.GrammarEquivalence.BlockOpeningFollower

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
namespace L4YAML.Tests.Guards.ImplicitValueGate
set_option maxHeartbeats 5000000

/-- A block value that resolves a live simple key stamps the original
line, directly in the real scanner. -/
lemma resolved_value_stamp {p q : ScannerState}
    (h : scanValue p = .ok q) (hf : p.inFlow = false)
    (hk : (scanValueClearKey p).simpleKey.possible = true) :
    q.implicitValueLine = some p.line := by
  unfold scanValue at h
  simp only [bind,Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Except.ok.injEq] at h; subst h
  change (if _ then _ else some p.line) = some p.line
  simp [hf,hk]



open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs



/-- A scanner path whose dispatches land on one physical source line and
do not cross a stream structural dispatch. This is scanner reachability,
not a claim that all token spans are such walks. -/
inductive OnLine (l : Nat) (start : ScannerState) : ScannerState → Prop where
  | refl : OnLine l start start
  | step {s p q : ScannerState} {c : Char} :
      OnLine l start s →
      scanNextToken s = .ok (some q) →
      scanNextToken_preprocess s = .ok (some (p,c)) →
      scanNextToken_dispatchStructural p c = .ok none →
      p.line = l →
      OnLine l start q




open L4YAML.Proofs.PreprocessIndentStable
/-- Resolving a block simple key makes the top indentation level a mapping
at the saved key's exact column. The guard rules out a sequence level at
that column. The floor premise is the actual landing fact, not a numeric
approximation. -/
lemma resolved_value_owner {p q : ScannerState} (h : scanValue p = .ok q)
    (hf : p.inFlow = false) (hk : (scanValueClearKey p).simpleKey.possible = true)
    (hfloor : (scanValueClearKey p).currentIndent ≤ ((scanValueClearKey p).simpleKey.pos.col : Int)) :
    q.indents.back? = some ⟨((scanValueClearKey p).simpleKey.pos.col : Int), false⟩ := by
  let k := scanValueClearKey p
  have hk' : k.simpleKey.possible = true := hk
  have hfloor' : k.currentIndent ≤ (k.simpleKey.pos.col : Int) := hfloor
  have hnf : k.inFlow = false := (scanValueClearKey_sameLine_reads p).2.2.2.1.trans hf
  have hval : scanValueValidate k = .ok () := by
    unfold scanValue at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i u he
      cases u
      exact he
  have hinds := L4YAML.Proofs.StreamAccum.ValueTail.scanValue_indents_eq h
  change q.indents = (scanValuePrepare k).indents at hinds
  rw [hinds]
  change (scanValuePrepare k).indents.back? = some ⟨(k.simpleKey.pos.col : Int), false⟩
  unfold scanValuePrepare
  simp only [hk',hnf,Bool.not_false,↓reduceIte]
  by_cases hgt : (k.simpleKey.pos.col : Int) > k.currentIndent
  · simp [hgt,Array.back?_push]
  · rw [if_neg hgt]
    have heq : (k.simpleKey.pos.col : Int) = k.currentIndent := by omega
    cases ht : k.indents.back? with
    | none =>
      have he : k.currentIndent = -1 := by simp [ScannerState.currentIndent,ht]
      omega
    | some t =>
      have hcol : t.column = (k.simpleKey.pos.col : Int) := by
        rw [heq]; simp [ScannerState.currentIndent,ht]
      have hs := scanValue_top_not_sequence hval hk' hnf ht hcol.symm (by omega)
      cases t
      simp_all


/-- The actual preprocessing of a reachable scanner supplies the floor
premise automatically. In particular this is not a new assumption on
a real resolved block key. -/
lemma resolved_owner_at_preprocess {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanValue (adOf p) = .ok q)
    (hk : (scanValueClearKey (adOf p)).simpleKey.possible = true) :
    q.indents.back? = some ⟨(p.simpleKey.pos.col : Int), false⟩ := by
  have hkey := scanValueClearKey_keeps (adOf p) hk
  have hadkey : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hk' : p.simpleKey.possible = true := by rwa [hkey,hadkey] at hk
  have hval : scanValueValidate (scanValueClearKey (adOf p)) = .ok () := by
    unfold scanValue at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i u he
      cases u
      exact he
  have hclear := scanValueClearKey_sameLine_reads (adOf p)
  have hline := L4YAML.Proofs.ColFloor.scanValueValidate_key_line hval (hclear.2.2.2.1.trans hadf) hk
  have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  rw [hkey,hadkey,hclear.2.1,hadline] at hline
  have hS := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have htop := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hpre hS.lkt hS.cf).1 hk' hline
  have hpFloor : p.currentIndent ≤ (p.simpleKey.pos.col : Int) := by
    rcases htop with he | he
    · rw [he]
      exact L4YAML.Proofs.ColFloor.preprocessFloor hS.cf hS.base p c hpre hf
    · exact he.1
  have hi : (scanValueClearKey (adOf p)).indents = p.indents := by
    rw [(L4YAML.Proofs.BlockBalance.scanValueClearKey_fields (adOf p)).1]
    unfold adOf; split <;> rfl
  have hflo : (scanValueClearKey (adOf p)).currentIndent ≤ ((scanValueClearKey (adOf p)).simpleKey.pos.col : Int) := by
    rw [hkey,hadkey,currentIndent_of_indents_eq hi]
    exact hpFloor
  have owner := resolved_value_owner h hadf hk hflo
  rwa [hkey,hadkey] at owner


open L4YAML.Proofs.IndentReplay
/-- Read the exact owner off the token-array replay, not merely the
scanner's mutable indentation register. -/
lemma resolved_owner_replay {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanValue (adOf p) = .ok q)
    (hk : (scanValueClearKey (adOf p)).simpleKey.possible = true) :
    (replay q.tokens).getLast? = some ((p.simpleKey.pos.col : Int),false) := by
  have ht := resolved_owner_at_preprocess path hpre hf h hk
  have hrep := indentReplay_of_prefix (.step path hstep)
  let e : IndentEntry := ⟨(p.simpleKey.pos.col : Int),false⟩
  have hlast : q.indents.toList.getLast? = some e := by
    rw [List.getLast?_eq_getElem?,Array.length_toList,Array.getElem?_toList,←Array.back?_eq_getElem?]
    exact ht
  obtain ⟨pre,he⟩ := List.getLast?_eq_some_iff.mp hlast
  have hn : pre ≠ [] := by
    intro hp
    rw [hp] at he
    have hb := hrep.1.1
    rw [he] at hb
    simp [e] at hb
  have hpreLen : 1 ≤ pre.length := by cases pre <;> simp_all
  have hh := hrep.2
  unfold IndentCols at hh
  rw [he,List.drop_append_of_le_length hpreLen,List.map_append,List.map_singleton] at hh
  rw [←hh,List.getLast?_append]
  simp [e]


/-- An accepted explicit block key is attached to a map at its own column. -/
lemma explicit_key_owner {p q : ScannerState} (h : scanKey p = .ok q)
    (hf : p.inFlow = false) (hfloor : p.currentIndent ≤ (p.col : Int)) :
    q.indents.back? = some ⟨(p.col : Int),false⟩ := by
  have hi := (L4YAML.Proofs.BlockBalance.scanKey_fields p q h).1
  simp [hf] at hi
  rw [hi]
  unfold pushMappingIndent
  by_cases hgt : (p.col : Int) > p.currentIndent
  · simp [hgt,ScannerState.emit,Array.back?_push]
  · rw [if_neg hgt]
    have heq : (p.col : Int) = p.currentIndent := by omega
    cases ht : p.indents.back? with
    | none =>
      have he : p.currentIndent = -1 := by simp [ScannerState.currentIndent,ht]
      omega
    | some t =>
      have hcol : t.column = (p.col : Int) := by
        rw [heq]; simp [ScannerState.currentIndent,ht]
      have hs := scanKey_top_not_sequence h hf ht hcol.symm
      cases t
      simp_all

lemma explicit_key_owner_at_preprocess {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanKey (adOf p) = .ok q) :
    q.indents.back? = some ⟨(p.col : Int),false⟩ := by
  have hS := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix path
  have hflo := L4YAML.Proofs.ColFloor.preprocessFloor hS.cf hS.base p c hpre hf
  have had : (adOf p).currentIndent = p.currentIndent ∧ (adOf p).col = p.col ∧
      (adOf p).inFlow = false := by unfold adOf; split <;> exact ⟨rfl,rfl,hf⟩
  have owner := explicit_key_owner h had.2.2 (by rw [had.1,had.2.1]; exact hflo)
  rwa [had.2.1] at owner


/-- A keyless colon explicitly closing a pending key belongs to the
mapping at its own column, and is strictly later than that key's line. -/
lemma explicit_value_owner {p q : ScannerState} {l : Nat} (h : scanValue p = .ok q)
    (hf : p.inFlow = false)
    (hn : (scanValueClearKey p).simpleKey.possible = false)
    (he : (scanValueClearKey p).explicitKeyLine = some l) :
    q.indents.back? = some ⟨(p.col : Int),false⟩ ∧ l ≠ p.line := by
  let k := scanValueClearKey p
  have hnf : k.inFlow = false := (scanValueClearKey_sameLine_reads p).2.2.2.1.trans hf
  have hn' : k.simpleKey.possible = false := hn
  have he' : k.explicitKeyLine = some l := he
  have hval : scanValueValidate k = .ok () := by
    unfold scanValue at h
    simp only [bind,Except.bind] at h
    split at h
    · contradiction
    · rename_i u hu
      cases u
      exact hu
  have hcol : (k.col : Int) = k.currentIndent :=
    scanValueValidate_explicit_col hn' hnf (by simp [he']) hval
  have hline : k.line ≠ l := by
    intro hl
    unfold scanValueValidate at hval
    simp [hn',hnf,he',hl,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at hval
  have hcol' : k.col = p.col := by
    change (scanValueClearKey p).col = p.col
    rcases L4YAML.Proofs.IndentStackCover.scanValueClearKey_id_or_clear p with h | h <;> rw [h]
  have hline' : k.line = p.line := (scanValueClearKey_sameLine_reads p).2.1
  refine ⟨?_,by rw [←hline']; exact Ne.symm hline⟩
  have hinds := L4YAML.Proofs.StreamAccum.ValueTail.scanValue_indents_eq h
  change q.indents = (scanValuePrepare k).indents at hinds
  rw [hinds,←hcol']
  unfold scanValuePrepare
  simp only [hn',Bool.false_eq_true,↓reduceIte,he',Option.isSome_some]
  cases ht : k.indents.back? with
  | none =>
    have hci : k.currentIndent = -1 := by simp [ScannerState.currentIndent,ht]
    omega
  | some top =>
    have htop : top.column = (k.col : Int) := by rw [hcol]; simp [ScannerState.currentIndent,ht]
    have hs : top.isSequence = false := by
      cases hs : top.isSequence
      · rfl
      · exfalso
        unfold scanValueValidate at hval
        have hseq : atSequenceIndent k = true := by simp [atSequenceIndent,ht,hs,htop]
        simp [hn',hnf,he',hline,hcol,hseq,bind,Except.bind,throw,throwThe,MonadExceptOf.throw] at hval
    cases top
    simp_all


/-- A non-sentinel mapping top is exactly the replay's final entry. -/
lemma map_top_replay {input : String} {q : ScannerState} {col : Nat}
    (path : ScanPrefix input q) (ht : q.indents.back? = some ⟨(col : Int),false⟩) :
    (replay q.tokens).getLast? = some ((col : Int),false) := by
  have hrep := indentReplay_of_prefix path
  let e : IndentEntry := ⟨(col : Int),false⟩
  have hlast : q.indents.toList.getLast? = some e := by
    rw [List.getLast?_eq_getElem?,Array.length_toList,Array.getElem?_toList,←Array.back?_eq_getElem?]
    exact ht
  obtain ⟨pre,he⟩ := List.getLast?_eq_some_iff.mp hlast
  have hn : pre ≠ [] := by
    intro hp
    rw [hp] at he
    have hb := hrep.1.1
    rw [he] at hb
    simp [e] at hb
  have hpreLen : 1 ≤ pre.length := by cases pre <;> simp_all
  have hh := hrep.2
  unfold IndentCols at hh
  rw [he,List.drop_append_of_le_length hpreLen,List.map_append,List.map_singleton] at hh
  rw [←hh,List.getLast?_append]
  simp [e]

lemma explicit_key_owner_replay {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (step : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanKey (adOf p) = .ok q) :
    (replay q.tokens).getLast? = some ((p.col : Int),false) :=
  map_top_replay (.step path step) (explicit_key_owner_at_preprocess path hpre hf h)



open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.TopBlockClosure
/-- A resolved simple-key slot's body is block-weightless, even when it
contains a nested flow node. Consequently the retroactively emitted key
and appended value have the same replayed block owner. -/
lemma resolved_key_value_replay {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (step : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (h : scanValue (adOf p) = .ok q)
    (hk : (scanValueClearKey (adOf p)).simpleKey.possible = true) :
    (replayL (q.tokens.toList.take (p.simpleKey.tokenIndex+2))).getLast? =
      some ((p.simpleKey.pos.col : Int),false) := by
  have hkey := scanValueClearKey_keeps (adOf p) hk
  have hadkey : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hk' : p.simpleKey.possible = true := by rwa [hkey,hadkey] at hk
  have hnf : (scanValueClearKey (adOf p)).inFlow = false := by
    rw [(scanValueClearKey_sameLine_reads (adOf p)).2.2.2.1]
    unfold adOf; split <;> exact hf
  have htok : (scanValueClearKey (adOf p)).tokens = p.tokens := by
    rw [scanValueClearKey_preserves_tokens]
    unfold adOf; split <;> rfl
  have hrep := repInv_of_prefix path
  have hdir := (dirInv_of_prefix path).2
  have hpc := RepInv_preprocess _ _ _ hpre hdir hrep.2 hrep.1
  have hclean := hpc.2.1 hk'
  obtain ⟨_,_,hak⟩ := fn_inv_of_prefix path
  have hka := preprocess_preserves_AllKeysPlaceholderInv s p c hpre hak
  have hbounds := (hka.1 hk').2.1
  let idx := p.simpleKey.tokenIndex
  have hi : idx+2 ≤ p.tokens.toList.length := by simp [idx]; omega
  have hflat : ∀ t ∈ p.tokens.toList.drop (idx+2), w t = 0 := by
    intro t ht
    apply hclean.2 t
    rw [←List.drop_drop] at ht
    exact List.mem_of_mem_drop ht
  obtain ⟨v,hvt,hvv⟩ := L4YAML.Proofs.IndentReplay.scanValue_tokens _ _ h
  have htail : q.tokens.toList.drop (idx+2) = p.tokens.toList.drop (idx+2) ++ [v] := by
    rw [hvt]
    unfold scanValuePrepare
    simp only [hk,hnf,Bool.not_false,↓reduceIte]
    split
    · simp only [htok,hkey,hadkey,idx,Array.toList_setIfInBounds]
      rw [List.drop_append_of_le_length (by simpa using hi),
          List.drop_set_of_lt (by omega),List.drop_set_of_lt (by omega)]
    · simp only [htok,hkey,hadkey,idx,Array.toList_setIfInBounds]
      rw [List.drop_append_of_le_length (by simpa using hi),List.drop_set_of_lt (by omega)]
  have hflatQ : ∀ t ∈ q.tokens.toList.drop (idx+2), w t = 0 := by
    rw [htail]
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hflat t ht
    · obtain rfl : t = v := by simpa using ht
      simp [w,hvv,L4YAML.Proofs.BlockBalance.wt]
  have he : replay q.tokens = replayL (q.tokens.toList.take (idx+2)) := by
    rw [replay_eq]
    calc
      replayL q.tokens.toList = replayL (q.tokens.toList.take (idx+2) ++ q.tokens.toList.drop (idx+2)) :=
        congrArg replayL (List.take_append_drop (idx+2) q.tokens.toList).symm
      _ = replayL (q.tokens.toList.take (idx+2)) := replayL_flat _ _ hflatQ
  have howner := resolved_owner_replay path step hpre hf h hk
  rwa [he] at howner


/-- The actual positioned key marker is the second saved slot, even
when the map opener is installed in the first slot simultaneously. -/
lemma resolved_key_token {p q : ScannerState}
    (h : scanValue p = .ok q) (hf : p.inFlow = false)
    (hk : (scanValueClearKey p).simpleKey.possible = true)
    (hb : p.simpleKey.tokenIndex+1 < p.tokens.size) :
    q.tokens[p.simpleKey.tokenIndex+1]? =
      some ⟨p.simpleKey.pos,.key,p.simpleKey.pos⟩ := by
  have hkey := scanValueClearKey_keeps p hk
  have hnf : (scanValueClearKey p).inFlow = false :=
    (scanValueClearKey_sameLine_reads p).2.2.2.1.trans hf
  rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ h]
  unfold scanValuePrepare
  simp only [hk,hnf,Bool.not_false,↓reduceIte]
  split
  · simp only [ScannerState.emit,scanValueClearKey_preserves_tokens,hkey]
    rw [Array.getElem?_push_lt (by simpa using hb)]
    simp [Array.getElem?_setIfInBounds,hb,Array.size_setIfInBounds]
  · simp only [ScannerState.emit,scanValueClearKey_preserves_tokens,hkey]
    rw [Array.getElem?_push_lt (by simpa using hb)]
    simp [Array.getElem?_setIfInBounds,hb]



end L4YAML.Tests.Guards.ImplicitValueGate
