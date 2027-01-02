module
public import L4YAML.Proofs.GrammarEquivalence.ActualUnwindFollower
public import L4YAML.Proofs.GrammarEquivalence.RootEntryDepth

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.BlockOwnerSpan
open L4YAML.Tests.Guards.ValueOwnerReceipt
open L4YAML.Tests.Guards.LiveRootReservation
open L4YAML.Tests.Guards.RootAtomTransition
open L4YAML.Tests.Guards.FrozenKeyPrefix
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.ActualUnwindFollower
open L4YAML.Tests.Guards.ActualIndicatorSibling
open L4YAML.Tests.Guards.RootEntryDepth
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Proofs.IndentStackBase
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.PreprocessIndentStable
namespace L4YAML.Tests.Guards.ActualBlockOwner

lemma actual_colon_pending_free {s p q : ScannerState}
    (hpre : scanNextToken_preprocess s = .ok (some (p,':')))
    (hstep : scanNextToken s = .ok (some q)) (hf : p.inFlow = false) :
    p.directivesPresent = false := by
  obtain ⟨p',c',he,hkind⟩ := step_kind hstep
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hpk := preprocess_peek_eq s p ':' hpre
  have hnb := not_boundary_of_peek hpk (by decide) (by decide)
  rcases hkind with ⟨h,_,_,_⟩ | hm | ⟨_,hflow⟩ | ⟨_,hI⟩ | ⟨_,_,hC⟩
  · cases h
  · rcases hm with ⟨hs,_⟩ | ⟨he,_⟩
    · simp [atDocumentBoundary,hs] at hnb
    · simp [atDocumentBoundary,he] at hnb
  · assumption
  · exact hI.1
  · exact hC.1

/-- Every actual block-context colon is owned by a real mapping, either
the retrospectively resolved live key or an explicit pending key. -/
lemma actual_value_top {input : String} {s p q : ScannerState}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,':')))
    (hstep : scanNextToken s = .ok (some q)) (hf : p.inFlow = false)
    (hv : scanValue (adOf p) = .ok q) :
    ∃ col : Nat, q.indents.back? = some ⟨(col : Int),false⟩ := by
  by_cases hk : (scanValueClearKey (adOf p)).simpleKey.possible = true
  · exact ⟨p.simpleKey.pos.col,resolved_owner_at_preprocess path hpre hf hv hk⟩
  · have hpf : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using hf
    have hp := base_prepared (live_base_of_prefix path) hpre (actual_colon_pending_free hpre hstep hf) hpf
    have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
    have hadp : (adOf p).simpleKey.possible = true := by unfold adOf; split <;> exact hp
    cases he : (adOf p).explicitKeyLine with
    | none =>
      have hclear := scanValueClearKey_id_of_ek_none he
      exact (hk (by rw [hclear]; exact hadp)).elim
    | some l =>
      have hmark : (scanValueClearKey (adOf p)).explicitKeyLine = some l :=
        (L4YAML.Proofs.ExplicitKeyCoupling.scanValueClearKey_preserves_explicitKeyLine _).trans he
      exact ⟨(adOf p).col,(explicit_value_owner hv hadf (by simpa using hk) hmark).1⟩

/-- At every actual value marker the final filtered replay has a mapping
at its top. This is a token-consumer fact, not an inference from spelling. -/
lemma filtered_value_owner {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hv : ts[i].val = .value) (hf : flowNesting ts i = 0) :
    ∃ col : Nat, (R ts i).getLast? = some ((col : Int),false) := by
  obtain ⟨raw,j,v,s,p,q,c,end_,hraw,hts,hj,hvget,hvv,hpath,hstep,hpre,rfl,hscan,hf',hjlast,hqv,htail,hprefix,hcut⟩ :=
    value_owner_cut hs hi hv hf
  obtain ⟨col,howner⟩ := actual_value_top hpath hpre hstep hf' hscan
  exact ⟨col,by rw [hcut]; exact map_top_replay (.step hpath hstep) howner⟩

lemma entry_producer {input : String} {s : ScannerState} (path : ScanPrefix input s)
    {j : Nat} (hj : j < s.tokens.size) (hv : s.tokens[j].val = .blockEntry) :
    ∃ old p q c, ScanPrefix input old ∧
      scanNextToken_preprocess old = .ok (some (p,c)) ∧ scanNextToken old = .ok (some q) ∧
      (adOf p).inFlow = false ∧ scanBlockEntry (adOf p) = .ok q ∧
      q.tokens.size = j+1 ∧ q.tokens[j]!.val = .blockEntry := by
  induction path with
  | seed =>
    have he : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
      unfold scanSeed; split
      · exact consumeBOM_preserves_tokens _
      · rfl
    have hj0 : j = 0 := by rw [he] at hj; simp [ScannerState.emit,ScannerState.mk'] at hj; omega
    subst j; simp [he,ScannerState.emit,ScannerState.mk'] at hv
  | @step old q path hstep ih =>
    by_cases hOld : j < old.tokens.size
    · have hv' : old.tokens[j].val = .blockEntry := by
        rcases (step_slots path hstep).2 j hOld with he | ⟨_,he | he⟩
        · rwa [he] at hv
        · rw [he] at hv; cases hv
        · rw [he] at hv; cases hv
      exact ih hOld hv'
    · obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path hstep
      have hnew : p.tokens.size ≤ j := by
        by_cases hp : p.tokens.size ≤ j
        · exact hp
        · have hpi : j < p.tokens.size := by omega
          obtain ⟨t,ht,hv',_⟩ := hP.mid (by omega : old.tokens.size ≤ j) hpi
          have hslots := disp_slots hD (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre (fn_inv_of_prefix path).2.2)
          rcases hslots.2 j hpi with he | ⟨_,he | he⟩
          · rw [Array.getElem?_eq_getElem hpi] at ht
            rw [he,Option.some.inj ht] at hv
            rcases hv' with h | h <;> rw [h] at hv <;> cases hv
          · rw [he] at hv; cases hv
          · rw [he] at hv; cases hv
      obtain ⟨hf,hb,hlast⟩ := new_entry_producer hpre hstep hnew hj hv
      exact ⟨old,p,q,c,path,hpre,hstep,hf,hb,hlast.symm,by rwa [getElem!_pos q.tokens j hj]⟩

lemma raw_entry_producer {input : String} {raw : Array PT} (hs : scan input = .ok raw)
    {j : Nat} (hj : j < raw.size) (hv : raw[j].val = .blockEntry) :
    ∃ old p q c, ScanPrefix input old ∧
      scanNextToken_preprocess old = .ok (some (p,c)) ∧ scanNextToken old = .ok (some q) ∧
      (adOf p).inFlow = false ∧ scanBlockEntry (adOf p) = .ok q ∧
      q.tokens.size = j+1 ∧ q.tokens[j]!.val = .blockEntry ∧
      q.tokens.toList <+: raw.toList := by
  have hscan := hs
  change scanLoop (scanSeed input) ((input.utf8ByteSize+1)*4) = .ok raw at hscan
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) hscan
  by_cases hOld : j < s.tokens.size
  · have hv' : s.tokens[j].val = .blockEntry := by
      have he' : s.tokens[j]? = raw[j]? := by
        rw [←Array.getElem?_toList,←Array.getElem?_toList,he,
          List.getElem?_append_left (by simpa using hOld)]
      rw [Array.getElem?_eq_getElem hOld,Array.getElem?_eq_getElem hj] at he'
      rwa [Option.some.inj he']
    obtain ⟨old,p,q,c,hpath,hpre,hstep,hf,hb,hsize,hqv⟩ := entry_producer path hOld hv'
    have hqpath : ScanPrefix input q := .step hpath hstep
    have hqf : q.inFlow = false := by unfold ScannerState.inFlow at hf ⊢; rwa [scanBlockEntry_preserves_flowLevel _ _ hb]
    have hqa := scanBlockEntry_simpleKeyAllowed hb
    obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hs
    obtain ⟨_,hkeep⟩ := rearmed_final_prefix hqpath hqf hqa hscan
    have hp : q.tokens.toList <+: raw.toList := by
      apply List.prefix_iff_getElem?.mpr
      intro k hk
      have hk' : k < q.tokens.size := by simpa using hk
      rw [Array.getElem?_toList,hkeep k hk',Array.getElem?_eq_getElem hk']; rfl
    exact ⟨old,p,q,c,hpath,hpre,hstep,hf,hb,hsize,hqv,hp⟩
  · have hget : raw.toList[j]? = some raw[j] := by simp [Array.getElem?_eq_getElem hj]
    rw [he,List.getElem?_append_right (by simpa using Nat.le_of_not_lt hOld)] at hget
    rcases hE _ (List.mem_of_getElem? hget) with h | h <;> rw [h] at hv <;> cases hv

lemma block_entry_top {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : (adOf p).inFlow = false) (h : scanBlockEntry (adOf p) = .ok q) :
    ∃ b : Bool, q.indents.back? = some ⟨(p.col : Int),b⟩ ∧
      (b = false → p.tokens.push ⟨p.currentPos,.blockEntry,p.currentPos⟩ = q.tokens ∧
        (nodeSlotAwaited p.tokens = true ∨ sameIndentSequenceOpen p.tokens (p.col : Int) = true)) := by
  have hnf : p.inFlow = false := by unfold adOf at hf; split at hf <;> exact hf
  have hB := bundle_of_prefix path
  have hfloor := L4YAML.Proofs.ColFloor.preprocessFloor hB.cf hB.base p c hpre hnf
  have hi := scanBlockEntry_indents hf h
  have hadc : (adOf p).col = p.col := by unfold adOf; split <;> rfl
  have hadI : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
  have hadi : (adOf p).currentIndent = p.currentIndent := by unfold adOf; split <;> rfl
  rw [hi]
  unfold pushSequenceIndent
  rw [hadc,hadi]
  split
  · exact ⟨true,by simp [ScannerState.emit,Array.back?_push],by simp⟩
  · rename_i hle
    have hcol : (p.col : Int) = p.currentIndent := by omega
    cases hback : p.indents.back? with
    | none =>
      have hci : p.currentIndent = -1 := by simp [ScannerState.currentIndent,hback]
      omega
    | some e =>
      have he : e.column = (p.col : Int) := by rw [hcol]; simp [ScannerState.currentIndent,hback]
      cases eb : e.isSequence with
      | true =>
        exact ⟨true,by rw [hadI,hback]; cases e; simp_all,by simp⟩
      | false =>
        have hmap : atMappingIndent (adOf p) = true := by
          simp [atMappingIndent,hadI,hback,eb,hadc,he]
        have ht := scanBlockEntry_tokens _ _ h
        have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
        have hadp : (adOf p).currentPos = p.currentPos := by unfold adOf; split <;> rfl
        refine ⟨false,by rw [hadI,hback]; cases e; simp_all,fun _ => ?_⟩
        have hv : scanBlockEntryValidate (adOf p) = .ok () := by
          unfold scanBlockEntry at h
          simp only [bind,Except.bind,hf,Bool.not_false,↓reduceIte] at h
          split at h
          · contradiction
          · split at h
            · contradiction
            · split at h
              · contradiction
              · rename_i u hu
                cases u
                exact hu
        have hs : nodeSlotAwaited (adOf p).tokens = true ∨ sameIndentSequenceOpen (adOf p).tokens ((adOf p).col : Int) = true := by
          unfold scanBlockEntryValidate at hv
          simp only [hmap,Bool.true_and] at hv
          by_cases hslot : nodeSlotAwaited (adOf p).tokens = true
          · exact .inl hslot
          · have hh : nodeSlotAwaited (adOf p).tokens = false := by simpa using hslot
            by_cases heq : sameIndentSequenceOpen (adOf p).tokens ((adOf p).col : Int) = true
            · exact .inr heq
            · have hseq : sameIndentSequenceOpen (adOf p).tokens ((adOf p).col : Int) = false := by simpa using heq
              simp [hh,hseq] at hv
        refine ⟨?_,?_⟩
        · rw [ht]; simp [hf,pushSequenceIndent,hadc,hadi,hle,ScannerState.emit,hadt,hadp]
        · rwa [hadt,hadc] at hs

lemma typed_top_replay {input : String} {q : ScannerState} {col : Nat} {b : Bool}
    (path : ScanPrefix input q) (ht : q.indents.back? = some ⟨(col : Int),b⟩) :
    (replay q.tokens).getLast? = some ((col : Int),b) := by
  have hrep := indentReplay_of_prefix path
  let e : IndentEntry := ⟨(col : Int),b⟩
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

lemma scan_entry_last_pos {p q : ScannerState} (h : scanBlockEntry (adOf p) = .ok q)
    (hf : (adOf p).inFlow = false) :
    q.tokens.back? = some ⟨p.currentPos,.blockEntry,p.currentPos⟩ := by
  rw [scanBlockEntry_tokens _ _ h]
  simp only [hf,Bool.not_false,↓reduceIte,ScannerState.emit,Array.back?_push]
  unfold pushSequenceIndent
  split
  · unfold adOf; split <;> rfl
  · unfold adOf; split <;> rfl

/-- The exact filtered block entry cut and its original column and type,
including the two alternatives that authorize an indentationless sequence. -/
lemma filtered_entry_receipt {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size) (hv : ts[i].val = .blockEntry) :
    ∃ b : Bool, (R ts i).getLast? = some ((ts[i].pos.col : Int),b) ∧
    (b = false → ∃ p : ScannerState, (p.tokens.filter keep).toList = ts.toList.take i ∧
      p.col = ts[i].pos.col ∧
      (nodeSlotAwaited p.tokens = true ∨ sameIndentSequenceOpen p.tokens (p.col : Int) = true)) := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change i < (raw.filter keep).size at hi
    change (raw.filter keep)[i].val = .blockEntry at hv
    change ∃ b : Bool, (R (raw.filter keep) i).getLast? = some (((raw.filter keep)[i].pos.col : Int),b) ∧
      (b = false → ∃ p : ScannerState, (p.tokens.filter keep).toList = (raw.filter keep).toList.take i ∧
        p.col = (raw.filter keep)[i].pos.col ∧
        (nodeSlotAwaited p.tokens = true ∨ sameIndentSequenceOpen p.tokens (p.col : Int) = true))
    obtain ⟨j,hj,he,hkeep,hcount,hdepth⟩ := filter_site raw i hi
    rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hj] at he
    rw [he] at hv
    obtain ⟨old,p,q,c,hpath,hpre,hstep,hf,hb,hqsize,hqv,hprefix⟩ := raw_entry_producer hraw hj hv
    obtain ⟨b,howner,hmap⟩ := block_entry_top hpath hpre hf hb
    have hqpath : ScanPrefix input q := .step hpath hstep
    have hlast := scan_entry_last_pos hb hf
    rw [Array.back?_eq_getElem?,show q.tokens.size-1=j by omega] at hlast
    have hrawj : raw[j]? = some ⟨p.currentPos,.blockEntry,p.currentPos⟩ := by
      have hh := List.prefix_iff_getElem?.mp hprefix j (by simp; omega)
      have hqj : j < q.tokens.size := by omega
      rw [Array.getElem?_eq_getElem hqj] at hlast
      rw [←Array.getElem?_toList,hh,Array.getElem_toList,Option.some.inj hlast]
    have hcol : raw[j].pos.col = p.col := by
      rw [Array.getElem?_eq_getElem hj] at hrawj
      rw [Option.some.inj hrawj]
      rfl
    obtain ⟨rest,hrest⟩ := hprefix
    have hEq : raw.toList.take (j+1) = q.tokens.toList := by
      rw [←hrest,←hqsize,←Array.length_toList,List.take_left]
    have hkeepJ : keep raw.toList[j] = true := by rw [getElem!_pos raw j hj] at hkeep; exact hkeep
    have hn : ((raw.toList.take (j+1)).filter keep).length = i+1 := by
      change countBefore raw.toList keep (j+1) = i+1
      rw [count_succ_true raw.toList keep j (by simpa using hj) hkeepJ,←hcount]
    obtain ⟨rem,hrem⟩ := (List.take_prefix (j+1) raw.toList).filter keep
    have hcut : R (raw.filter keep) (i+1) = replay q.tokens := by
      rw [R,Array.toList_filter,←hrem,←hn,List.take_left,replay_filter,hEq,←replay_eq]
    have hr : R (raw.filter keep) (i+1) = R (raw.filter keep) i := by
      rw [R_succ hi]; simp [act,he,hv]
    rw [hr] at hcut
    refine ⟨b,?_,?_⟩
    · rw [hcut,he,hcol]; exact typed_top_replay hqpath howner
    · intro hb'
      obtain ⟨hqt,hv'⟩ := hmap hb'
      have hpqsize : p.tokens.size = j := by
        have h := congrArg Array.size hqt
        simp [hqsize] at h; omega
      have hpr : raw.toList.take j = p.tokens.toList := by
        rw [←hrest,←hqt,Array.toList_push,←hpqsize,←Array.length_toList,List.append_assoc,List.take_left]
      obtain ⟨rem',hrem'⟩ := (List.take_prefix j raw.toList).filter keep
      have hpfilter : (p.tokens.filter keep).toList = (raw.filter keep).toList.take i := by
        rw [Array.toList_filter,Array.toList_filter,←hrem',hcount]
        change p.tokens.toList.filter keep = (((raw.toList.take j).filter keep) ++ rem').take ((raw.toList.take j).filter keep).length
        rw [List.take_left,hpr]
      exact ⟨p,hpfilter,by rw [he,hcol],hv'⟩
  · cases hs

end L4YAML.Tests.Guards.ActualBlockOwner
