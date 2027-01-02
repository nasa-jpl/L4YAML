module
public import L4YAML.Proofs.GrammarEquivalence.ActualBlockOwner

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.StreamShape
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.BlockOwnerSpan
open L4YAML.Tests.Guards.ActualBlockOwner
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentReplay
open L4YAML.Tests.Guards.FrozenKeyPrefix
open L4YAML.Proofs.IndentStackMono
namespace L4YAML.Tests.Guards.ActualIndentlessReceipt

def seqOpenStep (c : Int) (open_ : Bool) (t : PT) : Bool :=
  if t.val == .blockEntry && (t.pos.col : Int) == c then true
  else if (t.val == .key || t.val == .value) && (t.pos.col : Int) <= c then false
  else open_

lemma same_indent_fold (ts : Array PT) (c : Int) (n : Nat) (hn : n ≤ ts.size) :
    sameIndentSequenceOpenLoop ts c n = (ts.toList.take n).foldl (seqOpenStep c) false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : n < ts.size := by omega
    rw [sameIndentSequenceOpenLoop,ih (by omega),List.take_add_one,List.getElem?_eq_getElem (by simpa using hi)]
    simp only [List.filter_nil,Option.toList_some,List.foldl_append,List.foldl_cons,List.foldl_nil,
      Array.getElem_toList,getElem!_pos ts n hi]
    rfl

lemma seq_fold_filter (c : Int) (ts : List PT) (b : Bool) :
    (ts.filter keep).foldl (seqOpenStep c) b = ts.foldl (seqOpenStep c) b := by
  induction ts generalizing b with
  | nil => rfl
  | cons t ts ih =>
    by_cases hk : keep t = true
    · simp [hk,ih]
    · have hv : t.val = .placeholder := by simpa [keep] using hk
      simp [hk,ih,seqOpenStep,hv]

/-- The scanner's exact same-indent sequence state is a fold over the
real positioned tokens, so filtering reservations never changes it. -/
lemma same_indent_filter (ts : Array PT) (c : Int) :
    sameIndentSequenceOpen ts c = (ts.filter keep).toList.foldl (seqOpenStep c) false := by
  unfold sameIndentSequenceOpen
  rw [same_indent_fold _ _ _ (Nat.le_refl _),List.take_of_length_le (by simp),
      Array.toList_filter,seq_fold_filter]

/-- The backwards real-token search agrees with the last retained token
of the corresponding filtered prefix. -/
lemma prev_real_last (ts : Array PT) (n : Nat) (hn : n ≤ ts.size) :
    (prevRealIdx? ts n).map (fun j => ts[j]!) = ((ts.toList.take n).filter keep).getLast? := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hi : n < ts.size := by omega
    rw [prevRealIdx?,List.take_add_one,List.getElem?_eq_getElem (by simpa using hi)]
    simp only [List.filter_append,Option.toList_some,Array.getElem_toList,getElem!_pos ts n hi]
    by_cases h : ts[n].val = .placeholder
    · simp [h,keep,ih (by omega)]
    · simp [h,keep,List.getLast?_append,getElem!_pos ts n hi]

lemma not_awaited_of_last {ts : Array PT} {t : PT}
    (ht : (ts.filter keep).toList.getLast? = some t)
    (hp : t.val.isNodeProperty = false) (ho : t.val.offersNodeSlot = false) :
    nodeSlotAwaited ts = false := by
  have he := prev_real_last ts ts.size (Nat.le_refl _)
  rw [List.take_of_length_le (by simp),←Array.toList_filter,ht] at he
  unfold nodeSlotAwaited slotHolderIdx?
  cases hi : prevRealIdx? ts ts.size with
  | none => simp_all
  | some j =>
    rw [hi] at he
    simp only [Option.map_some,Option.some.injEq] at he
    simp [hi,he,hp,ho]


lemma seqOpenStep_preserve_false {t : PT} {c : Int}
    (h : t.val ≠ .blockEntry ∨ (t.pos.col : Int) ≠ c) :
    seqOpenStep c false t = false := by
  rcases h with hn | hc
  · simp [seqOpenStep,hn]
  · simp [seqOpenStep,hc]



lemma strictly_ordered_replay {input : String} {q : ScannerState} (path : ScanPrefix input q) :
    List.Pairwise (fun a b : Int × Bool => a.1 < b.1) (replay q.tokens) := by
  have hm := (bundle_of_prefix path).mono
  have hpair : List.Pairwise (fun a b : IndentEntry => a.column < b.column) q.indents.toList := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hj' : j < q.indents.size := by simpa using hj
    have hi' : i+1 < q.indents.size := by omega
    have h1 := hm i hi'
    have h2 := hm.le_last j hj' (i+1) hi' (by omega)
    simp only [Array.getElem_toList]
    omega
  have hr := (indentReplay_of_prefix path).2
  unfold IndentCols at hr
  rw [←hr]
  exact (hpair.drop (i:=1)).map (S := fun a b : Int × Bool => a.1 < b.1) (fun e : IndentEntry => (e.column,e.isSequence)) (fun _ _ h => h)

/-- At each actual block-entry marker, the scanner's entire active replay
stack is strictly ordered by columns. Any nested active frame therefore
has a strictly greater column than its enclosing mapping. -/
lemma filtered_entry_strict {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hv : ts[i].val = .blockEntry) :
    List.Pairwise (fun a b : Int × Bool => a.1 < b.1) (R ts i) := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change i < (raw.filter keep).size at hi
    change (raw.filter keep)[i].val = .blockEntry at hv
    change List.Pairwise (fun a b : Int × Bool => a.1 < b.1) (R (raw.filter keep) i)
    obtain ⟨j,hj,he,hkeep,hcount,hdepth⟩ := filter_site raw i hi
    rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hj] at he
    rw [he] at hv
    obtain ⟨old,p,q,c,hpath,hpre,hstep,hf,hb,hqsize,hqv,hprefix⟩ := raw_entry_producer hraw hj hv
    have hqpath : ScanPrefix input q := .step hpath hstep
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
    rw [hcut]
    exact strictly_ordered_replay hqpath
  · cases hs

/-- A dash inside any strictly nested parsed span cannot masquerade
as the enclosing mapping's same-column sequence entry. -/
lemma nested_entry_gt {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {a i : Nat} (hai : a ≤ i) (hi : i < ts.size)
    (hv : ts[i].val = .blockEntry) {c : Nat} {b : Bool}
    (hown : (R ts a).getLast? = some ((c : Int),b))
    (hfloor : ∀ k, a ≤ k → k ≤ i → 0 ≤ df ts a k)
    (hdepth : 0 < df ts a i) : c < ts[i].pos.col := by
  obtain ⟨extra,hR,hlen⟩ := preserves_owner hai (by omega) hfloor
  have hne : extra ≠ [] := by intro he; rw [he] at hlen; simp at hlen; omega
  obtain ⟨kind,hentry,_⟩ := filtered_entry_receipt hs hi hv
  have hpair := filtered_entry_strict hs hi hv
  rw [hR] at hpair hentry
  have htail : extra.getLast? = some ((ts[i].pos.col : Int),kind) := by
    rw [List.getLast?_append] at hentry
    have hsome : extra.getLast?.isSome = true := by cases extra <;> simp_all
    cases he : extra.getLast? with
    | none => simp [he] at hsome
    | some t => simpa [he] using hentry
  have hleft : ((c : Int),b) ∈ R ts a := List.mem_of_getLast? hown
  have hright : ((ts[i].pos.col : Int),kind) ∈ extra := List.mem_of_getLast? htail
  have hlt := (List.pairwise_append.mp hpair).2.2 _ hleft _ hright
  change (c : Int) < (ts[i].pos.col : Int) at hlt
  omega

end L4YAML.Tests.Guards.ActualIndentlessReceipt
