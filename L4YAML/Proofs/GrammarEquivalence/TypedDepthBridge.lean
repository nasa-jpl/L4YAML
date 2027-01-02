module
public import L4YAML.Proofs.GrammarEquivalence.TypedStackSpan
public import L4YAML.Proofs.GrammarEquivalence.TopDepthBasis
public import L4YAML.Proofs.Parser.ParserWellBehaved

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.DirectiveRuns (toks)
open L4YAML.Tests.Guards.TypedFlowClosure
open L4YAML.Tests.Guards.TopDepthBasis
namespace L4YAML.Tests.Guards.TypedDepthBridge

lemma step_length {a b : List Bool} {t : YamlToken}
    (h : checkedStep (some a) t = some b) : b.length = depthStep a.length t := by
  cases t <;> simp [checkedStep,depthStep] at h ⊢
  all_goals try (subst b; simp)
  all_goals
    obtain ⟨hLast,rfl⟩ := h
    rw [List.length_dropLast]
    have hpos : 0 < a.length := by
      cases a with
      | nil => simp at hLast
      | cons x xs => simp
    simp [hpos]

lemma prefix_exists {L : List YamlToken} (h : checked L = some []) (i : Nat) :
    ∃ st, checked (L.take i) = some st := by
  unfold checked at *
  have he : L = L.take i ++ L.drop i := (List.take_append_drop i L).symm
  rw [he,List.foldl_append] at h
  cases hh : (L.take i).foldl checkedStep (some []) with
  | none => rw [hh,fold_none] at h; cases h
  | some st => exact ⟨st,rfl⟩

lemma depth_step {ts : Array (Positioned YamlToken)} (i : Nat) (hi : i < ts.size) :
    flowNesting ts (i+1) = depthStep (flowNesting ts i) ts[i].val := by
  rw [flowNesting_split_step ts i hi, flowNesting_go_step ts i (i+1) _ hi (by omega),
    flowNesting_go_ge_target ts (i+1) (i+1) _ (by omega)]
  rfl

/-- On every prefix of a successful scan, the typed replay is defined and
its stack length agrees with the scanner/parser's existing depth measure. -/
lemma checked_prefix_depth {input : String} {ts : Array (Positioned YamlToken)}
    (h : scanFiltered input = .ok ts) (i : Nat) (hi : i ≤ ts.size) :
    ∃ st, checked ((toks ts).take i) = some st ∧ st.length = flowNesting ts i := by
  have hfull := typed_filtered h
  induction i with
  | zero =>
    exact ⟨[],rfl,by unfold flowNesting; rw [flowNesting_go_ge_target _ _ _ _ (by omega)]; rfl⟩
  | succ i ih =>
    have hlt : i < ts.size := by omega
    obtain ⟨st,he,hlen⟩ := ih (by omega)
    obtain ⟨q,hq⟩ := prefix_exists hfull (i+1)
    have hv : (toks ts)[i]? = some ts[i].val := by
      unfold toks
      rw [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hlt]
      rfl
    rw [List.take_add_one,hv] at hq
    simp only [Option.toList_some,checked_snoc,he] at hq
    refine ⟨q,?_,?_⟩
    · rw [List.take_add_one,hv]
      simp only [Option.toList_some,checked_snoc,he,hq]
    · rw [depth_step i hlt,←hlen]
      exact step_length hq

open L4YAML.Tests.Guards.TypedStackSpan

/-- Actual scanned prefixes at adjacent positions are related by one typed transition. -/
lemma prefix_step {ts : Array (Positioned YamlToken)} {i : Nat} {a b : List Bool}
    (hi : i < ts.size) (h1 : checked ((toks ts).take i) = some a)
    (h2 : checked ((toks ts).take (i+1)) = some b) :
    checkedStep (some a) ts[i].val = some b := by
  have hv : (toks ts)[i]? = some ts[i].val := by
    unfold toks
    rw [List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hi]
    rfl
  rw [List.take_add_one,hv] at h2
  simpa only [Option.toList_some,checked_snoc,h1] using h2

lemma scanned_stack_prefix {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (a n : Nat) (hb : a+n ≤ ts.size)
    (floor : ∀ i, a ≤ i → i ≤ a+n → flowNesting ts a ≤ flowNesting ts i)
    {initial : List Bool}
    (ha : checked ((toks ts).take a) = some initial)
    (hla : initial.length = flowNesting ts a) :
    ∃ final, checked ((toks ts).take (a+n)) = some final ∧
      final.take initial.length = initial ∧ final.length = flowNesting ts (a+n) := by
  induction n with
  | zero =>
    refine ⟨initial, by simpa using ha, List.take_of_length_le (Nat.le_refl _), by simpa using hla⟩
  | succ n ih =>
    obtain ⟨prev,hprev,hkeep,hplen⟩ := ih (by omega) (fun i hi hj => floor i hi (by omega))
    obtain ⟨next,hnext,hnlen⟩ := checked_prefix_depth hs (a+(n+1)) hb
    have hstep := prefix_step (ts := ts) (i := a+n) (by omega) hprev
      (by exact hnext)
    have h1 : initial.length ≤ prev.length := by rw [hla,hplen]; exact floor _ (by omega) (by omega)
    have h2 : initial.length ≤ next.length := by rw [hla,hnlen]; exact floor _ (by omega) (by omega)
    exact ⟨next,hnext,(step_floor hstep h1 h2).trans hkeep,hnlen⟩

/-- At an actual opener and any later cursor with equal depth and no lower
intermediate prefix, any actual closing token must match the opener's kind. -/
lemma scanned_matching_of_floor {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (i j : Nat) (hi : i < ts.size)
    (hj : j < ts.size) (hij : i < j) (opener closer : Bool)
    (ho : ts[i].val = if opener then .flowSequenceStart else .flowMappingStart)
    (hc : ts[j].val = if closer then .flowSequenceEnd else .flowMappingEnd)
    (same : flowNesting ts j = flowNesting ts (i+1))
    (floor : ∀ k, i+1 ≤ k → k ≤ j → flowNesting ts (i+1) ≤ flowNesting ts k) :
    opener = closer := by
  obtain ⟨outer,he,hlen⟩ := checked_prefix_depth hs i (by omega)
  obtain ⟨start,he1,hlen1⟩ := checked_prefix_depth hs (i+1) (by omega)
  have hstep := prefix_step hi he he1
  rw [ho] at hstep
  have hsEq : start = outer ++ [opener] := by
    cases opener <;> simp [checkedStep] at hstep ⊢ <;> exact hstep.symm
  obtain ⟨ending,hend,hkeep,hendlen⟩ := scanned_stack_prefix hs (i+1) (j-(i+1))
    (by omega) (fun k hk hk2 => floor k hk (by omega)) he1 hlen1
  rw [show i+1+(j-(i+1)) = j by omega] at hend hendlen
  have hlenEq : ending.length = start.length := by rw [hendlen,hlen1,same]
  have hEq : ending = start := by
    rwa [List.take_of_length_le (by omega : ending.length ≤ start.length)] at hkeep
  obtain ⟨after,hafter,-⟩ := checked_prefix_depth hs (j+1) (by omega)
  have hclose := prefix_step hj hend hafter
  rw [hEq,hsEq,hc] at hclose
  cases opener <;> cases closer <;> simp_all [checkedStep]

end L4YAML.Tests.Guards.TypedDepthBridge
