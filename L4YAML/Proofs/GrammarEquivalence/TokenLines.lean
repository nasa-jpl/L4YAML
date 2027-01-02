module
public import L4YAML.Proofs.GrammarEquivalence.LineBoundClosure
public import L4YAML.Proofs.GrammarEquivalence.TopBlockClosure

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.LineBoundClosure
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.TopKeyTransport
namespace L4YAML.Tests.Guards.TokenLines

def OrderedLines (ts : Array PT) : Prop :=
  ∀ (i j : Nat), i ≤ j → ∀ li lj, lineAt ts i = some li → lineAt ts j = some lj → li ≤ lj

lemma lineAt_lt {ts : Array PT} {i l : Nat} (h : lineAt ts i = some l) : i < ts.size := by
  by_cases hi : i < ts.size
  · exact hi
  · unfold lineAt at h
    rw [Array.getElem?_eq_none (by omega)] at h
    cases h

lemma step_halves {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (h : scanNextToken s = .ok (some q)) : ∃ p n, Pre s p n ∧ Disp p q := by
  obtain ⟨p,c,hpre,harm⟩ := step_arms h
  obtain ⟨n,hP⟩ := pre_of hpre (fun t ht hp => prop_last path ht hp)
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  obtain ⟨spp,hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
  have hflow := L4YAML.Proofs.FlowReplay.flowInv_of_prefix path
  have hsync : FlowSync s := ⟨hflow.1.2,hflow.2.2⟩
  have hsyncP := FlowSync_preprocess s p c hpre hsync
  have hfl := preprocess_preserves_flowLevel s p c hpre
  have hpk := preprocess_peek_eq s p c hpre
  have had : (adOf p).peek? = p.peek? := by unfold adOf; split <;> rfl
  have hpk' : (adOf p).peek? = some c := had.trans hpk
  refine ⟨p,n,hP,?_⟩
  rcases harm with hstruct | hflow | hblock | ⟨_,hcontent⟩
  · rcases structural_elim hstruct with ⟨hnf,hat,rfl⟩ | he | hd
    · have hst : p.simpleKeyStack = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        rw [stack_size_eq_level hsyncP]
        simpa [ScannerState.inFlow] using hnf
      have hnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false
        (by simpa [ScannerState.inFlow,hfl] using hnf) hpre
      exact disp_docStart (docStart_line hcp hat hnic) hst
    · exact disp_docEnd he
    · exact disp_directive hd
  · exact disp_ad (disp_flow hflow)
  · apply disp_ad
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · exact disp_blockEntry hpk' e
    · exact disp_key hpk' e
    · exact disp_value hpk' e
  · exact disp_ad (disp_content hcontent)

lemma new_line {s p q : ScannerState} {n : Nat} (hp : Pre s p n) (hd : Disp p q)
    (hk : KeysOK s) {j : Nat} (hj : j < q.tokens.size) (hnew : s.tokens.size ≤ j) :
    lineAt q.tokens j = some p.line := by
  rcases slot hp hd hk hj with ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,_,t,he,hl,_⟩ | ⟨_,t,he,hl⟩
  · omega
  · omega
  · simp [lineAt,he,hl]
  · simp [lineAt,he,hl]

lemma ordered_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (h : scanNextToken s = .ok (some q)) (ho : OrderedLines s.tokens) : OrderedLines q.tokens := by
  obtain ⟨p,n,hP,hD⟩ := step_halves path h
  have hk := keysOK_of_prefix path
  obtain ⟨hkeep,hslot,_,_,_,_,_,_,_⟩ := stepFacts input s q path h
  have hold : ∀ i, i < s.tokens.size → lineAt q.tokens i = lineAt s.tokens i := by
    intro i hi
    rw [lineAt_pos,lineAt_pos]
    rcases hkeep.2 i hi with hph | ⟨_,he,_⟩
    · rw [(hslot i hi hph).2]
    · rw [he]
  intro i j hij li lj hi hj
  have hjq := lineAt_lt hj
  have hiq := lineAt_lt hi
  by_cases hjold : j < s.tokens.size
  · exact ho i j hij li lj (hold i (by omega) ▸ hi) (hold j hjold ▸ hj)
  · have hnew := new_line hP hD hk hjq (by omega)
    have hlj : lj = p.line := Option.some.inj (hj.symm.trans hnew)
    by_cases hiold : i < s.tokens.size
    · have hli := lineBound_of_prefix path i hiold li (hold i hiold ▸ hi)
      have hle := hP.line
      omega
    · have hnewi := new_line hP hD hk hiq (by omega)
      have hli : li = p.line := Option.some.inj (hi.symm.trans hnewi)
      omega

lemma ordered_seed (input : String) : OrderedLines (scanSeed input).tokens := by
  have ht : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
    unfold scanSeed; split
    · exact consumeBOM_preserves_tokens _
    · rfl
  rw [ht]
  intro i j hij li lj hi hj
  have hi' := lineAt_lt hi
  have hj' := lineAt_lt hj
  simp [ScannerState.emit,ScannerState.mk'] at hi' hj'
  have he1 : i=0 := by omega
  have he2 : j=0 := by omega
  subst i; subst j
  exact Nat.le_of_eq (Option.some.inj (hi.symm.trans hj))

lemma ordered_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    OrderedLines s.tokens := by
  induction path with
  | seed => exact ordered_seed input
  | step prev h ih => exact ordered_step prev h ih


abbrev lineLE (a b : PT) : Prop := a.pos.line ≤ b.pos.line

lemma ordered_pairwise {ts : Array PT} (h : OrderedLines ts) :
    ts.toList.Pairwise lineLE := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  have hi' : i < ts.size := by simpa using hi
  have hj' : j < ts.size := by simpa using hj
  have h1 : lineAt ts i = some ts[i].pos.line := by simp [lineAt,Array.getElem?_eq_getElem hi']
  have h2 : lineAt ts j = some ts[j].pos.line := by simp [lineAt,Array.getElem?_eq_getElem hj']
  exact h i j (by omega) _ _ h1 h2

lemma pairwise_ordered {ts : Array PT} (h : ts.toList.Pairwise lineLE) :
    OrderedLines ts := by
  intro i j hij li lj hi hj
  by_cases he : i = j
  · subst j
    exact Nat.le_of_eq (Option.some.inj (hi.symm.trans hj))
  · have hi' := lineAt_lt hi
    have hj' := lineAt_lt hj
    have hlt : i < j := by omega
    have h0 := List.pairwise_iff_getElem.mp h i j (by simpa using hi') (by simpa using hj') hlt
    unfold lineLE at h0
    simp only [Array.getElem_toList] at h0
    unfold lineAt at hi hj
    rw [Array.getElem?_eq_getElem hi'] at hi
    rw [Array.getElem?_eq_getElem hj'] at hj
    exact Nat.le_trans (Nat.le_of_eq (Option.some.inj hi).symm) (Nat.le_trans h0 (Nat.le_of_eq (Option.some.inj hj)))

lemma scanLoop_end_line {input : String} (fuel : Nat) (s : ScannerState) (ts : Array PT)
    (path : ScanPrefix input s) (h : scanLoop s fuel = .ok ts) :
    ∃ s E, ScanPrefix input s ∧ ts.toList = s.tokens.toList ++ E ∧
      ∀ t ∈ E, t.pos.line = s.line := by
  induction fuel generalizing s ts with
  | zero => simp [scanLoop] at h
  | succ n ih =>
    unfold scanLoop at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · contradiction
          · split at h
            · contradiction
            · cases h
              obtain ⟨E,h1,h2⟩ := unwind_toks s (-1)
              refine ⟨s,E ++ [⟨(unwindIndents s (-1)).currentPos,.streamEnd,(unwindIndents s (-1)).currentPos⟩],
                path,by simp [ScannerState.emit,h1],?_⟩
              intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · exact (h2 t ht).2
              · simp at ht; subst t
                exact unwindIndents_preserves_line s (-1)
    · rename_i q hq
      exact ih q ts (.step path hq) h

lemma raw_lines {input : String} {ts : Array PT} (h : scan input = .ok ts) :
    ts.toList.Pairwise lineLE := by
  change scanLoop (scanSeed input) ((input.utf8ByteSize + 1) * 4) = .ok ts at h
  obtain ⟨s,E,path,ht,hE⟩ := scanLoop_end_line _ _ _ (.seed (input := input)) h
  rw [ht,List.pairwise_append]
  refine ⟨ordered_pairwise (ordered_prefix path),?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    unfold lineLE
    rw [hE _ (List.getElem_mem hi),hE _ (List.getElem_mem hj)]; exact Nat.le_refl _
  · intro a ha b hb
    obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp ha)
    have hline : lineAt s.tokens i = some a.pos.line := by simp [lineAt,Array.getElem?_eq_getElem hi,he]
    unfold lineLE
    rw [hE _ hb]
    exact lineBound_of_prefix path i hi _ hline

lemma ordered_filtered {input : String} {ts : Array PT} (h : scanFiltered input = .ok ts) :
    OrderedLines ts := by
  apply pairwise_ordered
  unfold scanFiltered at h
  split at h
  · rename_i raw hraw
    cases h
    rw [Array.toList_filter]
    exact (raw_lines hraw).filter _
  · cases h


end L4YAML.Tests.Guards.TokenLines
