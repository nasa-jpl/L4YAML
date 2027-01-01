module
public import L4YAML.Proofs.GrammarEquivalence.ActualIndicatorSibling

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerAllowDirectives
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.ActualBlockTopLanding
open L4YAML.Tests.Guards.ActualSiblingPair
open L4YAML.Tests.Guards.ActualFlowSibling
open L4YAML.Tests.Guards.ActualPropertySibling
open L4YAML.Tests.Guards.ActualIndicatorSibling
open L4YAML.Tests.Guards.FrozenKeyPrefix
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.DispatchRootEnd
open L4YAML.Tests.Guards.RootAtomTransition
open L4YAML.Tests.Guards.RootAtomProducer
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.DanglingContentRelay
namespace L4YAML.Tests.Guards.ActualAtomFollower

def AtomDelimiter (t : Option YamlToken) : Prop :=
  t = some .blockEnd ∨ t = some .key ∨ t = some .value ∨
  t = some .blockEntry ∨ t = some .documentStart ∨
  t = some .documentEnd ∨ t = some .streamEnd

def atCut (raw : Array PT) (i : Nat) :=
  L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (countBefore raw.toList keep i)

/-- A raw appended prefix can be read through the final frozen slots. -/
lemma prefix_head {b raw : Array PT} {pre rest : List PT} {t : PT}
    (h : b.toList = pre ++ t::rest)
    (hkeep : ∀ j, j < b.size → raw[j]? = b[j]?) :
    raw[pre.length]? = some t := by
  have hsize := congrArg List.length h
  simp at hsize
  rw [hkeep _ (by omega),←Array.getElem?_toList,h,List.getElem?_append_right (by omega)]
  simp

lemma unwind_head {b raw a : Array PT} {E : List PT} {t : PT}
    (h : b.toList = a.toList ++ E ++ [t])
    (hkeep : ∀ j, j < b.size → raw[j]? = b[j]?)
    (hE : ∀ e ∈ E, e.val = .blockEnd)
    (ht : AtomDelimiter (some t.val)) : AtomDelimiter (atCut raw a.size) := by
  cases E with
  | nil =>
    simp at h
    have he := prefix_head (pre := a.toList) h hkeep
    simp at he
    have hk : t.val ≠ .placeholder := by
      intro e
      rw [e] at ht
      rcases ht with h | h | h | h | h | h | h <;> cases h
    have hp : raw[a.size]?.any (·.val = t.val) = true := by simp [he]
    unfold atCut
    rw [filter_kept_at hp hk]; exact ht
  | cons e E =>
    have he := prefix_head (pre := a.toList) (t := e) (by simpa [List.append_assoc] using h) hkeep
    simp at he
    have hp : raw[a.size]?.any (·.val = .blockEnd) = true := by simp [he,hE e (by simp)]
    exact .inl (filter_kept_at hp (by decide))

/-- A marker after the two saved placeholders emits the first closing
block or its own document marker. The actual final prefix is frozen. -/
lemma marker_follower {b raw a : Array PT} {E F : List PT} {u v t : PT}
    (h : b.toList = a.toList ++ E ++ [u,v] ++ F ++ [t])
    (hkeep : ∀ j, j < b.size → raw[j]? = b[j]?)
    (hE : ∀ e ∈ E, e.val = .blockEnd) (hF : ∀ e ∈ F, e.val = .blockEnd)
    (hu : u.val = .placeholder) (hv : v.val = .placeholder)
    (ht : AtomDelimiter (some t.val)) : AtomDelimiter (atCut raw a.size) := by
  cases E with
  | cons e E =>
    have he := prefix_head (pre := a.toList) (t := e) (by simpa [List.append_assoc] using h) hkeep
    simp at he
    have hp : raw[a.size]?.any (·.val = .blockEnd) = true := by simp [he,hE e (by simp)]
    exact .inl (filter_kept_at hp (by decide))
  | nil =>
    simp at h
    have h0 := prefix_head (pre := a.toList) (t := u) (by simpa [List.append_assoc] using h) hkeep
    simp at h0
    have h1 := prefix_head (pre := a.toList ++ [u]) (t := v) (by simpa [List.append_assoc] using h) hkeep
    have hp : raw[a.size]?.any (·.val = .placeholder) = true := by simpa [h0,hu]
    have hp' : raw[a.size+1]?.any (·.val = .placeholder) = true := by
      have hh : raw[a.size+1]? = some v := by simpa using h1
      simp [hh,hv]
    have hc : countBefore raw.toList keep (a.size+2) = countBefore raw.toList keep a.size := by
      rw [show a.size+2=a.size+1+1 by omega,filter_skip_placeholder hp',filter_skip_placeholder hp]
    cases F with
    | nil =>
      have h2 := prefix_head (pre := a.toList ++ [u,v]) (t := t) (by simpa [List.append_assoc] using h) hkeep
      have hh : raw[a.size+2]? = some t := by simpa using h2
      have hreal : t.val ≠ .placeholder := by
        intro e; rw [e] at ht
        rcases ht with h | h | h | h | h | h | h <;> cases h
      have hcut : raw[a.size+2]?.any (·.val = t.val) = true := by simp [hh]
      have he := filter_kept_at hcut hreal
      rw [hc] at he
      unfold atCut; rw [he]; exact ht
    | cons e F =>
      have h2 := prefix_head (pre := a.toList ++ [u,v]) (t := e) (by simpa [List.append_assoc] using h) hkeep
      have hh : raw[a.size+2]? = some e := by simpa using h2
      have hcut : raw[a.size+2]?.any (·.val = .blockEnd) = true := by simp [hh,hF e (by simp)]
      have he := filter_kept_at hcut (by decide)
      rw [hc] at he
      exact .inl he

lemma rearmed_marker_follower {input : String} {raw : Array PT}
    {s p q : ScannerState} {c : Char} (path : ScanPrefix input s)
    (hraw : scan input = .ok raw) (hf : s.flowLevel = 0)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) (ha : p.simpleKeyAllowed = true)
    (hm : L4YAML.Proofs.Serialization.TraceOf.StreamBridge.MarkerStep p q) : AtomDelimiter (atCut raw s.tokens.size) := by
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hpre,hf]; rfl
  obtain ⟨E,hT,hE,_,_,_⟩ := fresh_block_slots hpre hnf ha
  have hqpath := ScanPrefix.step path hstep
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix hqpath hraw
  obtain ⟨F,t,hQt,hF,hval,hdisp⟩ :
      ∃ F t, q.tokens.toList = p.tokens.toList ++ F ++ [t] ∧
        (∀ e ∈ F, e.val = .blockEnd) ∧ (t.val = .documentStart ∨ t.val = .documentEnd) ∧
        (q = scanDocumentStart p ∨ scanDocumentEnd p = .ok q) := by
    rcases hm with ⟨_,rfl⟩ | ⟨_,h⟩
    · obtain ⟨F,t,ht,hE,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentStart_tokens p
      exact ⟨F,t,ht,hE,.inl hv,.inl rfl⟩
    · obtain ⟨F,t,ht,hE,hv⟩ := L4YAML.Proofs.Serialization.TraceOf.DocBridge.scanDocumentEnd_tokens p q h
      exact ⟨F,t,ht,hE,.inr hv,.inr h⟩
  have hlast : q.tokens.back? = some t := by
    rw [show q.tokens.back? = q.tokens.toList.getLast? by simp [Array.back?,List.getLast?_eq_getElem?],hQt]
    simp
  have hfr := frozen_document_marker hqpath hlast hval hdisp
  obtain ⟨_,hkeep⟩ := frozen_scanLoop fuel q raw hqpath hfr hscan
  rw [hT] at hQt
  have ht : AtomDelimiter (some t.val) := by
    rcases hval with he | he
    · exact .inr (.inr (.inr (.inr (.inl (by rw [he])))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (by rw [he]))))))
  exact marker_follower hQt hkeep hE hF rfl rfl ht

/-- At EOF the actual successful scanner loop appends only block closes
and streamEnd, with no missing follower. -/
lemma eof_follower {input : String} {raw : Array PT} {s : ScannerState}
    (path : ScanPrefix input s) (hraw : scan input = .ok raw)
    (hend : scanNextToken s = .ok none) : AtomDelimiter (atCut raw s.tokens.size) := by
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix path hraw
  cases fuel with
  | zero => simp [scanLoop] at hscan
  | succ n =>
    unfold scanLoop at hscan
    rw [hend] at hscan
    simp only [] at hscan
    repeat' split at hscan
    all_goals try contradiction
    all_goals
      cases hscan
      obtain ⟨E,hE,hEv⟩ := unwind_toks s (-1)
      have he : ((unwindIndents s (-1)).emit .streamEnd).tokens.toList =
          s.tokens.toList ++ E ++ [⟨(unwindIndents s (-1)).currentPos,.streamEnd,(unwindIndents s (-1)).currentPos⟩] := by
        simp [ScannerState.emit,hE]
      exact unwind_head he (fun j _ => rfl) (fun t ht => (hEv t ht).1)
        (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))

lemma structural_none_at_bracket {p : ScannerState} {c : Char}
    (hf : p.inFlow = false) (hp : p.peek? = some c) (hc : c = '[' ∨ c = '{') :
    scanNextToken_dispatchStructural p c = .ok none := by
  have hnb := not_boundary_of_peek hp (by rcases hc with rfl | rfl <;> decide)
    (by rcases hc with rfl | rfl <;> decide)
  have hs : atDocumentStart p = false := by
    unfold atDocumentBoundary at hnb
    cases he : atDocumentStart p <;> simp_all
  have he : atDocumentEnd p = false := by
    unfold atDocumentBoundary at hnb
    rw [hs] at hnb; exact hnb
  rcases hc with rfl | rfl <;> simp [scanNextToken_dispatchStructural,hf,hs,he,pure,Except.pure]

/-- Every actual continuation from a completed atom in block context,
including EOF, produces a parser delimiter at the atom's old cut.
The cut is measured in the final array so retroactive keys are counted. -/
lemma actual_atom_follower {input : String} {raw : Array PT} {s : ScannerState}
    (path : ScanPrefix input s) (hraw : scan input = .ok raw)
    (hf : s.flowLevel = 0) (hn : NodeLast s) :
    AtomDelimiter (atCut raw s.tokens.size) := by
  obtain ⟨fuel,hscan⟩ := actual_scan_suffix path hraw
  cases fuel with
  | zero => simp [scanLoop] at hscan
  | succ k =>
    cases hstep : scanNextToken s with
    | error e => simp [scanLoop,hstep] at hscan
    | ok o =>
      cases o with
      | none => exact eof_follower path hraw hstep
      | some q =>
        obtain ⟨p,c,hpre,hkind⟩ := step_kind hstep
        by_cases ha : p.simpleKeyAllowed = true
        · have hpf : p.flowLevel = 0 := (preprocess_preserves_flowLevel _ _ _ hpre).trans hf
          have hnf : p.inFlow = false := by unfold ScannerState.inFlow; rw [hpf]; rfl
          rcases hkind with ⟨rfl,_,_,hdir⟩ | hm | ⟨_,hflow⟩ | ⟨hG,hI⟩ | ⟨hG,_,hC⟩
          · have hAd := nodeLast_allow_false path hn
            have hpad := (preprocess_preserves_allowDirectives _ _ _ hpre).trans hAd
            have hh := scanDirective_allowDirectives hdir
            rw [hpad] at hh; cases hh
          · exact rearmed_marker_follower path hraw hf hpre hstep ha hm
          · have hadf : (adOf p).flowLevel = 0 := by unfold adOf; split <;> exact hpf
            have hc := flow_dispatch_bracket hflow hadf
            have hs := structural_none_at_bracket hnf (preprocess_peek_eq s p c hpre) hc
            rcases actual_flow_sibling_follower path hraw hf hn hpre hstep hs hflow ha hc with h | h
            · exact .inl h
            · exact .inr (.inl h)
          · rcases dispatchBlockIndicators_indicator_of_some hI.2 with rfl | rfl | rfl
            · rcases actual_dash_question_follower path hraw hf hn hpre hstep hG hI (.inl rfl) ha with h | h
              · exact .inl h
              · exact .inr (.inr (.inr (.inl h)))
            · rcases actual_dash_question_follower path hraw hf hn hpre hstep hG hI (.inr rfl) ha with h | h
              · exact .inl h
              · exact .inr (.inl h)
            · rcases actual_rearmed_colon_follower path hraw hf hn hpre hstep hG hI ha with h | h | h
              · exact .inl h
              · exact .inr (.inl h)
              · exact .inr (.inr (.inl h))
          · rcases actual_content_sibling_follower path hraw hf hn hpre hstep hG hC ha with h | h
            · exact .inl h
            · exact .inr (.inl h)
        · have hu : p.simpleKeyAllowed = false := by simpa using ha
          exact .inr (.inr (.inl (actual_unarmed_colon_follower path hraw hf hn hpre hstep hu)))

lemma atom_nodeLast {s : ScannerState} {j : Nat} (hj : j < s.tokens.size)
    (hv : s.tokens[j].val.completesFlowValue = true) (hl : j+1 = s.tokens.size) : NodeLast s := by
  refine ⟨s.tokens[j],?_,?_⟩
  · rw [Array.back?_eq_getElem?,show s.tokens.size-1=j by omega,Array.getElem?_eq_getElem hj]
  · cases h : s.tokens[j].val <;> simp_all [YamlToken.completesFlowValue,YamlToken.isNodeBody]

/-- Trace any real atom back to its unique emission step. Placeholder
rewrites cannot create an atom or change its flow depth. -/
lemma atom_prefix_producer {input : String} {s : ScannerState} (path : ScanPrefix input s)
    {j : Nat} (hj : j < s.tokens.size) (hv : s.tokens[j].val.completesFlowValue = true)
    (hf : flowNesting s.tokens (j+1) = 0) :
    ∃ q, ScanPrefix input q ∧ q.tokens.size = j+1 ∧ NodeLast q ∧ q.flowLevel = 0 := by
  induction path with
  | seed =>
    have he : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
      unfold scanSeed; split
      · exact consumeBOM_preserves_tokens _
      · rfl
    have hj0 : j = 0 := by rw [he] at hj; simp [ScannerState.emit,ScannerState.mk'] at hj; omega
    subst j
    simp [he,ScannerState.emit,ScannerState.mk',YamlToken.completesFlowValue] at hv
  | @step old q path hstep ih =>
    by_cases hOld : j < old.tokens.size
    · have hv' : old.tokens[j].val.completesFlowValue = true := by
        rcases (step_slots path hstep).2 j hOld with he | ⟨_,he | he⟩
        · rwa [he] at hv
        · rw [he] at hv; cases hv
        · rw [he] at hv; cases hv
      have hf' : flowNesting old.tokens (j+1) = 0 := by
        rwa [depth_kept (step_depth path hstep) (j+1) (by omega)] at hf
      exact ih hOld hv' hf'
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
      have hend := new_atom_last hpre hstep hnew hj hv
      have hqflow := (fn_inv_of_prefix (.step path hstep)).2.1
      unfold FlowNestingInv at hqflow
      rw [hend,hqflow] at hf
      exact ⟨q,.step path hstep,hend.symm,atom_nodeLast hj hv hend,hf⟩

/-- Every atom in a successful raw scanner output ending outside flow is
followed by one of the exact block-context delimiters. -/
lemma raw_atom_follower_all {input : String} {raw : Array PT} (hs : scan input = .ok raw)
    {j : Nat} (hj : j < raw.size) (hv : raw[j].val.completesFlowValue = true)
    (hf : flowNesting raw (j+1) = 0) : AtomDelimiter (atCut raw (j+1)) := by
  have hscan := hs
  change scanLoop (scanSeed input) ((input.utf8ByteSize+1)*4) = .ok raw at hscan
  obtain ⟨s,E,path,hend,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) hscan
  have hp : s.tokens.toList <+: raw.toList := ⟨E,he.symm⟩
  have hsize := congrArg List.length he
  simp at hsize
  by_cases hjold : j < s.tokens.size
  · have hv' : s.tokens[j].val.completesFlowValue = true := by
      have hget : s.tokens[j]? = raw[j]? := by
        rw [←Array.getElem?_toList,←Array.getElem?_toList,he,
          List.getElem?_append_left (by simpa using hjold)]
      rw [Array.getElem?_eq_getElem hjold,Array.getElem?_eq_getElem hj] at hget
      rwa [Option.some.inj hget]
    have hf' : flowNesting s.tokens (j+1) = 0 := by
      rwa [depth_kept (prefix_depth hp) (j+1) (by omega)] at hf
    obtain ⟨q,hq,hsize,hn,hqf⟩ := atom_prefix_producer path hjold hv' hf'
    have h := actual_atom_follower hq hs hqf hn
    rwa [hsize] at h
  · have hEidx : j-s.tokens.size < E.length := by omega
    have hget : raw[j]? = E[j-s.tokens.size]? := by
      rw [←Array.getElem?_toList,he,List.getElem?_append_right (by simp;omega)]
      rfl
    rw [Array.getElem?_eq_getElem hj,List.getElem?_eq_getElem hEidx] at hget
    have hv' := hE _ (List.getElem_mem hEidx)
    rw [Option.some.inj hget] at hv
    rcases hv' with h | h <;> rw [h] at hv <;> cases hv

/-- The final parser-facing token after any completed block atom is
universally classified, without a root-depth or test-corpus premise. -/
lemma filtered_atom_follower_all {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {i : Nat} (hi : i < ts.size)
    (hv : ts[i].val.completesFlowValue = true) (hf : flowNesting ts (i+1) = 0) :
    AtomDelimiter (L4YAML.Proofs.TokenGrammar.tok ts (i+1)) := by
  unfold scanFiltered at hs
  split at hs
  · rename_i raw hraw
    cases hs
    change (raw.filter keep)[i].val.completesFlowValue = true at hv
    change flowNesting (raw.filter keep) (i+1) = 0 at hf
    change AtomDelimiter (L4YAML.Proofs.TokenGrammar.tok (raw.filter keep) (i+1))
    obtain ⟨j,hj,he,hkeep,hcount,hdepth⟩ := filter_site raw i hi
    rw [getElem!_pos (raw.filter keep) _ hi,getElem!_pos raw _ hj] at he
    rw [he] at hv
    have hkeepJ : keep raw.toList[j] = true := by rw [getElem!_pos raw j hj] at hkeep; exact hkeep
    have hc := count_succ_true raw.toList keep j (by simpa using hj) hkeepJ
    have hflRaw : flowNesting raw (j+1) = 0 := by
      unfold flowNesting at *
      have he := flowNesting_go_filter_equiv raw (j+1) (by omega) 0
      change flowNesting.go raw 0 (j+1) 0 = flowNesting.go (raw.filter keep) 0 (countBefore raw.toList keep (j+1)) 0 at he
      rw [hc,←hcount,hf] at he
      exact he
    have ha := raw_atom_follower_all hraw hj hv hflRaw
    unfold atCut at ha
    rwa [hc,←hcount] at ha
  · cases hs

end L4YAML.Tests.Guards.ActualAtomFollower
