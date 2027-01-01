module
public import L4YAML.Proofs.GrammarEquivalence.ValueStampPersistence

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.BlockOpeningFollower
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.LineBoundClosure
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueStampPersistence
namespace L4YAML.Tests.Guards.BlockStartOrigin
set_option maxHeartbeats 5000000

lemma start_from_append {a b : Array PT} {L : List YamlToken}
    (he : toks b = toks a ++ L) (hn : ∀ t ∈ L, ¬ IsStart t)
    {j : Nat} (hj : j < b.size) (hs : IsStart b[j].val) :
    ∃ ha : j < a.size, b[j].val = a[j].val := by
  by_cases ha : j < a.size
  · refine ⟨ha,?_⟩
    have eq := congrArg (fun l : List YamlToken => l[j]?) he
    rw [List.getElem?_append_left (by simpa [toks] using ha)] at eq
    simp only [toks,List.getElem?_map,Array.getElem?_toList,
      Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem ha,Option.map_some] at eq
    exact Option.some.inj eq
  · have eq := congrArg (fun l : List YamlToken => l[j]?) he
    rw [List.getElem?_append_right (by simpa [toks] using Nat.le_of_not_lt ha)] at eq
    simp only [toks,List.getElem?_map,Array.getElem?_toList,Array.getElem?_eq_getElem hj,
      Option.map_some,List.length_map,Array.length_toList] at eq
    exact (hn _ (List.mem_of_getElem? eq.symm) hs).elim

lemma structural_start_old {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural p c = .ok (some q))
    {j : Nat} (hj : j < q.tokens.size) (hs : IsStart q.tokens[j].val) :
    ∃ hp : j < p.tokens.size, q.tokens[j].val = p.tokens[j].val := by
  rcases structural_elim h with ⟨_,_,rfl⟩ | he | hd
  · obtain ⟨E,hE,hall⟩ := unwindIndents_vals p (-1)
    have ht := (scanDocumentStart_fields p).1
    rw [hE,List.append_assoc] at ht
    apply start_from_append ht ?_ hj hs
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [hall t hm]; simp [IsStart]
    · obtain rfl : t = .documentStart := by simpa using hm
      simp [IsStart]
  · obtain ⟨E,hE,hall⟩ := unwindIndents_vals p (-1)
    have ht := (scanDocumentEnd_fields _ _ he).1
    rw [hE,List.append_assoc] at ht
    apply start_from_append ht ?_ hj hs
    intro t hm
    rcases List.mem_append.mp hm with hm | hm
    · rw [hall t hm]; simp [IsStart]
    · obtain rfl : t = .documentEnd := by simpa using hm
      simp [IsStart]
  · rcases (scanDirective_fields _ _ hd).1 with he | ⟨t,ht,hdir⟩
    · apply start_from_append (L := []) (by simpa [vals] using he) (by simp) hj hs
    · apply start_from_append ht ?_ hj hs
      intro u hm hu
      obtain rfl : u = t := by simpa using hm
      rcases hu with hu | hu <;> rw [hu] at hdir <;> cases hdir

lemma flow_start_old {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators p c = .ok (some q))
    {j : Nat} (hj : j < q.tokens.size) (hs : IsStart q.tokens[j].val) :
    ∃ hp : j < p.tokens.size, q.tokens[j].val = p.tokens[j].val := by
  obtain ⟨t,ht,hm⟩ := L4YAML.Tests.Guards.FlowPropertyTransport.flow_push_mark h
  apply start_from_append ht ?_ hj hs
  intro u hu hstart
  obtain rfl : u = t := by simpa using hu
  rcases hstart with he | he <;> rw [he] at hm <;> simp [L4YAML.Proofs.FlowReplay.isBracket] at hm

lemma content_start_old {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent p c = .ok q)
    {j : Nat} (hj : j < q.tokens.size) (hs : IsStart q.tokens[j].val) :
    ∃ hp : j < p.tokens.size, q.tokens[j].val = p.tokens[j].val := by
  obtain ⟨t,ht,hplain⟩ := L4YAML.Proofs.FlowReplay.dispatchContent_pushPlain p c q h
  apply start_from_append ht ?_ hj hs
  intro u hu hstart
  obtain rfl : u = t := by simpa using hu
  rcases hstart with he | he <;> rw [he] at hplain <;> cases hplain

/-- Newly made block start at a source position (old slot insertion or
new append) always comes from an actual depth-zero block dispatch at
that line. -/
lemma new_block_origin {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (step : scanNextToken s = .ok (some q)) {j : Nat} (hj : j < q.tokens.size)
    (hstart : IsStart q.tokens[j].val)
    (hnot : ∀ hi : j < s.tokens.size, ¬ IsStart s.tokens[j].val) :
    ∃ p c, scanNextToken_preprocess s = .ok (some (p,c)) ∧
      scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some q) ∧
      p.inFlow = false ∧ q.tokens[j].pos.line = p.line := by
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
  have hnotP : ∀ hi : j < p.tokens.size, ¬ IsStart p.tokens[j].val := by
    intro hi hs
    by_cases hsi : j < s.tokens.size
    · have he := hP.old j hsi
      rw [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hsi] at he
      rw [Option.some.inj he] at hs
      exact hnot hsi hs
    · obtain ⟨t,he,hv,_⟩ := hP.mid (by omega) hi
      rw [Array.getElem?_eq_getElem hi] at he
      rw [Option.some.inj he] at hs
      rcases hv with he | he <;> rw [he] at hs <;> simp [IsStart] at hs
  have hBms : Bms p q ∧ q.tokens[j].pos.line = p.line := by
    by_cases hold : j < p.tokens.size
    · rcases hD.old j hold with he | ⟨hp,t,he,ht⟩
      · rw [Array.getElem?_eq_getElem hj,Array.getElem?_eq_getElem hold] at he
        rw [Option.some.inj he] at hstart
        exact (hnotP hold hstart).elim
      · rw [Array.getElem?_eq_getElem hj] at he
        have he' := Option.some.inj he
        rw [he'] at hstart
        rcases ht with ⟨ht,_⟩ | ⟨ht,_,hl,hb⟩
        · simp [ht,IsStart] at hstart
        · exact ⟨hb,by rw [he']; exact hl⟩
    · rcases hD.kind with ⟨hm,hm2⟩ | ⟨_,_,hb⟩
      · have hs : BlockStartAt q.tokens j := by
          unfold BlockStartAt valAt
          rw [Array.getElem?_eq_getElem hj]
          simpa [IsStart] using hstart
        exact (marker_new hm2 (by omega) hj hs).elim
      · have hs : BlockStartAt q.tokens j := by
          unfold BlockStartAt valAt
          rw [Array.getElem?_eq_getElem hj]
          simpa [IsStart] using hstart
        obtain ⟨_,hbs,_,_⟩ := hb j (by omega) hs
        exact ⟨hbs,hD.new j q.tokens[j] (by omega) (by simp [Array.getElem?_eq_getElem hj])⟩
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have had : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  refine ⟨p,c,hpre,?_,hBms.1.1,hBms.2⟩
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · obtain ⟨hp,he⟩ := structural_start_old hstr hj hstart
    exact (hnotP hp (he ▸ hstart)).elim
  · obtain ⟨hp,he⟩ := flow_start_old hflow hj hstart
    have hp' : j < p.tokens.size := by rwa [had] at hp
    have e : q.tokens[j]!.val = (adOf p).tokens[j]!.val := by
      rw [getElem!_pos q.tokens j hj,getElem!_pos (adOf p).tokens j hp]; exact he
    rw [had,getElem!_pos q.tokens j hj,getElem!_pos p.tokens j hp'] at e
    exact (hnotP hp' (e ▸ hstart)).elim
  · exact hblock
  · obtain ⟨hp,he⟩ := content_start_old hcontent hj hstart
    have hp' : j < p.tokens.size := by rwa [had] at hp
    have e : q.tokens[j]!.val = (adOf p).tokens[j]!.val := by
      rw [getElem!_pos q.tokens j hj,getElem!_pos (adOf p).tokens j hp]; exact he
    rw [had,getElem!_pos q.tokens j hj,getElem!_pos p.tokens j hp'] at e
    exact (hnotP hp' (e ▸ hstart)).elim


/-- Once a block value has set the implicit-line stamp, no subsequent
block opener on that line can be created, whether it is appended or
retroactively installed at a saved slot. The bound cut marks the end of
the value producer's completed prefix. -/
lemma no_new_block_at_stamp {input : String} {start end_ : ScannerState}
    (path : ScanPrefix input start) (tail : Tail start end_)
    (hstamp : start.implicitValueLine = some start.line) :
    ∀ j (hj : j < end_.tokens.size), start.tokens.size ≤ j →
      IsStart end_.tokens[j].val → end_.tokens[j].pos.line ≠ start.line := by
  have mono (t : ScannerState) (ht : Tail start t) : start.line ≤ t.line ∧ ScanPrefix input t := by
    induction ht with
    | refl => exact ⟨Nat.le_refl _,path⟩
    | step _ h ih => exact ⟨Nat.le_trans ih.1 (step_line_le ih.2 h),.step ih.2 h⟩
  induction tail with
  | refl => intro j hj hlo; omega
  | @step a b ht h ih =>
    intro j hj hlo hs he
    have ⟨hla,hpath⟩ := mono a ht
    by_cases hold : ∃ hi : j < a.tokens.size, IsStart a.tokens[j].val
    · obtain ⟨hi,hStart⟩ := hold
      obtain ⟨hkeep,_,_,_,_,_,_,_,_⟩ := stepFacts input a b hpath h
      rcases hkeep.2 j hi with hph | ⟨_,hpos,_⟩
      · unfold valAt at hph
        rw [Array.getElem?_eq_getElem hi] at hph
        simp at hph
        rw [hph] at hStart
        simp [IsStart] at hStart
      · unfold posAt at hpos
        rw [Array.getElem?_eq_getElem hi,Array.getElem?_eq_getElem hj] at hpos
        simp at hpos
        have hline := congrArg YamlPos.line hpos
        exact ih j hi hlo hStart (hline ▸ he)
    · have hn : ∀ hi : j < a.tokens.size, ¬ IsStart a.tokens[j].val := fun hi ha => hold ⟨hi,ha⟩
      obtain ⟨p,c,hpre,hdispatch,hf,hpl⟩ := new_block_origin hpath h hj hs hn
      have hpge := preprocess_line_ge hpre
      have ha : a.line = start.line := by omega
      have hstamp' := stamp_tail_same_line path ht ha hstamp
      have hkeep := preprocess_preserves_implicitValueLine _ _ _ hpre
      have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
      have hnf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
      have hbad := (dispatchBlock_ok_sameLine_false hdispatch hnf).1
      rw [adOf_ivl,hkeep,hstamp',hadline,←hpl,he,ha] at hbad
      simp at hbad


open L4YAML.Tests.Guards.ImplicitValueGate
/-- Every successful block colon either stamps its line (implicit, including
empty implicit keys) or closes a pending explicit key on an earlier line. -/
lemma value_stamp_or_explicit {p q : ScannerState}
    (h : scanValue p = .ok q) (hf : p.inFlow = false) :
    q.implicitValueLine = some p.line ∨
      ∃ l, (scanValueClearKey p).simpleKey.possible = false ∧
        (scanValueClearKey p).explicitKeyLine = some l ∧ l ≠ p.line ∧
        (p.col : Int) = (scanValueClearKey p).explicitKeyCol := by
  cases hk : (scanValueClearKey p).simpleKey.possible with
  | true => exact .inl (resolved_value_stamp h hf hk)
  | false =>
    cases he : (scanValueClearKey p).explicitKeyLine with
    | some l =>
      by_cases hc : (p.col : Int) = (scanValueClearKey p).explicitKeyCol
      · exact .inr ⟨l,rfl,rfl,(explicit_value_owner h hf hk he).2,hc⟩
      · left
        unfold scanValue at h
        simp only [bind,Except.bind] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        split at h <;> try contradiction
        simp only [Except.ok.injEq] at h; subst h
        change (if _ then _ else some p.line) = some p.line
        simp [hf,hk,he,hc]
    | none =>
      left
      unfold scanValue at h
      simp only [bind,Except.bind] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      split at h <;> try contradiction
      simp only [Except.ok.injEq] at h; subst h
      change (if _ then _ else some p.line) = some p.line
      simp [hf,hk,he]

open L4YAML.Tests.Guards.FlowPropertyTransport
/-- If a block value is followed in the final scanner output by a block
opener on that same line, that value cannot be implicit. Its concrete
producer must be a keyless explicit value for an earlier pending key. -/
lemma same_line_block_value_explicit {input : String} {ts : Array PT}
    (h : scanFiltered input = .ok ts) {i : Nat} (hi : i+1 < ts.size)
    (hv : (ts[i]'(by omega)).val = .value) (hz : flowNesting ts i = 0)
    (hs : IsStart ts[i+1].val) (hl : (ts[i]'(by omega)).pos.line = ts[i+1].pos.line) :
    ∃ raw j v s p q c end_ l,
      scan input = .ok raw ∧ ts = raw.filter keep ∧
      FilterSite raw i j ∧ raw[j]? = some v ∧ v.val = .value ∧
      ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
      scanNextToken_preprocess s = .ok (some (p,c)) ∧ c = ':' ∧
      scanValue (adOf p) = .ok q ∧ p.inFlow = false ∧
      j+1 = q.tokens.size ∧ q.tokens[j]? = some v ∧
      Tail q end_ ∧ end_.tokens.toList <+: raw.toList ∧
      (scanValueClearKey (adOf p)).simpleKey.possible = false ∧
      (scanValueClearKey (adOf p)).explicitKeyLine = some l ∧ l ≠ v.pos.line ∧
      ((adOf p).col : Int) = (scanValueClearKey (adOf p)).explicitKeyCol := by
  obtain ⟨raw,j,v,s,p,q,c,end_,hraw,hts,hsite,hrawv,hvv,path,step,hpre,hc,hscan,hf,hend,hqv,htail,hpref,hsuffix⟩ :=
    block_value_origin h (by omega) hv hz
  have hi' : i+1 < (raw.filter keep).size := by rwa [←hts]
  obtain ⟨k,hk⟩ := filter_site raw (i+1) hi'
  have hgap := filter_gap hsite hk
  have hkk := hk.1
  have hkj := hgap.1
  have hstart : IsStart raw[k].val := by
    have hEq := hk.2.1
    rw [←hts,getElem!_pos ts (i+1) hi,getElem!_pos raw k hkk] at hEq
    rwa [←hEq]
  have hEqV := hsite.2.1
  rw [←hts,getElem!_pos ts i (by omega),getElem!_pos raw j hsite.1] at hEqV
  rw [Array.getElem?_eq_getElem hsite.1] at hrawv
  have hvEq := Option.some.inj hrawv
  have hvLine : v.pos.line = raw[k].pos.line := by
    have he := hk.2.1
    rw [←hts,getElem!_pos ts (i+1) hi,getElem!_pos raw k hkk] at he
    rw [←he,←hvEq,←hEqV,hl]
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hf
  have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  have hpeek := preprocess_peek_eq _ _ _ hpre
  have hadpeek : (adOf p).peek? = some ':' := by
    unfold adOf; split <;> exact hc ▸ hpeek
  have hqline := L4YAML.Proofs.ColFloor.scanValue_line hadpeek hscan
  have hqvline : v.pos.line = (adOf p).line := by
    have hlast : q.tokens.back? = some v := by
      rw [Array.back?_eq_getElem?,show q.tokens.size-1=j by omega]
      exact hqv
    rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hscan] at hlast
    simp [ScannerState.emit,Array.back?_push] at hlast
    rw [←hlast]
    change (scanValuePrepare (scanValueClearKey (adOf p))).line = _
    rw [(L4YAML.Proofs.ColFloor.scanValuePrepare_fields _).1,
      (scanValueClearKey_sameLine_reads (adOf p)).2.1]
  rcases value_stamp_or_explicit hscan hadf with hstamp | ⟨l,he1,he2,he3,he4⟩
  · exfalso
    have hqstamp : q.implicitValueLine = some q.line := by rwa [hqline]
    have hki : k < end_.tokens.size := by
      by_cases hki : k < end_.tokens.size
      · exact hki
      · obtain ⟨E,he,hE⟩ := hsuffix
        have he' : raw.toList[k]? = some raw[k] := by simp [Array.getElem?_toList,Array.getElem?_eq_getElem hkk]
        rw [he,List.getElem?_append_right (by simpa using Nat.le_of_not_lt hki)] at he'
        have hm := hE raw[k] (List.mem_of_getElem? he')
        rcases hm with hm | hm <;> rw [hm] at hstart <;> simp [IsStart] at hstart
    have hke : raw[k] = end_.tokens[k] := by
      have he := List.prefix_iff_getElem?.mp hpref k (by simpa using hki)
      rw [Array.getElem?_toList,Array.getElem?_eq_getElem hkk] at he
      exact Option.some.inj he
    have hno := no_new_block_at_stamp (.step path step) htail hqstamp k hki (by omega)
      (by rwa [←hke])
    exact hno (by rw [←hke,←hvLine,hqvline,hqline])
  · exact ⟨raw,j,v,s,p,q,c,end_,l,hraw,hts,hsite,by rw [Array.getElem?_eq_getElem hsite.1]; exact hrawv,hvv,path,step,hpre,hc,hscan,hf,hend,hqv,htail,hpref,he1,he2,by rwa [hqvline],he4⟩

end L4YAML.Tests.Guards.BlockStartOrigin
