module
public import L4YAML.Proofs.GrammarEquivalence.PropertySiteFloor

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.KeySiteCoordinateReduction
open L4YAML.Tests.Guards.PropertySiteFloor
open L4YAML.Tests.Guards.ValueOwnerReceipt
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.FlowPropertyTransport
open L4YAML.Tests.Guards.FlowFollowTransport
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.TopDepthBasis
open L4YAML.Tests.Guards.TopBlockClosure
open L4YAML.Tests.Guards.PropertyIndentFloor
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.AtLevelPropertyGuard

/-- A property beginning a new node run at an open level fires the
dangling-node guard as soon as that property has been emitted. -/
lemma first_property_dangling {s q : ScannerState} {a : PT}
    (ht : q.tokens = s.tokens.push a)
    (hi : q.indents = s.indents)
    (hf : q.inFlow = false)
    (ha : a.val.isNodeProperty = true)
    (hnp : ∀ i, prevRealIdx? s.tokens s.tokens.size = some i →
      s.tokens[i]!.val.isNodeProperty = false)
    (hon : (s.indents.any fun e => e.column == (a.pos.col : Int)) = true) :
    danglingNodePos? q ≠ none := by
  have hne : a.val ≠ .placeholder := by intro h; rw [h] at ha; cases ha
  have htop : prevRealIdx? q.tokens q.tokens.size = some s.tokens.size := by
    rw [ht,Array.size_push]; exact prevRealIdx?_push_top hne
  have htp : q.tokens[s.tokens.size]!.val.isNodeProperty = true := by
    rw [ht,push_getElem!_top]; exact ha
  intro hnd
  have hoff := runStart_off_stack_of_dangling_none hf htop htp hnd
  rw [ht,propsRunStart_push_prop_of_nonprop ha hne hnp,push_getElem!_top,hi,hon] at hoff
  cases hoff

/-- A crossed property run at an open level also triggers the guard,
whether or not the run's start itself is at an open level. -/
lemma crossing_property_dangling {s : ScannerState} {st : Nat} {pred : Option Nat}
    {cross : YamlPos} (hf : s.inFlow = false)
    (hr : trailingNodeRun? s.tokens = some (st,pred))
    (hp : s.tokens[st]!.val.isNodeProperty = true)
    (hc : runLineCrossPos? s.tokens = some cross)
    (hon : (s.indents.any fun e => e.column == (cross.col : Int)) = true) :
    danglingNodePos? s ≠ none := by
  unfold danglingNodePos?
  rw [hf]
  simp only [Bool.false_eq_true,↓reduceIte,hr]
  rw [ite_eq_right (by simp [hp])]
  split
  · simp
  · split
    · simp
    · rw [runLineCrossDanglingPos?_of_level hc hon]; simp



/-- The actual anchor/tag dispatch preserves the outstanding level and
turns the provided non-property predecessor into a dangling run. -/
lemma dispatch_first_property_guard {p q : ScannerState} {c : Char}
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q)
    (hc : c = '&' ∨ c = '!') (hf : p.inFlow = false)
    (hnp : ∀ i, prevRealIdx? p.tokens p.tokens.size = some i →
      p.tokens[i]!.val.isNodeProperty = false)
    (hon : (p.indents.any fun e => e.column == (p.col : Int)) = true) :
    danglingNodePos? q ≠ none := by
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadind : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
  have hadlev : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  have hadcol : (adOf p).col = p.col := by unfold adOf; split <;> rfl
  have hind := L4YAML.Proofs.PreprocessIndentStable.dispatchContent_props_indents hc h
  rw [hadind] at hind
  have hf' : q.inFlow = false := by
    unfold ScannerState.inFlow at hf ⊢
    rwa [dispatchContent_preserves_flowLevel _ _ _ h,hadlev]
  rcases hc with rfl | rfl
  · obtain ⟨name,ht⟩ := dispatchContent_anchor_tokens h
    rw [hadtok] at ht
    exact first_property_dangling ht hind hf' rfl hnp (by simpa [ScannerState.currentPos,hadcol] using hon)
  · obtain ⟨hd,sf,ht⟩ := dispatchContent_tag_tokens h
    rw [hadtok] at ht
    exact first_property_dangling ht hind hf' rfl hnp (by simpa [ScannerState.currentPos,hadcol] using hon)

lemma prevReal_of_gap {ts : Array PT} {j k : Nat}
    (hj : j < k) (hn : ts[j]!.val ≠ .placeholder)
    (hgap : ∀ l, j < l → l < k → ts[l]!.val = .placeholder) :
    prevRealIdx? ts k = some j := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold prevRealIdx?
    by_cases he : k = j
    · subst k; simp [hn]
    · have hp := hgap k (by omega) (by omega)
      simp only [hp,beq_self_eq_true,↓reduceIte]
      exact ih (by omega) (fun l hl hh => hgap l hl (by omega))

/-- In the actual scanner, equality of the first property column with an
open mapping level reached through a value cut produces a dangling state.
The property is real immediately after the value in the final array. -/
lemma raw_first_at_level_dangling {input : String} {raw : Array PT}
    (hraw : scan input = .ok raw) {j k : Nat} {a : ScannerState}
    (ha : ScanPrefix input a) (hfreeze : Frozen a a.tokens.size)
    (hcut : j+1 = a.tokens.size) (hjk : j < k) (hk : k < raw.size)
    (hv : (raw[j]'(by omega)).val = .value)
    (hprop : raw[k].val.isNodeProperty = true) (hz : flowNesting raw k = 0)
    (hgap : ∀ l (hl : l < raw.size), j < l → l < k → raw[l].val = .placeholder)
    (hmem : ∃ e ∈ a.indents, e.column = (raw[k].pos.col : Int) ∧ e.column ≥ 0) :
    ∃ s p q c end_, ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
      scanNextToken_preprocess s = .ok (some (p,c)) ∧
      (c = '&' ∨ c = '!') ∧ scanNextToken_dispatchContent (adOf p) c = .ok q ∧
      k+1 = q.tokens.size ∧ q.tokens[k]? = some raw[k] ∧
      Tail q end_ ∧ end_.tokens.toList <+: raw.toList ∧
      danglingNodePos? q ≠ none := by
  have hflat : ∀ l (hl : l < raw.size), j < l → l < k → w raw[l] = 0 := by
    intro l hl ha hb; simp [w,hgap l hl ha hb,L4YAML.Proofs.BlockBalance.wt]
  obtain ⟨_,s,p,q,c,end_,hpath,hstep,hpre,hc,hdis,hsize,hget,hpos,hps,hf,htail,hprefix,e,hem,hecol⟩ :=
    raw_property_floor hraw ha hfreeze hcut hjk hk hprop hz hflat _ hmem
  obtain ⟨pp,cc,n,hpre',hP,hD⟩ := actual_halves hpath hstep
  rw [hpre] at hpre'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hpre'))
  obtain ⟨_,_,hka⟩ := fn_inv_of_prefix hpath
  have hqpath : ScanPrefix input q := .step hpath hstep
  obtain ⟨hSr,hslt⟩ := slots_trans (disp_slots hD (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hpre hka))
    (slots_trans (tail_slots hqpath htail).2 (prefix_slots hprefix))
  have hjp : j < p.tokens.size := by omega
  have hjval : p.tokens[j].val = .value := by
    rcases hslt j hjp with hsame | ⟨_,hbad⟩
    · exact hsame.symm.trans hv
    · rcases hbad with hb | hb <;> rw [hv] at hb <;> cases hb
  have hjgap : ∀ l, j < l → l < p.tokens.size → p.tokens[l]!.val = .placeholder := by
    intro l hl1 hl2
    rw [getElem!_pos p.tokens l hl2]
    rcases hslt l hl2 with he | ⟨he,_⟩
    · exact he.symm.trans (hgap l (by omega) hl1 (by omega))
    · exact he
  have hprev := prevReal_of_gap hjp
    (by rw [getElem!_pos p.tokens j hjp,hjval]; decide) hjgap
  have hnp : ∀ i, prevRealIdx? p.tokens p.tokens.size = some i →
      p.tokens[i]!.val.isNodeProperty = false := by
    intro i hi
    have he := Option.some.inj (hprev.symm.trans hi)
    subst i
    rw [getElem!_pos p.tokens j hjp,hjval]; rfl
  have hon : (p.indents.any fun x => x.column == (p.col : Int)) = true := by
    have hcol : e.column = (p.col : Int) := by rw [hecol,hpos]; rfl
    obtain ⟨i,hi,hget⟩ := Array.mem_iff_getElem.mp hem
    rw [Array.any_eq_true]
    exact ⟨i,hi,by rw [hget]; simp [hcol]⟩
  exact ⟨s,p,q,c,end_,hpath,hstep,hpre,hc,hdis,hsize,hget,htail,hprefix,
    dispatch_first_property_guard hdis hc hf hnp hon⟩


/-- Any successful immediate continuation of a dangling state must pass
the scanner's actual in-stream gate with simpleKeyAllowed down. -/
lemma successful_dangling_next {s p q : ScannerState} {c : Char}
    (hd : danglingNodePos? s ≠ none)
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) :
    p.simpleKeyAllowed = false := by
  unfold scanNextToken at hstep
  simp only [hpre,bind,Except.bind] at hstep
  cases hcheck : scanNextToken_checkDanglingNode s p with
  | error e => rw [hcheck] at hstep; cases hstep
  | ok u =>
    cases u
    cases hflag : p.simpleKeyAllowed
    · rfl
    · exact (hd (dangling_none_of_check hcheck hflag)).elim

/-- A successful scan cannot terminate in a dangling state. -/
lemma dangling_no_final_scan {s : ScannerState} {fuel : Nat} {ts : Array PT}
    (hd : danglingNodePos? s ≠ none) (hn : scanNextToken s = .ok none) :
    scanLoop s fuel ≠ .ok ts := by
  cases fuel with
  | zero => simp [scanLoop]
  | succ n =>
    intro hs
    unfold scanLoop at hs
    rw [hn] at hs
    repeat' split at hs
    all_goals try (simp_all)
    all_goals try contradiction
    all_goals exact (hd (dangling_none_of_eof (by assumption))).elim

end L4YAML.Tests.Guards.AtLevelPropertyGuard
