module
public import L4YAML.Proofs.GrammarEquivalence.TraceColonRest

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
namespace L4YAML.Tests.Guards.CloseKeyRoute

/-- A key open's actual producer. Retain the exact starting state, successful opening
step and the remaining route obligation; a directive-only residue is impossible. -/
def OpenProducer (input : String) (P : ScannerState → Prop) (p : ScannerState) : Prop :=
  P p ∧ ∃ a b c, ScanPrefix input a ∧ scanNextToken a = .ok (some b) ∧
    a.flowLevel = 0 ∧ 1 ≤ b.flowLevel ∧ scanNextToken_preprocess a = .ok (some (p,c)) ∧
    KeyOpenResidue ⟨input.toList, 0⟩ a p ∧ (PropStepClear input a → PropOpenOwed a p)

/-- The path remembers the producer rather than merely its landing. This holds through
all positive-depth steps, regardless of nesting depth. -/
lemma retain_open_producer {input : String} {P : ScannerState → Prop} {s : ScannerState}
    (h : KeyOpenPathOn P input s) : KeyOpenPathOn (OpenProducer input P) input s := by
  induction h with
  | @opened a b p c path h_ok h0 h1 hp hr hP =>
    have h_no := open_no_residue (dirInv_of_prefix path).2 h_ok h0 h1
    have hr' : KeyOpenResidue ⟨input.toList, 0⟩ a p ∧ (PropStepClear input a → PropOpenOwed a p) :=
      hr.resolve_left (fun h => h_no (.inl h))
    exact .opened path h_ok h0 h1 hp hr ⟨hP, a,b,c,path,h_ok,h0,h1,hp,hr'.1,hr'.2⟩
  | step _ h_ok h1 h1' ih => exact ih.step h_ok h1 h1'


/-- Exact state-local demand of an inherited colon, not a surrogate scan predicate. -/
def InheritedColon (s : ScannerState) : Prop :=
  ∃ p t, scanNextToken_preprocess s = .ok (some (p,':')) ∧ IndicatorStep p t ':' ∧
    p.simpleKey.pos.offset ≠ p.offset ∧ p.simpleKey.possible ≠ false ∧
    ¬ ∃ l, p.explicitKeyLine = some l ∧ l ≠ p.line ∧ p.simpleKey.pos.line = l




def KeyCarrier (sp : SurfPos) (s : ScannerState) : Prop :=
  (∃ pr, TKeyFrames0 pr sp s) ∨ (∃ pr, TKeyStay0 pr sp s)

/-- The existing key proposition is exactly a demand for a carrier, and only then. -/
lemma colonKey_iff_demand {sp : SurfPos} {s : ScannerState} :
    ColonKey sp s ↔ (InheritedColon s → KeyCarrier sp s) := by
  constructor
  · rintro h ⟨p,t,hp,hi,hpos,hposs,hex⟩
    rcases h p t hp hi with hF | hS | hf | hn | he
    · exact .inl hF
    · exact .inr hS
    · exact (hpos hf).elim
    · exact (hposs hn).elim
    · exact (hex he).elim
  · intro h p t hp hi
    by_cases hf : p.simpleKey.pos.offset = p.offset
    · exact .inr (.inr (.inl hf))
    by_cases hn : p.simpleKey.possible = false
    · exact .inr (.inr (.inr (.inl hn)))
    by_cases he : ∃ l, p.explicitKeyLine = some l ∧ l ≠ p.line ∧ p.simpleKey.pos.line = l
    · exact .inr (.inr (.inr (.inr he)))
    rcases h ⟨p,t,hp,hi,hf,hn,he⟩ with hF | hS
    · exact .inl hF
    · exact .inr (.inl hS)

lemma propColonKey_iff_demand {sp : SurfPos} {s : ScannerState} :
    PropColonKey sp s ↔ (InheritedColon s → KeyCarrier sp s) :=
  ⟨fun h => colonKey_iff_demand.mp h.colonKey, fun h => .inr (colonKey_iff_demand.mpr h)⟩

lemma propAheadFree_iff_demand {sp : SurfPos} {s : ScannerState} :
    PropAheadFree sp s ↔ ∀ p c t, scanNextToken_preprocess s = .ok (some (p,c)) →
      ContentStep p t c → scanNextToken s = .ok (some t) → t.simpleKeyAllowed = false →
      PropLast s → ¬ PropOwed s p t c → InheritedColon t → KeyCarrier sp t := by
  constructor
  · intro h p c t hp hc hs ha hl ho hd
    exact colonKey_iff_demand.mp (h p c t hp hc hs ha hl ho) hd
  · intro h p c t hp hc hs ha hl ho
    exact colonKey_iff_demand.mpr (h p c t hp hc hs ha hl ho)


/-- A reachable, depth-zero state can demand an inherited colon only if its saved
key is still possible on its own line, and the next preprocess stays on that line.
This is independent of the content/flow producer. -/
lemma inherited_colon_same_line {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s) :
    s.simpleKeyAllowed = false ∧ s.simpleKey.possible = true ∧ s.simpleKey.pos.line = s.line := by
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hkept : KeyKept p := by
    intro l hl
    by_cases he : l = p.line
    · exact .inl he
    · exact .inr ⟨hpos, fun h => hex ⟨l,hl,he,h⟩⟩
  have hposs' : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hnf hposs' hkept
  have hkey : p.simpleKey = s.simpleKey := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have ha : s.simpleKeyAllowed = false := by
    cases hf : s.simpleKeyAllowed with
    | false => rfl
    | true =>
      exact (hpos (by rw [(L4YAML.Proofs.EntryBoundaryLayout.preprocess_saved_key_fresh hf hnf hp).2]; rfl)).elim
  have hsposs : s.simpleKey.possible = true := by rw [← hkey]; exact hposs'
  have hbehind := (bundle_of_prefix path).cf.key hsposs
  unfold L4YAML.Proofs.ColFloor.Behind at hbehind
  have hge := preprocess_line_ge hp
  rw [hkey] at hline
  exact ⟨ha,hsposs,by omega⟩

/-- The common demand also requires both same-line scanner gates to be down.
This covers the document-marker and implicit-value cases at any of the three origins. -/
lemma inherited_colon_gates {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hd : InheritedColon s) :
    s.implicitValueLine ≠ some s.line ∧ s.markerOnLine = false := by
  have hs := inherited_colon_same_line path h0 hd
  obtain ⟨p,t,hp,hi,hpos,hposs,hex⟩ := hd
  have hnf : p.inFlow = false := by
    unfold ScannerState.inFlow
    rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp, h0]; rfl
  have hkept : KeyKept p := by
    intro l hl
    by_cases he : l = p.line
    · exact .inl he
    · exact .inr ⟨hpos, fun h => hex ⟨l,hl,he,h⟩⟩
  have hposs' : p.simpleKey.possible = true := by simpa using hposs
  have hline := colon_key_line hi hnf hposs' hkept
  have hkey : p.simpleKey = s.simpleKey := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp with h | h
    · exact (hpos (by rw [h.2]; rfl)).elim
    · exact h
  have hpl : p.line = s.line := by rw [hkey,hs.2.2] at hline; exact hline.symm
  have hd' : (p.implicitValueLine == some p.line) = false ∧ p.markerOnLine = false := by
    have h := hi.2
    have hnf' : (adOf p).inFlow = false := by unfold adOf; split <;> exact hnf
    change scanNextToken_dispatchBlockIndicators (adOf p) ':' = .ok (some t) at h
    have he := L4YAML.Proofs.StreamAccum.scanValue_ok_sameLine_false
      (L4YAML.Proofs.StreamAccum.dispatchBlock_colon_scanValue h) hnf'
    unfold adOf at he
    split at he <;> exact he
  rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_implicitValueLine _ _ _ hp,hpl] at hd'
  have hv : s.implicitValueLine ≠ some s.line := by simpa using hd'.1
  refine ⟨hv, ?_⟩
  have hm := hd'.2
  unfold ScannerState.markerOnLine at hm ⊢
  rw [L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine _ _ _ hp,hpl] at hm
  exact hm



/-- The three remaining key-side producers, projected to the state whose next
colon could matter. These constructors reproduce the original side hypotheses. -/
inductive KeyDemandOrigin (input : String) : ScannerState → Prop where
  | key {s t p c} : BaseStep input s t → t.flowLevel = 0 →
      scanNextToken_preprocess s = .ok (some (p,c)) → ContentStep p t c →
      t.simpleKeyAllowed = false → KeyOwed ⟨input.toList,0⟩ s p t c →
      (PropLast s → PropOwed s p t c) →
      (c = '&' ∨ c = '!' → PropStepClear input s → PropRunOwed s p c) → KeyDemandOrigin input t
  | ahead {s u p c t} : BaseStep input s u → u.flowLevel = 0 → ¬ PropValueStep s u → ¬ PropSeqStep s u →
      (∀ q d, scanNextToken_preprocess s = .ok (some (q,d)) → ContentStep q u d →
        d = '&' ∨ d = '!' → KeyOwed ⟨input.toList,0⟩ s q u d ∧
          (PropStepClear input s → PropRunOwed s q d)) →
      scanNextToken_preprocess u = .ok (some (p,c)) → ContentStep p t c →
      scanNextToken u = .ok (some t) → t.simpleKeyAllowed = false → PropLast u →
      ¬ PropOwed u p t c → KeyDemandOrigin input t
  | close {s t} : CloseStep input s t →
      KeyOpenPathOn (fun p => ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input s → KeyDemandOrigin input t

def RemainingKeyDemand (input : String) : Prop :=
  ∀ t, KeyDemandOrigin input t → InheritedColon t → KeyCarrier ⟨input.toList,0⟩ t

/-- Exact two-way reduction, not an implication which could lose a side. -/
lemma remaining_key_demand_iff (input : String) :
    RemainingKeyDemand input ↔ SideKey input ∧ SideAheadRest input ∧ SideCloseKeyRest input := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro s t p c B hz hp hc ha hk hpo hr
      exact propColonKey_iff_demand.mpr (h t (.key B hz hp hc ha hk hpo hr))
    · intro s u B hz hv hs hr
      apply propAheadFree_iff_demand.mpr
      intro p c t hp hc ht ha hl ho hd
      exact h t (.ahead B hz hv hs hr hp hc ht ha hl ho) hd
    · intro s t C path
      exact propColonKey_iff_demand.mpr (h t (.close C path))
  · rintro ⟨hk,ha,hc⟩ t origin hd
    cases origin with
    | key B hz hp hs hf ho hpo hr => exact propColonKey_iff_demand.mp (hk _ _ _ _ B hz hp hs hf ho hpo hr) hd
    | ahead B hz hv hs hr hp hcs ht hap hl ho =>
      exact propAheadFree_iff_demand.mp (ha _ _ B hz hv hs hr) _ _ _ hp hcs ht hap hl ho hd
    | close C path => exact propColonKey_iff_demand.mp (hc _ _ C path) hd

lemma KeyDemandOrigin.reached {input : String} {t : ScannerState} (h : KeyDemandOrigin input t) :
    ScanPrefix input t ∧ t.flowLevel = 0 := by
  cases h with
  | key B hz => exact ⟨B.2.2.1.step B.1,hz⟩
  | ahead B hz _ _ _ hp hc ht =>
    have hf := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    change _ = (adOf _).flowLevel at hf
    rw [adOf_flowLevel,L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hp,hz] at hf
    exact ⟨(B.2.2.1.step B.1).step ht,hf⟩
  | close C => exact ⟨C.2.2.2.1.step C.1,C.2.2.1⟩



end L4YAML.Tests.Guards.CloseKeyRoute
