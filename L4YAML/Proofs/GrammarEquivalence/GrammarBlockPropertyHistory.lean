module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPropertyGuard
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyRunReceipt
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepWalk

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarPropertyHistory L4YAML.Tests.Guards.GrammarPropertyRunReceipt
open L4YAML.Tests.Guards.GrammarEntryLineHistory L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.FlowPropertyTransport
namespace L4YAML.Tests.Guards.GrammarBlockPropertyHistory

/-- The bounded public token query and the unbounded positional proof
agree on any returned real token, using its exact gap. -/
lemma positional_last_of_gap {ts : Array PT} {j n : Nat} {v : PT}
    (hj : ts[j]?=some v) (hv : v.val≠.placeholder) (hjn : j<n) (hn : n≤ts.size)
    (hg : ∀ k, j<k → k<n → ts[k]!.val=.placeholder) :
    lastReal ts n=some v := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=j
    · subst n; rw [lastReal_succ hj]; simp [real,hv]
    · have hlt : j<n := by omega
      have hni : n<ts.size := by omega
      have hget : ts[n]?=some ts[n] := Array.getElem?_eq_getElem hni
      rw [lastReal_succ hget]
      have hph := hg n hlt (by omega)
      rw [getElem!_pos ts n hni] at hph
      simp only [real,hph,beq_self_eq_true,Bool.not_true,↓reduceIte]
      exact ih hlt (by omega) (fun k hk hkn => hg k hk (by omega))

/-- Any prepared real property with a placeholder-only suffix descends
from the immediately preceding native state's last real token. -/
lemma prepared_last_property {i : String} {s p : ScannerState} {c : Char} {j : Nat} {v : PT}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hj : p.tokens[j]?=some v) (hprop : v.val.isNodeProperty=true)
    (hgap : ∀ k, j<k → k<p.tokens.size → p.tokens[k]!.val=.placeholder) :
    lastReal s.tokens s.tokens.size=some v := by
  obtain ⟨n,hP⟩ := pre_of hp (fun t ht hp => prop_last path ht hp)
  have hjp := (Array.getElem?_eq_some_iff.mp hj).1
  have hjs : j<s.tokens.size := by
    by_cases h : j<s.tokens.size
    · exact h
    · obtain ⟨u,hu,hv,_⟩ := hP.mid (by omega) hjp
      have he := Option.some.inj (hu.symm.trans hj)
      rw [←he] at hprop
      rcases hv with h|h <;> rw [h] at hprop <;> contradiction
  have hj' : s.tokens[j]?=some v := (hP.old j hjs).symm.trans hj
  have hvn : v.val≠.placeholder := by intro he; rw [he] at hprop; contradiction
  have hg : ∀ k, j<k → k<s.tokens.size → s.tokens[k]!.val=.placeholder := by
    intro k hk hks
    have hkp : k<p.tokens.size := by have := hP.size_le; omega
    have he := hP.old k hks
    rw [Array.getElem?_eq_getElem hkp,Array.getElem?_eq_getElem hks] at he
    have h := hgap k hk hkp
    rw [getElem!_pos p.tokens k hkp,Option.some.inj he] at h
    rwa [getElem!_pos s.tokens k hks]
  exact positional_last_of_gap hj' hvn hjs (Nat.le_refl _) hg

def LineClear (p : ScannerState) : Prop :=
  lastTokenIsNodePropertyOnLine p.tokens p.line=false ∧
  ∀ j, prevRealIdx? p.tokens p.tokens.size=some j →
    p.tokens[j]!.val.isNodeProperty=false ∨ p.tokens[j]!.pos.line≠p.line

lemma clear_of_no_last_property {p : ScannerState}
    (h : ∀ j v, p.tokens[j]?=some v → v.val.isNodeProperty=true →
      (∀ k, j<k → k<p.tokens.size → p.tokens[k]!.val=.placeholder) → v.pos.line≠p.line) :
    LineClear p := by
  constructor
  · unfold lastTokenIsNodePropertyOnLine
    split
    · rename_i v hv
      by_cases hprop : v.val.isNodeProperty=true
      · obtain ⟨j,hj,hgap⟩ := last_real_slot_with_gap hv
        simp [hprop,h j v hj hprop hgap]
      · cases he : v.val.isNodeProperty <;> simp_all
    · rfl
  · intro j hj
    by_cases hprop : p.tokens[j]!.val.isNodeProperty=true
    · right
      have hlt := prevRealIdx?_lt hj
      have hget : p.tokens[j]?=some p.tokens[j]! := by rw [Array.getElem?_eq_getElem hlt,getElem!_pos p.tokens j hlt]
      exact h j _ hget hprop (fun k hk hks => beq_iff_eq.mp (prevRealIdx?_gap hj k hk hks))
    · left; cases he : p.tokens[j]!.val.isNodeProperty <;> simp_all

lemma armed_prepared_clear {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ha : s.simpleKeyAllowed=true) : LineClear p := by
  apply clear_of_no_last_property
  intro j v hj hprop hgap
  have hlast := prepared_last_property path hp hj hprop hgap
  have hfalse := (prop_last path hlast hprop).2
  rw [ha] at hfalse; contradiction

/-- In block mode both native readers agree that no property on the
current line can be active. The full guard uses the exact prevRealIdx. -/
lemma clear_from_line {s : ScannerState} (hf : s.inFlow=false) (h : LineClear s) :
    propertyRunHasAnchor s=false ∧ propertyRunHasTag s=false ∧
      propertyRunFull s=false ∧ lastTokenIsNodeProperty s=false := by
  have hrun : trailingPropertyRunOnLine s.tokens s.line=[] := by
    have hh := h.1
    unfold lastTokenIsNodePropertyOnLine at hh
    unfold trailingPropertyRunOnLine
    cases hl : lastRealToken? s.tokens with
    | none => rfl
    | some v => simp only [hl] at hh; simp [hh]
  refine ⟨by simp [propertyRunHasAnchor,hf,hrun],by simp [propertyRunHasTag,hf,hrun],?_,by simp [lastTokenIsNodeProperty,hf,h.1]⟩
  unfold propertyRunFull
  split
  · rfl
  · rename_i j hj
    rcases h.2 j hj with hn|hn
    · simp [hn]
    · simp [hf,hn]
      cases prevRealIdx? s.tokens j <;> simp [hf,hn]

open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarLineStamp L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Proofs.CouplingBridge

lemma prefix_segment_compare {i : String} {s t : ScannerState}
    (hs : ScanPrefix i s) (ht : ScanPrefix i t) : Segment s t ∨ Segment t s := by
  induction hs generalizing t with
  | seed =>
    left
    induction ht with
    | seed => exact .nil _
    | step _ h ih => exact segment_trans ih (.cons h (.nil _))
  | step hp hstep ih =>
    rcases ih ht with h|h
    · cases h with
      | nil => exact .inr (.cons hstep (.nil _))
      | cons hs htail =>
        rw [hstep] at hs; cases hs
        exact .inl htail
    · exact .inr (segment_trans h (.cons hstep (.nil _)))

lemma prefix_same_landing {i : String} {s t : ScannerState}
    (hs : ScanPrefix i s) (ht : ScanPrefix i t)
    (he : skipSep (surf i s)=skipSep (surf i t)) : s=t := by
  rcases prefix_segment_compare hs ht with h|h
  · exact segment_same_landing_eq hs h he
  · exact (segment_same_landing_eq ht h he.symm).symm

lemma owner_receipt_armed {i : String} {u : ScannerState} {o : Owner}
    (h : OwnerReceipt i u o) (hn : ∀ x, o≠.root x) : u.simpleKeyAllowed=true := by
  cases h with
  | root => exact (hn _ rfl).elim
  | sequence _ _ _ _ _ hd => exact L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed hd
  | explicitKey _ _ _ _ _ hd => exact L4YAML.Proofs.PreprocessIndentStable.scanKey_simpleKeyAllowed hd
  | explicitValue _ _ _ _ _ hd | implicitValue _ _ _ _ _ hd | emptyValue _ _ _ _ _ hd =>
    exact L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hd

lemma owner_start_armed {i : String} {s : ScannerState} {b q : SurfPos} {A : Warrant} {o : Owner}
    (hb : AtBoundary i s A q) (ha : A o) (henv : WindowEnv i b A)
    (hf : FreshOwner o q) : s.simpleKeyAllowed=true := by
  obtain ⟨a,hstart,hal⟩ := hf
  obtain ⟨a',u,huStart,hpath,hseg,_,_,hland,hrec⟩ := hb.env _ ha
  have he := owner_start_unique hstart huStart
  subst a'
  have hs := segment_same_landing_eq hpath hseg (hland.symm.trans (hal.trans hb.aligned))
  subst s
  cases o with
  | root x =>
    obtain ⟨v,hv,hvl,hvr⟩ := henv.rootReady x ha
    have hx : a=x := by cases hstart; rfl
    rw [hx] at hland
    have huv := prefix_same_landing hpath hv (hland.symm.trans hvl)
    exact huv.symm ▸ hvr.1
  | sequence _ | explicitKey _ | explicitValue _ | implicitValue _ _ | emptyValue _ =>
    exact owner_receipt_armed hrec (by intro x h; cases h)

lemma line_entry_clear {i : String} {s p : ScannerState} {A : Warrant}
    {a q : SurfPos} {n : Nat} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hsrc : a.chars<:+i.toList) (hline : AtLine a) (hind : SIndent n a q)
    (hq : q.chars≠[]) : LineClear p := by
  apply clear_of_no_last_property
  intro j v hj hprop _ hvl
  have had : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
  obtain ⟨u,w,t,d,hu,hs,hw,hd,_,_,_,hpos,htail⟩ := prepared_property_origin path hp (by rwa [had]) hprop
  obtain ⟨x,hcx⟩ := corr_of_prefix hu
  obtain ⟨y,hcy,hy⟩ := land_skip hcx hw
  have hhead : y.chars.head?=some d := (peek_eq_head_of_corr hcy).symm.trans (preprocess_peek_eq u w d hw)
  have hyStop : SepStop y := by
    obtain ⟨cs,col⟩ := y
    cases cs with
    | nil => simp at hhead
    | cons e tl => simp at hhead; subst e; rcases hd with rfl|rfl <;> simp [SepStop]
  have hlen := Nat.lt_of_le_of_lt (tail_landing_le (.step hu hs) htail).2 (native_success_advance hu hs).2
  have hyLen : q.chars.length<y.chars.length := by
    rw [←hb.aligned,skipSep_stop hstop,surf_of_corr (prefix_input hu) hcx,hy,skipSep_stop hyStop] at hlen
    exact hlen
  have hwi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hw).trans (prefix_input hu)
  have hpi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
  rw [hpos] at hvl
  exact line_entry_no_earlier_content hcy hc hwi hpi hvl.symm hsrc hline hind hyLen hq hhead
    (by rcases hd with rfl|rfl <;> decide) (by rcases hd with rfl|rfl <;> decide)

lemma original_entry_clear {i : String} {s p : ScannerState} {A : Warrant} {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hor : EntryOriginIn i A q) (hq : q.chars≠[]) : LineClear p := by
  obtain ⟨a,hor,hsrc,_⟩ := hor
  cases hor with
  | line hl hi => exact line_entry_clear path hp hc hb hstop hsrc hl hi hq
  | compact ha hstart ho hi =>
    have hrec := compact_entry_receipt hb ha hstart hi
    exact armed_prepared_clear path hp (owner_receipt_armed hrec (by intro x hx; cases ho <;> cases hx))

lemma last_index_receipt {ts : Array PT} {v : PT} (h : lastRealToken? ts=some v) :
    ∃ j, lastRealTokenIdx? ts=some j ∧ ts[j]?=some v ∧
      ∀ k, j<k → k<ts.size → ts[k]!.val=.placeholder := by
  unfold lastRealToken? at h
  unfold lastRealTokenIdx?
  split at h
  · rename_i hp
    simp only [hp,↓reduceIte]
    dsimp only at h
    split at h
    · rename_i h1
      have h1' : ts.size-1>0 := by simp only [Bool.and_eq_true,decide_eq_true_eq] at h1; exact h1.2
      try dsimp only at h
      split at h
      · rename_i h2
        have h2' : ts.size-1>1 := by simp only [Bool.and_eq_true,decide_eq_true_eq] at h2; exact h2.2
        refine ⟨ts.size-1-2,by simp [h1,h2],?_,?_⟩
        · rw [Array.getElem?_eq_getElem (by omega),←getElem!_pos _ _ (by omega),Option.some.inj h]
        · intro k hk hkt
          have he : k=ts.size-1 ∨ k=ts.size-1-1 := by omega
          rcases he with rfl|rfl
          · have hh := h1; simp only [Bool.and_eq_true] at hh; exact beq_iff_eq.mp hh.1
          · have hh := h2; simp only [Bool.and_eq_true] at hh; exact beq_iff_eq.mp hh.1
      · rename_i h2
        refine ⟨ts.size-1-1,by simp [h1,h2],?_,?_⟩
        · rw [Array.getElem?_eq_getElem (by omega),←getElem!_pos _ _ (by omega),Option.some.inj h]
        · intro k hk hkt
          have he : k=ts.size-1 := by omega
          subst k; have hh := h1; simp only [Bool.and_eq_true] at hh; exact beq_iff_eq.mp hh.1
    · rename_i h1
      refine ⟨ts.size-1,by simp [h1],?_,?_⟩
      · rw [Array.getElem?_eq_getElem (by omega),←getElem!_pos _ _ (by omega),Option.some.inj h]
      · intro k hk hkt; omega
  · contradiction

/-- No later real token can be the last property after a successful
first-property push; a surviving one must be exactly that push. -/
lemma last_after_push {i : String} {base s p : ScannerState} {c : Char} {v w : PT} {j : Nat}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : s.tokens=base.tokens.push v) (hv : v.val≠.placeholder)
    (hj : p.tokens[j]?=some w) (hw : w.val.isNodeProperty=true)
    (hgap : ∀ k, j<k → k<p.tokens.size → p.tokens[k]!.val=.placeholder) :
    j=base.tokens.size ∧ w=v := by
  obtain ⟨n,hP⟩ := pre_of hp (fun t ht hp => prop_last path ht hp)
  have hjp := (Array.getElem?_eq_some_iff.mp hj).1
  have hjs : j<s.tokens.size := by
    by_cases h : j<s.tokens.size
    · exact h
    · obtain ⟨u,hu,ha,_⟩ := hP.mid (by omega) hjp
      have he := Option.some.inj (hu.symm.trans hj)
      rw [←he] at hw
      rcases ha with h|h <;> rw [h] at hw <;> contradiction
  have hlast : s.tokens[base.tokens.size]?=some v := by simp [ht,Array.getElem?_push]
  have hsz : s.tokens.size=base.tokens.size+1 := by simp [ht]
  have hback := (hP.old base.tokens.size (by omega)).trans hlast
  have heq : j=base.tokens.size := by
    by_cases he : j=base.tokens.size
    · exact he
    · have hlt : j<base.tokens.size := by omega
      have hk : base.tokens.size<p.tokens.size := by have := hP.size_le; omega
      have hg := hgap base.tokens.size hlt hk
      rw [getElem!_pos p.tokens base.tokens.size hk, (Array.getElem?_eq_some_iff.mp hback).2] at hg
      contradiction
  exact ⟨heq,Option.some.inj (hj.symm.trans (heq.symm ▸ hback))⟩

lemma base_extract {i : String} {base s p : ScannerState} {c : Char} {v : PT}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (ht : s.tokens=base.tokens.push v) :
    p.tokens.extract 0 base.tokens.size=base.tokens := by
  obtain ⟨n,hP⟩ := pre_of hp (fun t ht hp => prop_last path ht hp)
  have hsz : s.tokens.size=base.tokens.size+1 := by simp [ht]
  apply Array.ext
  · simp [Array.size_extract,show base.tokens.size≤p.tokens.size by have := hP.size_le; omega]
  · intro k hk hk'
    have he := hP.old k (by omega)
    simp only [ht,Array.getElem?_push] at he
    have hkp : k<p.tokens.size := by have := hP.size_le; omega
    rw [Array.getElem?_eq_getElem hkp] at he
    simp [hk',Array.getElem_extract] at he ⊢
    exact Option.some.inj (by simpa [show k≠base.tokens.size by omega] using he)

/-- If one original property was emitted from a clear line, any still
active property belongs to that push. The preceding property cannot be
active on the same line. This proves both cardinality and kind gates. -/
lemma after_first_ready {i : String} {base s p : ScannerState} {c : Char} {v : PT}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hf : p.inFlow=false) (hc : LineClear base) (ht : s.tokens=base.tokens.push v)
    (hv : v.val≠.placeholder) (hvl : v.pos.line=base.line)
    (kind : YamlToken → Bool) (hkind : kind v.val=false) :
    (trailingPropertyRunOnLine p.tokens p.line).any kind=false ∧ propertyRunFull p=false := by
  obtain ⟨n,hP⟩ := pre_of hp (fun t ht hp => prop_last path ht hp)
  have hex := base_extract path hp ht
  have hsz : s.tokens.size=base.tokens.size+1 := by simp [ht]
  constructor
  · unfold trailingPropertyRunOnLine
    split
    · rename_i w hw
      split
      · rename_i hactive
        simp only [Bool.and_eq_true,beq_iff_eq] at hactive
        obtain ⟨j,hidx,hj,hgap⟩ := last_index_receipt hw
        obtain ⟨heq,rfl⟩ := last_after_push path hp ht hv hj hactive.1 hgap
        have hline : p.line=base.line := hactive.2.symm.trans hvl
        have hpen : penultRealToken? p.tokens=lastRealToken? base.tokens := by
          unfold penultRealToken?
          rw [hidx,heq]
          dsimp only []
          rw [hex]
        rw [hpen,hline]
        have hclear := hc.1
        unfold lastTokenIsNodePropertyOnLine at hclear
        cases hh : lastRealToken? base.tokens with
        | none => simp [hh,hkind]
        | some u =>
          rw [hh] at hclear
          simp only [hclear,↓reduceIte]
          simp [hkind]
      · rfl
    · rfl
  · unfold propertyRunFull
    split
    · rfl
    · rename_i j hj
      have hjlt := prevRealIdx?_lt hj
      by_cases hprop : p.tokens[j]!.val.isNodeProperty=true
      · have hget : p.tokens[j]?=some p.tokens[j]! := by rw [Array.getElem?_eq_getElem hjlt,getElem!_pos p.tokens j hjlt]
        obtain ⟨heq,hval⟩ := last_after_push path hp ht hv hget hprop
          (fun k hk hks => beq_iff_eq.mp (prevRealIdx?_gap hj k hk hks))
        rw [hval]
        by_cases hline : v.pos.line=p.line
        · have hbaseLine : base.line=p.line := hvl.symm.trans hline
          have hprev : prevRealIdx? p.tokens j=prevRealIdx? base.tokens base.tokens.size := by
            rw [heq]
            apply prevRealIdx?_congr_below ?_ _ (Nat.le_refl _)
            intro k hk
            have hks : k<s.tokens.size := by omega
            have hkp : k<p.tokens.size := by have := hP.size_le; omega
            have he := hP.old k hks
            rw [Array.getElem?_eq_getElem hkp,Array.getElem?_eq_getElem hks] at he
            rw [getElem!_pos p.tokens k hkp,getElem!_pos base.tokens k hk,Option.some.inj he]
            simp [ht,Array.getElem_push_lt hk]
          rw [hprev]
          split
          · simp
          · rename_i k hk
            have hklt := prevRealIdx?_lt hk
            have hks : k<s.tokens.size := by omega
            have hkp : k<p.tokens.size := by have := hP.size_le; omega
            have he := hP.old k hks
            rw [Array.getElem?_eq_getElem hkp,Array.getElem?_eq_getElem hks] at he
            have he' : (p.tokens[k]!)=base.tokens[k]! := by
              rw [getElem!_pos p.tokens k hkp,getElem!_pos base.tokens k hklt,Option.some.inj he]
              simp [ht,Array.getElem_push_lt hklt]
            rw [he']
            rcases hc.2 k hk with hn|hn
            · simp [hn]
            · have hne : base.tokens[k]!.pos.line≠v.pos.line := by rwa [hvl]
              simp [hf,hne]
        · cases hh : prevRealIdx? p.tokens j <;> simp [hf,hline]
      · have hn : p.tokens[j]!.val.isNodeProperty=false := by cases he : p.tokens[j]!.val.isNodeProperty <;> simp_all
        simp [hn]

open L4YAML.Proofs.PropsRunLineCoupling
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil L4YAML.Tests.Guards.GrammarSuccessPropertyUntil

lemma clear_ad {s : ScannerState} (h : LineClear s) : LineClear (adOf s) := by
  unfold adOf; split <;> exact h

inductive FirstProperty : SurfPos → SurfPos → Char → Prop where
  | anchor {a r} : SCNsAnchorProperty a r → FirstProperty a r '&'
  | tag {a r} : SCNsTagProperty a r → TagStop r → FirstProperty a r '!'

/-- Recover the precise preceding property emission, not a guessed
token label, from the original owner's successful history. -/
lemma first_property_receipt {i : String} {u s : ScannerState} {a r q : SurfPos} {c : Char}
    (path : ScanPrefix i u) (hseg : Segment u s) (hal : skipSep a=skipSep (surf i u))
    (hend : skipSep r=skipSep q) (hq : skipSep q=skipSep (surf i s))
    (hg : FirstProperty a r c)
    (hclear : ∀ p, scanNextToken_preprocess u=.ok (some (p,c)) → ScannerSurfCorr p a → LineClear p) :
    ∃ base v, LineClear base ∧ s.tokens=base.tokens.push v ∧ v.val≠.placeholder ∧
      v.pos.line=base.line ∧ (c='&' → v.val.isAnchorProperty=true) ∧ (c='!' → v.val.isTagProperty=true) := by
  cases hseg with
  | nil =>
    have hlt : (skipSep r).chars.length<(skipSep a).chars.length := by
      cases hg with
      | anchor h => exact anchor_source_progress h
      | tag h ht => exact tag_source_progress h ht
    rw [hend,hq,hal] at hlt
    omega
  | cons hs htail =>
    cases hg with
    | anchor h =>
      have hstop : skipSep a=a := by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl
      obtain ⟨p,d,hp,hcorr,hhead⟩ := prepared_boundary path hs hal hstop
      have hh : a.chars.head?=some '&' := by obtain ⟨_,_,rfl⟩ := anchor_head h; rfl
      have he := Option.some.inj (hhead.symm.trans hh)
      subst d
      have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
      have hpk : (adOf p).peek?=some '&' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      obtain ⟨hct,_,_⟩ := native_anchor_span (ad_corr hcorr) hpk h hd
      have hpath := ScanPrefix.step path hs
      have hsuf := surf_of_corr (prefix_input hpath) hct
      have hsame := segment_same_landing_eq hpath htail (by rw [hsuf]; exact hend.trans hq)
      subst s
      obtain ⟨name,ht⟩ := dispatchContent_anchor_tokens hd
      exact ⟨adOf p,_,clear_ad (hclear p hp hcorr),ht,by simp,rfl,by simp [YamlToken.isAnchorProperty],by simp⟩
    | tag h hstop' =>
      have hstop : skipSep a=a := by obtain ⟨_,_,rfl⟩ := tag_head h; rfl
      obtain ⟨p,d,hp,hcorr,hhead⟩ := prepared_boundary path hs hal hstop
      have hh : a.chars.head?=some '!' := by obtain ⟨_,_,rfl⟩ := tag_head h; rfl
      have he := Option.some.inj (hhead.symm.trans hh)
      subst d
      have hd := L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hs
      have hpk : (adOf p).peek?=some '!' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
      obtain ⟨hct,_,_⟩ := native_tag_span (ad_corr hcorr) hpk h hstop' hd
      have hpath := ScanPrefix.step path hs
      have hsuf := surf_of_corr (prefix_input hpath) hct
      have hsame := segment_same_landing_eq hpath htail (by rw [hsuf]; exact hend.trans hq)
      subst s
      obtain ⟨handle,suffix,ht⟩ := dispatchContent_tag_tokens hd
      exact ⟨adOf p,_,clear_ad (hclear p hp hcorr),ht,by simp,rfl,by simp,by simp [YamlToken.isTagProperty]⟩

lemma owner_first_state {i : String} {s : ScannerState} {b q a : SurfPos} {A : Warrant} {o : Owner}
    (hb : AtBoundary i s A q) (ha : A o) (henv : WindowEnv i b A)
    (hf : FreshOwner o a) :
    ∃ u, ScanPrefix i u ∧ Segment u s ∧ skipSep a=skipSep (surf i u) ∧ u.simpleKeyAllowed=true := by
  obtain ⟨a',hstart,hal⟩ := hf
  obtain ⟨a'',u,huStart,hpath,hseg,_,_,hland,hrec⟩ := hb.env _ ha
  have he := owner_start_unique hstart huStart
  subst a''
  refine ⟨u,hpath,hseg,hal.symm.trans hland,?_⟩
  cases o with
  | root x =>
    obtain ⟨v,hv,hvl,hvr⟩ := henv.rootReady x ha
    have hx : a'=x := by cases hstart; rfl
    rw [hx] at hland
    have huv := prefix_same_landing hpath hv (hland.symm.trans hvl)
    exact huv.symm ▸ hvr.1
  | sequence _ | explicitKey _ | explicitValue _ | implicitValue _ _ | emptyValue _ =>
    exact owner_receipt_armed hrec (by intro x h; cases h)

lemma owner_second_tag {i : String} {s p : ScannerState} {b q a r : SurfPos} {A : Warrant} {o : Owner} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (ha : A o) (henv : WindowEnv i b A)
    (hf : FreshOwner o a) (hg : SCNsTagProperty a r) (ht : TagStop r)
    (he : skipSep r=skipSep q) : propertyRunHasAnchor p=false ∧ propertyRunFull p=false := by
  obtain ⟨u,hu,hseg,hal,harmed⟩ := owner_first_state hb ha henv hf
  obtain ⟨base,v,hclear,hpush,hv,hvl,_,htag⟩ := first_property_receipt hu hseg hal he hb.aligned (.tag hg ht)
    (fun p hp _ => armed_prepared_clear hu hp harmed)
  have hnf : p.inFlow=false := native_outside hb.depth hp
  have hkind : v.val.isAnchorProperty=false := by cases hv : v.val <;> simp_all [YamlToken.isTagProperty,YamlToken.isAnchorProperty]
  have h := after_first_ready path hp hnf hclear hpush hv hvl YamlToken.isAnchorProperty hkind
  exact ⟨by simp [propertyRunHasAnchor,hnf,h.1],h.2⟩

lemma owner_second_anchor {i : String} {s p : ScannerState} {b q a r : SurfPos} {A : Warrant} {o : Owner} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (ha : A o) (henv : WindowEnv i b A)
    (hf : FreshOwner o a) (hg : SCNsAnchorProperty a r)
    (he : skipSep r=skipSep q) : propertyRunHasTag p=false ∧ propertyRunFull p=false := by
  obtain ⟨u,hu,hseg,hal,harmed⟩ := owner_first_state hb ha henv hf
  obtain ⟨base,v,hclear,hpush,hv,hvl,hanchor,_⟩ := first_property_receipt hu hseg hal he hb.aligned (.anchor hg)
    (fun p hp _ => armed_prepared_clear hu hp harmed)
  have hnf : p.inFlow=false := native_outside hb.depth hp
  have hkind : v.val.isTagProperty=false := by cases hv : v.val <;> simp_all [YamlToken.isTagProperty,YamlToken.isAnchorProperty]
  have h := after_first_ready path hp hnf hclear hpush hv hvl YamlToken.isTagProperty hkind
  exact ⟨by simp [propertyRunHasTag,hnf,h.1],h.2⟩

open L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram L4YAML.Tests.Guards.GrammarKeyStampReplay
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarLicensedBodyCursor

lemma key_first_clear {i : String} {s p : ScannerState} {A : Warrant} {key q colon : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hk : TImplicitKey key colon ev)
    (hor : EntryOriginIn i A key) (hhist : KeyHistory i s A key)
    (hfirst : skipSep key=skipSep q) : LineClear p := by
  obtain ⟨u,v,d,hu,huPrep,hcorr,huB,_⟩ := hhist
  have he := prefix_same_landing hu path (huB.aligned.symm.trans (hfirst.trans hb.aligned))
  subst u
  rw [hp] at huPrep; cases huPrep
  have hstop := nsP_sepStop ((key_head hk).mono (fun _ _ => flowP_ns))
  have hne : key.chars≠[] := by have := (implicit_key_requirements hk).2.2; intro he; rw [he] at this; simp at this
  exact original_entry_clear path hp hcorr huB hstop hor hne

lemma key_first_receipt {i : String} {s : ScannerState} {A : Warrant} {key q colon r : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event} {c : Char}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hk : TImplicitKey key colon ev)
    (hor : EntryOriginIn i A key) (hhist : KeyHistory i s A key)
    (hg : FirstProperty key r c) (he : skipSep r=skipSep q) :
    ∃ base v, LineClear base ∧ s.tokens=base.tokens.push v ∧ v.val≠.placeholder ∧
      v.pos.line=base.line ∧ (c='&' → v.val.isAnchorProperty=true) ∧ (c='!' → v.val.isTagProperty=true) := by
  obtain ⟨u,v,d,hu,huPrep,hcorr,huB,_⟩ := hhist
  have hseg : Segment u s := by
    rcases prefix_segment_compare hu path with h|h
    · exact h
    · have hle := (segment_suffix path h).length_le
      have hlt : (skipSep r).chars.length<(skipSep key).chars.length := by
        cases hg with
        | anchor h => exact anchor_source_progress h
        | tag h ht => exact tag_source_progress h ht
      rw [he,hb.aligned,huB.aligned] at hlt
      omega
  have hstop := nsP_sepStop ((key_head hk).mono (fun _ _ => flowP_ns))
  have hne : key.chars≠[] := by have := (implicit_key_requirements hk).2.2; intro he; rw [he] at this; simp at this
  exact first_property_receipt hu hseg huB.aligned he hb.aligned hg
    (fun p hp hc => original_entry_clear hu hp hc huB hstop hor hne)

lemma key_second_tag {i : String} {s p : ScannerState} {A : Warrant} {key q colon r : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hk : TImplicitKey key colon ev)
    (hor : EntryOriginIn i A key) (hhist : KeyHistory i s A key)
    (hg : SCNsTagProperty key r) (ht : TagStop r) (he : skipSep r=skipSep q) :
    propertyRunHasAnchor p=false ∧ propertyRunFull p=false := by
  obtain ⟨base,v,hclear,hpush,hv,hvl,_,htag⟩ := key_first_receipt path hb hk hor hhist (.tag hg ht) he
  have hnf : p.inFlow=false := native_outside hb.depth hp
  have hkind : v.val.isAnchorProperty=false := by cases hvv : v.val <;> simp_all [YamlToken.isTagProperty,YamlToken.isAnchorProperty]
  have hh := after_first_ready path hp hnf hclear hpush hv hvl YamlToken.isAnchorProperty hkind
  exact ⟨by simp [propertyRunHasAnchor,hnf,hh.1],hh.2⟩

lemma key_second_anchor {i : String} {s p : ScannerState} {A : Warrant} {key q colon r : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : AtBoundary i s A q) (hk : TImplicitKey key colon ev)
    (hor : EntryOriginIn i A key) (hhist : KeyHistory i s A key)
    (hg : SCNsAnchorProperty key r) (he : skipSep r=skipSep q) :
    propertyRunHasTag p=false ∧ propertyRunFull p=false := by
  obtain ⟨base,v,hclear,hpush,hv,hvl,hanchor,_⟩ := key_first_receipt path hb hk hor hhist (.anchor hg) he
  have hnf : p.inFlow=false := native_outside hb.depth hp
  have hkind : v.val.isTagProperty=false := by cases hvv : v.val <;> simp_all [YamlToken.isTagProperty,YamlToken.isAnchorProperty]
  have hh := after_first_ready path hp hnf hclear hpush hv hvl YamlToken.isTagProperty hkind
  exact ⟨by simp [propertyRunHasTag,hnf,hh.1],hh.2⟩

end L4YAML.Tests.Guards.GrammarBlockPropertyHistory
