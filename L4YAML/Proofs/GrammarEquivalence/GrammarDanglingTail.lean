module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFirstDash

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.IndentStackMono
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarPropertyRunReceipt
namespace L4YAML.Tests.Guards.GrammarDanglingTail
abbrev PT := Positioned YamlToken

/-- A trailing adjacent property prefix is safe at a physical stack
floor exactly when no kind repeats and every property stands to the
right of that floor. Earlier nonproperty tokens end the scan. -/
inductive GoodProps (ts : Array PT) (w : Int) : Nat → Prop where
  | zero : GoodProps ts w 0
  | stop {j} : ts[j]!.val≠.placeholder → ts[j]!.val.isNodeProperty=false → GoodProps ts w (j+1)
  | placeholder {j} : ts[j]!.val=.placeholder → GoodProps ts w j → GoodProps ts w (j+1)
  | property {j} : ts[j]!.val.isNodeProperty=true → w<(ts[j]!.pos.col:Int) →
      (ts[j]!.val.isAnchorProperty=true → (propsBlockScanLoop ts j).1=false) →
      (ts[j]!.val.isTagProperty=true → (propsBlockScanLoop ts j).2.1=false) →
      GoodProps ts w j → GoodProps ts w (j+1)

lemma GoodProps.no_excess {ts : Array PT} {w : Int} {n : Nat} (h : GoodProps ts w n) :
    (propsBlockScanLoop ts n).2.2=none := by
  induction h with
  | zero => rfl
  | stop hph hn => simp [propsBlockScanLoop,hph,hn]
  | placeholder hp _ ih => simp [propsBlockScanLoop,hp,ih]
  | @property j hp hc ha ht _ ih =>
    have hph := not_placeholder_of_isNodeProperty hp
    unfold propsBlockScanLoop
    simp only [hph,Bool.false_eq_true,↓reduceIte,hp,ih]
    cases ha' : ts[j]!.val.isAnchorProperty <;> cases ht' : ts[j]!.val.isTagProperty <;> simp_all

lemma GoodProps.cross_above {ts : Array PT} {w : Int} {n : Nat}
    (h : GoodProps ts w n) (p : YamlPos) (hp : propsBlockLineCrossLoop ts n=some p) : w<(p.col:Int) := by
  induction h generalizing p with
  | zero => cases hp
  | stop hph hn => simp [propsBlockLineCrossLoop,hph,hn] at hp
  | placeholder hph _ ih => apply ih; simpa [propsBlockLineCrossLoop,hph] using hp
  | property hv hc _ _ hg ih =>
    have hph := not_placeholder_of_isNodeProperty hv
    unfold propsBlockLineCrossLoop at hp
    simp only [hph,Bool.false_eq_true,↓reduceIte,hv] at hp
    split at hp
    · cases hp; exact ih _ (by assumption)
    · split at hp
      · split at hp
        · cases hp; exact hc
        · cases hp
      · cases hp

/-- The real property at the head of the backward walk stands above the
floor, and the prefix preceding it is itself good. -/
lemma GoodProps.prev_property {ts : Array PT} {w : Int} {n j : Nat}
    (hg : GoodProps ts w n) (hj : prevRealIdx? ts n=some j) (hp : ts[j]!.val.isNodeProperty=true) :
    w<(ts[j]!.pos.col:Int) ∧ GoodProps ts w j := by
  induction hg with
  | zero => cases hj
  | stop hn hnp =>
    unfold prevRealIdx? at hj; simp [hn] at hj; subst j; simp_all
  | placeholder hv _ ih =>
    apply ih
    simpa [prevRealIdx?,hv] using hj
  | property hprop hcol _ _ hg _ =>
    have hph := not_placeholder_of_isNodeProperty hprop
    unfold prevRealIdx? at hj
    simp only [hph,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at hj
    subst j; exact ⟨hcol,hg⟩

lemma GoodProps.congr {a b : Array PT} {n : Nat} {w : Int}
    (h : GoodProps a w n) (he : ∀ j, j<n → b[j]! = a[j]!) : GoodProps b w n := by
  induction h with
  | zero => exact .zero
  | stop hn hp => exact .stop (by rwa [he _ (by omega)]) (by rwa [he _ (by omega)])
  | placeholder hv _ ih => exact .placeholder (by rwa [he _ (by omega)]) (ih fun j hj => he j (by omega))
  | @property j hv hc ha ht hg ih =>
    have hloop := propsBlockScanLoop_congr_below j (fun j hj => he j (by omega))
    apply GoodProps.property (by rwa [he _ (by omega)]) (by rwa [he _ (by omega)])
    · intro h; rw [hloop]; apply ha; rwa [he _ (by omega)] at h
    · intro h; rw [hloop]; apply ht; rwa [he _ (by omega)] at h
    · exact ih (fun j hj => he j (by omega))


lemma GoodProps.push_placeholder {ts : Array PT} {w : Int} {t : PT}
    (h : GoodProps ts w ts.size) (hv : t.val=.placeholder) :
    GoodProps (ts.push t) w (ts.push t).size := by
  rw [Array.size_push]
  exact .placeholder (by rwa [push_getElem!_top]) (h.congr fun j hj => push_getElem!_below j hj)

lemma GoodProps.push_nonprop {ts : Array PT} {w : Int} {t : PT}
    (hn : t.val≠.placeholder) (hv : t.val.isNodeProperty=false) :
    GoodProps (ts.push t) w (ts.push t).size := by
  rw [Array.size_push]
  exact .stop (by rwa [push_getElem!_top]) (by rwa [push_getElem!_top])

lemma GoodProps.push_prop {ts : Array PT} {w : Int} {t : PT}
    (h : GoodProps ts w ts.size) (hv : t.val.isNodeProperty=true) (hc : w<(t.pos.col:Int))
    (ha : t.val.isAnchorProperty=true → (propsBlockScanLoop ts ts.size).1=false)
    (ht : t.val.isTagProperty=true → (propsBlockScanLoop ts ts.size).2.1=false) :
    GoodProps (ts.push t) w (ts.push t).size := by
  rw [Array.size_push]
  have he := propsBlockScanLoop_congr_below ts.size (fun j hj => push_getElem!_below (p:=t) j hj)
  exact .property (by rwa [push_getElem!_top]) (by rwa [push_getElem!_top])
    (fun hh => by rw [he]; apply ha; rwa [push_getElem!_top] at hh)
    (fun hh => by rw [he]; apply ht; rwa [push_getElem!_top] at hh)
    (h.congr fun j hj => push_getElem!_below j hj)

/-- If the backward walk has no adjacent property, the block reader has
both flags clear. -/
lemma props_clear_of_nonprop {ts : Array PT} {n : Nat}
    (h : ∀ j, prevRealIdx? ts n=some j → ts[j]!.val.isNodeProperty=false) :
    propsBlockScanLoop ts n=(false,false,none) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases hh : ts[n]!.val=.placeholder
    · have he : prevRealIdx? ts (n+1)=prevRealIdx? ts n := by simp [prevRealIdx?,hh]
      rw [propsBlockScanLoop_succ]
      simp [hh,ih (fun j hj => h j (he.trans hj))]
    · have he : prevRealIdx? ts (n+1)=some n := by simp [prevRealIdx?,hh]
      simp [propsBlockScanLoop,hh,h _ he]

lemma good_of_clear {ts : Array PT} {n : Nat} {w : Int}
    (h : ∀ j, prevRealIdx? ts n=some j → ts[j]!.val.isNodeProperty=false) :
    GoodProps ts w n := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    by_cases hh : ts[n]!.val=.placeholder
    · have he : prevRealIdx? ts (n+1)=prevRealIdx? ts n := by simp [prevRealIdx?,hh]
      exact .placeholder hh (ih fun j hj => h j (he.trans hj))
    · have he : prevRealIdx? ts (n+1)=some n := by simp [prevRealIdx?,hh]
      exact .stop hh (h _ he)

lemma GoodProps.start_above {ts : Array PT} {n : Nat} {w : Int}
    (h : GoodProps ts w n) :
    propsRunStart ts n=n ∨ w<(ts[propsRunStart ts n]!.pos.col:Int) := by
  unfold propsRunStart
  cases hj : prevRealIdx? ts n with
  | none => exact .inl rfl
  | some j =>
    by_cases hp : ts[j]!.val.isNodeProperty=true
    · have ⟨hjcol,hprev⟩ := h.prev_property hj hp
      simp only [hp,↓reduceIte]
      cases hk : prevRealIdx? ts j with
      | none => exact .inr hjcol
      | some k =>
        by_cases hkp : ts[k]!.val.isNodeProperty=true
        · have ⟨hkcol,_⟩ := hprev.prev_property hk hkp
          simp [hkp,hkcol]
        · simp [hkp,hjcol]
    · exact .inl (by simp [hp])

lemma no_level_right {s : ScannerState} {p : YamlPos} (hm : Mono s)
    (hr : s.currentIndent<(p.col:Int)) :
    s.indents.any (fun e => e.column == (p.col:Int))=false := by
  rw [Array.any_eq_false]
  intro j hj
  have hle := hm.le_currentIndent s.indents[j] (Array.getElem_mem hj)
  simp only [beq_iff_eq]
  omega

lemma dangling_readings {s : ScannerState}
    (hrun : ∀ st pred, trailingNodeRun? s.tokens=some (st,pred) →
      s.indents.any (fun e => e.column == (s.tokens[st]!.pos.col:Int))=false)
    (hex : crossedPropsExcessPos? s.tokens=none)
    (hcross : runLineCrossDanglingPos? s.tokens s.indents=none) :
    danglingNodePos? s=none := by
  unfold danglingNodePos?
  split
  · rfl
  · cases hr : trailingNodeRun? s.tokens with
    | none => rfl
    | some pair =>
      obtain ⟨st,pred⟩ := pair
      have h := hrun st pred hr
      simp only [h,hex,hcross,Bool.false_eq_true,↓reduceIte]
      cases pred <;> simp

lemma cross_none_above {s : ScannerState} (hm : Mono s)
    (hcross : ∀ p, runLineCrossPos? s.tokens=some p → s.currentIndent<(p.col:Int))
    (hbody : ∀ p, bodyLineCrossPos? s.tokens=some p → s.currentIndent<(p.col:Int)) :
    runLineCrossDanglingPos? s.tokens s.indents=none := by
  unfold runLineCrossDanglingPos?
  split
  · rename_i p hp
    rw [no_level_right hm (hcross p hp)]
    simp only [Bool.false_eq_true,↓reduceIte]
    split
    · rename_i b hb
      rw [no_level_right hm (hbody b hb)]
      rfl
    · rfl
  · rfl

/-- The native property-only suffix is legitimate at a block floor. -/
lemma property_dangling_clean {s : ScannerState} {j : Nat} (hm : Mono s)
    (hlast : prevRealIdx? s.tokens s.tokens.size=some j)
    (hprop : s.tokens[j]!.val.isNodeProperty=true)
    (hg : GoodProps s.tokens s.currentIndent s.tokens.size) : danglingNodePos? s=none := by
  have hlt := prevRealIdx?_lt hlast
  have hgap := fun m (hm : j<m) (hms : m<s.tokens.size) => prevRealIdx?_gap hlast m hm hms
  have hscan := propsBlockScanLoop_skip_gap s.tokens.size (show j<s.tokens.size from hlt) hgap
  have hcross := propsBlockLineCrossLoop_skip_gap s.tokens.size (show j<s.tokens.size from hlt) hgap
  apply dangling_readings
  · intro st pred hr
    rw [trailingNodeRun?_of_lastProp hlast hprop] at hr
    have he := (Prod.mk.inj (Option.some.inj hr)).1
    subst st
    have hst : propsRunStart s.tokens s.tokens.size≠s.tokens.size := by
      unfold propsRunStart
      rw [hlast]
      simp only [hprop,↓reduceIte]
      split
      · rename_i k hk
        have := prevRealIdx?_lt hk
        split <;> omega
      · omega
    exact no_level_right hm ((hg.start_above).resolve_left hst)
  · unfold crossedPropsExcessPos?
    have hx : crossedPropsExcessIdx? s.tokens=none := by
      unfold crossedPropsExcessIdx?
      rw [hlast]
      simp only [hprop,↓reduceIte]
      rw [←hscan]
      exact hg.no_excess
    rw [hx]
  · apply cross_none_above hm
    · intro p hp
      unfold runLineCrossPos? at hp
      rw [hlast] at hp
      simp only [hprop,↓reduceIte] at hp
      rw [←hcross] at hp
      exact hg.cross_above p hp
    · intro p hp
      rw [bodyLineCrossPos?_none_of_last hlast (isNodeProperty_not_isNodeBody hprop)] at hp
      cases hp

lemma body_run_eq {ts : Array PT} {i : Nat}
    (hlast : prevRealIdx? ts ts.size=some i) (hb : ts[i]!.val.isNodeBody=true) :
    trailingNodeRun? ts=some (propsRunStart ts i,prevRealIdx? ts (propsRunStart ts i)) := by
  have hnp : ts[i]!.val.isNodeProperty=false := by cases he : ts[i]!.val <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty]
  unfold trailingNodeRun? propsRunStart
  rw [hlast]
  simp only [hnp,hb,Bool.false_eq_true,↓reduceIte]

/-- A completed scalar/alias at an original owner floor: both the body
and every property above its owner are clear of the native stack. -/
lemma body_dangling_clean {s : ScannerState} {i : Nat} (hm : Mono s)
    (hlast : prevRealIdx? s.tokens s.tokens.size=some i)
    (hbody : s.tokens[i]!.val.isNodeBody=true)
    (hcol : s.currentIndent<(s.tokens[i]!.pos.col:Int))
    (hg : GoodProps s.tokens s.currentIndent i) : danglingNodePos? s=none := by
  have hnp : s.tokens[i]!.val.isNodeProperty=false := by cases hv : s.tokens[i]!.val <;> simp_all [YamlToken.isNodeBody,YamlToken.isNodeProperty]
  apply dangling_readings
  · intro st pred hr
    rw [body_run_eq hlast hbody] at hr
    have he := (Prod.mk.inj (Option.some.inj hr)).1
    subst st
    rcases hg.start_above with he|ha
    · exact no_level_right hm (by rwa [he])
    · exact no_level_right hm ha
  · unfold crossedPropsExcessPos?
    have hx : crossedPropsExcessIdx? s.tokens=none := by
      unfold crossedPropsExcessIdx?
      rw [hlast]
      simp only [hnp,hbody,Bool.false_eq_true,↓reduceIte]
      exact hg.no_excess
    rw [hx]
  · apply cross_none_above hm
    · intro p hp
      unfold runLineCrossPos? at hp
      rw [hlast] at hp
      simp only [hnp,hbody,Bool.false_eq_true,↓reduceIte] at hp
      split at hp
      · rename_i b hb
        cases hp; exact hg.cross_above _ hb
      · split at hp
        · split at hp
          · cases hp; exact hcol
          · cases hp
        · cases hp
    · intro p hp
      unfold bodyLineCrossPos? at hp
      rw [hlast] at hp
      simp only [hbody,↓reduceIte] at hp
      split at hp
      · split at hp
        · cases hp; exact hcol
        · cases hp
      · cases hp

/-- The matching close reads the collection's original opening position
and original property prefix, not the interior of its flow. -/
lemma flow_dangling_clean {s : ScannerState} {i o : Nat} (hm : Mono s)
    (hlast : prevRealIdx? s.tokens s.tokens.size=some i)
    (hcl : s.tokens[i]!.val.isFlowClose=true) (hop : flowOpenIdx? s.tokens i=some o)
    (hcol : s.indents.any (fun e => e.column == (s.tokens[o]!.pos.col:Int))=false)
    (hg : GoodProps s.tokens s.currentIndent o) : danglingNodePos? s=none := by
  have hnp := isFlowClose_not_isNodeProperty hcl
  have hnb := isFlowClose_not_isNodeBody hcl
  apply dangling_readings
  · intro st pred hr
    unfold trailingNodeRun? at hr
    rw [hlast] at hr
    simp only [hnp,hnb,hcl,Bool.false_eq_true,↓reduceIte,hop] at hr
    have he := (Prod.mk.inj (Option.some.inj hr)).1
    subst st
    rcases hg.start_above with he|ha
    · rwa [he]
    · exact no_level_right hm ha
  · unfold crossedPropsExcessPos?
    have hx : crossedPropsExcessIdx? s.tokens=none := by
      unfold crossedPropsExcessIdx?
      rw [hlast]
      simp only [hnp,hnb,hcl,Bool.false_eq_true,↓reduceIte,hop]
      exact hg.no_excess
    rw [hx]
  · apply cross_none_above hm
    · intro p hp
      unfold runLineCrossPos? at hp
      rw [hlast] at hp
      simp only [hnp,hnb,hcl,Bool.false_eq_true,↓reduceIte,hop] at hp
      exact hg.cross_above _ hp
    · intro p hp
      rw [bodyLineCrossPos?_none_of_last hlast hnb] at hp
      cases hp

lemma GoodProps.preprocess {s p : ScannerState} {c : Char}
    (h : GoodProps s.tokens s.currentIndent s.tokens.size)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    GoodProps p.tokens p.currentIndent p.tokens.size := by
  by_cases hi : p.indents=s.indents
  · have he : p.currentIndent=s.currentIndent := by simp [ScannerState.currentIndent,hi]
    rw [he]
    rcases preprocess_tokens_of_indents_eq hp hi with ht|⟨v,hv,ht⟩
    · rwa [ht]
    · rw [ht]; exact (h.push_placeholder hv).push_placeholder hv
  · exact good_of_clear (preprocess_pop_pred_nonprop hp hi)

lemma GoodProps.ad {s : ScannerState}
    (h : GoodProps s.tokens s.currentIndent s.tokens.size) :
    GoodProps (adOf s).tokens (adOf s).currentIndent (adOf s).tokens.size := by
  unfold adOf; split <;> exact h

lemma structural_clean {s : ScannerState}
    (h : ∀ j, prevRealIdx? s.tokens s.tokens.size=some j →
      s.tokens[j]!.val.isNodeBody=false ∧ s.tokens[j]!.val.isNodeProperty=false ∧ s.tokens[j]!.val.isFlowClose=false) :
    danglingNodePos? s=none := by
  unfold danglingNodePos? trailingNodeRun?
  split
  · rfl
  · cases he : prevRealIdx? s.tokens s.tokens.size with
    | none => rfl
    | some j =>
      obtain ⟨hb,hp,hf⟩ := h j he
      simp [hp,hb,hf]

lemma actual_body_clean {s t : ScannerState} {c : Char}
    (hm : Mono t) (hd : scanNextToken_dispatchContent s c=.ok t)
    (hc : c≠'&') (ht : c≠'!')
    (hr : s.currentIndent<(s.currentPos.col:Int))
    (hg : GoodProps s.tokens s.currentIndent s.tokens.size) :
    danglingNodePos? t=none := by
  obtain ⟨v,hv,he⟩ := dispatchContent_tokens_push hd hc ht
  have hi := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hd
  have hcurrent : t.currentIndent=s.currentIndent := by simp [ScannerState.currentIndent,hi]
  have hn : v≠.placeholder := by intro h; rw [h] at hv; contradiction
  apply body_dangling_clean (i:=s.tokens.size) hm
  · rw [he,Array.size_push,prevRealIdx?_push_top hn]
  · rwa [he,push_getElem!_top]
  · rwa [he,push_getElem!_top,hcurrent]
  · rw [hcurrent]; exact hg.congr (fun j hj => by rw [he,push_getElem!_below j hj])

lemma actual_property_good {s t : ScannerState} {c : Char}
    (hm : Mono t) (hd : scanNextToken_dispatchContent s c=.ok t)
    (hc : c='&' ∨ c='!')
    (hr : s.currentIndent<(s.currentPos.col:Int))
    (hg : GoodProps s.tokens s.currentIndent s.tokens.size)
    (ha : c='&' → (propsBlockScanLoop s.tokens s.tokens.size).1=false)
    (ht : c='!' → (propsBlockScanLoop s.tokens s.tokens.size).2.1=false) :
    GoodProps t.tokens t.currentIndent t.tokens.size ∧ danglingNodePos? t=none := by
  have hi := L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hd
  have hcurrent : t.currentIndent=s.currentIndent := by simp [ScannerState.currentIndent,hi]
  have hmain : ∃ v : PT, t.tokens=s.tokens.push v ∧ v.val.isNodeProperty=true ∧
      v.pos=s.currentPos ∧ (v.val.isAnchorProperty=true → c='&') ∧
      (v.val.isTagProperty=true → c='!') := by
    rcases hc with rfl|rfl
    · obtain ⟨name,he⟩ := dispatchContent_anchor_tokens hd
      exact ⟨_,he,rfl,rfl,by simp,by simp [YamlToken.isTagProperty]⟩
    · obtain ⟨handle,suffix,he⟩ := dispatchContent_tag_tokens hd
      exact ⟨_,he,rfl,rfl,by simp [YamlToken.isAnchorProperty],by simp⟩
  obtain ⟨v,he,hv,hpos,hak,htk⟩ := hmain
  have hg' : GoodProps t.tokens t.currentIndent t.tokens.size := by
    rw [he,hcurrent]
    exact hg.push_prop hv (by rwa [hpos]) (fun hh => ha (hak hh)) (fun hh => ht (htk hh))
  refine ⟨hg',?_⟩
  apply property_dangling_clean (j:=s.tokens.size) hm
  · rw [he,Array.size_push,prevRealIdx?_push_top (fun hh => by rw [hh] at hv; contradiction)]
  · rwa [he,push_getElem!_top]
  · exact hg'

end L4YAML.Tests.Guards.GrammarDanglingTail
