module
public import L4YAML.Proofs.GrammarEquivalence.FlowPropertyTransport
public import L4YAML.Proofs.GrammarEquivalence.FlowLoopNoSeparator
public import L4YAML.Proofs.GrammarEquivalence.FlowFloorPayer

@[expose] public section
set_option autoImplicit true

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.DirectiveRuns (toks)
open L4YAML.Tests.Guards.TypedFlowClosure
open L4YAML.Tests.Guards.TypedDepthBridge
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FlowInterior
open L4YAML.Tests.Guards.FlowLoopNoSeparator
open L4YAML.Tests.Guards.FlowCloseReduction
open L4YAML.Tests.Guards.FlowFloorPayer

namespace L4YAML.Tests.Guards.FlowEntryReduction

def Closer (p : ParseState) : Prop :=
  p.peek? = some .flowSequenceEnd ∨ p.peek? = some .flowMappingEnd

def Boundary (p : ParseState) : Prop :=
  p.peek? = some .flowEntry ∨ Closer p

def Frame (ts : Array (Positioned YamlToken)) (b : Bool) (p : ParseState) : Prop :=
  p.tokens = ts ∧ ∃ outer : List Bool, checked ((toks ts).take p.pos) = some (outer ++ [b])

/-- A flow entry starts directly after its opener or an entry comma at
the same typed collection, not an arbitrary cursor of equal numerical depth. -/
def Site (ts : Array (Positioned YamlToken)) (b : Bool) (p : ParseState) : Prop :=
  Frame ts b p ∧ ∃ prev : ParseState, prev.tokens = ts ∧ prev.advance.pos = p.pos ∧
    (prev.peek? = some (if b then .flowSequenceStart else .flowMappingStart) ∨
     prev.peek? = some .flowEntry)

lemma frame_keep {ts : Array (Positioned YamlToken)} {b : Bool} {p q : ParseState}
    (h : Frame ts b p) (ht : q.tokens = p.tokens) (hp : q.pos = p.pos) : Frame ts b q := by
  obtain ⟨he,outer,hc⟩ := h
  exact ⟨ht.trans he,outer,by rwa [hp]⟩

lemma site_keep {ts : Array (Positioned YamlToken)} {b : Bool} {p q : ParseState}
    (h : Site ts b p) (ht : q.tokens = p.tokens) (hp : q.pos = p.pos) : Site ts b q := by
  obtain ⟨hf,prev,hpt,hpp,hpk⟩ := h
  exact ⟨frame_keep hf ht hp,prev,hpt,hpp.trans hp.symm,hpk⟩

lemma frame_positive {input : String} {ts : Array (Positioned YamlToken)} {b : Bool} {p : ParseState}
    (hs : scanFiltered input = .ok ts) (hf : Frame ts b p) (hp : p.pos ≤ ts.size) :
    0 < flowNesting ts p.pos := by
  obtain ⟨_,outer,he⟩ := hf
  obtain ⟨st,hst,hlen⟩ := checked_prefix_depth hs p.pos hp
  rw [he] at hst
  have heq := Option.some.inj hst
  rw [←heq] at hlen
  simp at hlen
  omega

lemma frame_inside {input : String} {ts : Array (Positioned YamlToken)} {b : Bool} {p : ParseState}
    (hs : scanFiltered input = .ok ts) (hf : Frame ts b p) : p.pos < ts.size := by
  have hbound : p.pos ≤ ts.size := by
    by_cases hl : p.pos ≤ ts.size
    · exact hl
    · obtain ⟨_,outer,he⟩ := hf
      have heq : (toks ts).take p.pos = toks ts := List.take_of_length_le (by simpa [toks] using show ts.size ≤ p.pos by omega)
      rw [heq,typed_filtered hs] at he
      have heq := Option.some.inj he
      simp at heq
  have hpos := frame_positive hs hf hbound
  have hi := inside_before_end hs hf.1 hpos
  omega

lemma frame_span {input : String} {ts : Array (Positioned YamlToken)} {b : Bool}
    {p q : ParseState} (hs : scanFiltered input = .ok ts) (h : Frame ts b p)
    (hspan : Span p q) : Frame ts b q := by
  obtain ⟨ht,outer,he⟩ := h
  have hl := frame_inside hs (show Frame ts b p from ⟨ht,outer,he⟩)
  obtain ⟨st,hst,hlen⟩ := checked_prefix_depth hs p.pos (by omega)
  rw [he] at hst
  have hst' := Option.some.inj hst
  rw [←hst'] at hlen
  have hpos : 0 < flowNesting ts p.pos := by simp at hlen; omega
  have hsame := hspan.2.2.1
  rw [ht] at hsame
  have hqlt : q.pos < ts.size := by
    have hh := inside_before_end hs (hspan.1.trans ht) (by rwa [hsame])
    omega
  obtain ⟨ending,heq,hkeep,hendlen⟩ := scanned_stack_prefix hs p.pos (q.pos-p.pos)
    (by have := hspan.2.1; omega)
    (fun i hi hj => by
      have hq := hspan.2.2.2 i hi (by have := hspan.2.1; omega)
      rwa [ht] at hq)
    he hlen
  rw [show p.pos+(q.pos-p.pos)=q.pos by have := hspan.2.1; omega] at heq hendlen
  have hlenEq : ending.length = (outer++[b]).length := by rw [hendlen,hsame,hlen]
  have heq' : ending = outer++[b] := by
    rwa [List.take_of_length_le (by omega : ending.length ≤ (outer++[b]).length)] at hkeep
  exact ⟨hspan.1.trans ht,outer,by rwa [heq'] at heq⟩

lemma site_after_open {input : String} {ts : Array (Positioned YamlToken)} {b : Bool} {p : ParseState}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : p.peek? = some (if b then .flowSequenceStart else .flowMappingStart)) :
    Site ts b p.advance := by
  have hi := pos_lt_of_peek hp
  have hi' : p.pos < ts.size := by rwa [←ht]
  obtain ⟨outer,he,hlen⟩ := checked_prefix_depth hs p.pos (by omega)
  obtain ⟨st,hst,_⟩ := checked_prefix_depth hs (p.pos+1) (by omega)
  have hstep := prefix_step hi' he hst
  have hv := peek_val hp
  have hv' : ts[p.pos].val = (if b then .flowSequenceStart else .flowMappingStart) := by
    subst ts; exact hv
  rw [hv'] at hstep
  have hsEq : st = outer ++ [b] := by cases b <;> simp [checkedStep] at hstep ⊢ <;> exact hstep.symm
  exact ⟨⟨ht,outer,by rw [←hsEq]; exact hst⟩,p,ht,rfl,.inl hp⟩

lemma site_after_comma {input : String} {ts : Array (Positioned YamlToken)} {b : Bool} {p : ParseState}
    (hs : scanFiltered input = .ok ts) (hf : Frame ts b p)
    (hp : p.peek? = some .flowEntry) : Site ts b p.advance :=
  ⟨frame_span hs hf (Span.advance_neutral hp rfl),p,hf.1,rfl,.inr hp⟩

/-- The remaining marker premises are local to one entry at an actual
typed collection entry site. They do not assume any flow-loop endpoint. -/
def SeqEntries (ts : Array (Positioned YamlToken)) : Prop :=
  (∀ p k v q, Site ts true p → p.peek? = some .key →
      parseSinglePairMapping p k = .ok (v,q) → Boundary q) ∧
  (∀ p k v q, Site ts true p → p.peek? ≠ some .key → p.peek? ≠ some .flowSequenceEnd →
      parseNode p k = .ok (v,q) → Boundary q)

def MapEntries (ts : Array (Positioned YamlToken)) : Prop :=
  (∀ p k key r val q savedPath keyContent, Site ts false p → p.peek? = some .key →
      parseExplicitKey p.advance k = .ok (key,r) →
      parseFlowMappingValue r k savedPath keyContent = .ok (val,q) → Boundary q) ∧
  (∀ p k key r val q savedPath keyContent, Site ts false p →
      p.peek? ≠ some .key → p.peek? ≠ some .flowMappingEnd →
      parseNode p k = .ok (key,r) →
      parseFlowMappingValue r k savedPath keyContent = .ok (val,q) → Boundary q)

lemma seq_closer {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (hentries : SeqEntries ts)
    (ps : ParseState) (fuel : Nat) (items res : Array YamlValue) (q : ParseState)
    (hf : Enough ps fuel items.size) (hframe : Frame ts true ps)
    (hctx : (items.size = 0 → Site ts true ps) ∧ (items.size > 0 → Boundary ps))
    (h : parseFlowSequenceLoop ps fuel items = .ok (res,q)) : Closer q := by
  induction fuel generalizing ps items with
  | zero => unfold Enough at hf; split at hf <;> omega
  | succ k ih =>
    unfold parseFlowSequenceLoop at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    next he =>
      simp only [Except.ok.injEq] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj h
      exact .inl he
    next hne =>
      have go (X p' : ParseState) (v : YamlValue)
          (hst : Site ts true X) (hsp : Span X p') (hbd : Boundary p')
          (hc : CF ps p') (hg : items.size ≠ 0 → ps.pos < p'.pos ∧ ps.pos < ps.tokens.size)
          (hl : parseFlowSequenceLoop p' k (items.push v) = .ok (res,q)) :
          Closer q := by
        exact ih _ _ (enoughNext hf (by simp) hc hg)
          (frame_span hs hst.1 hsp) ⟨fun he => by simp at he,fun _ => hbd⟩ hl
      split at h
      · rename_i hi
        split at h
        next hfe =>
          have hlt := pos_lt_of_peek hfe
          have ha : CF ps ps.advance := CF.advance_neutral hfe rfl
          have hsite := site_after_comma hs hframe hfe
          split at h
          next hk =>
            split at h
            next => simp at h
            next r hr =>
              obtain ⟨mv,p'⟩ := r
              dsimp only [] at h
              let X := { ps.advance with currentPath := ps.advance.currentPath.push (.index items.size) }
              have hk' : X.peek? = some .key := hk
              have hsite' : Site ts true X := site_keep hsite rfl rfl
              have hc := parseSinglePairMapping_cf (parseNode_cf_all k) _ k (by omega) hk' mv p' hr
              have sp := parseSinglePairMapping_floor (parseNode_floor_all k) _ k (by omega) hk' mv p' hr
              have hbd := hentries.1 X k mv p' hsite' hk' hr
              have hstep : CF ps {p' with currentPath := ps.advance.currentPath} :=
                CF.trans ha (CF.trans (CF.withField _ _) (CF.trans hc (CF.withField _ _)))
              exact go X {p' with currentPath := ps.advance.currentPath} mv hsite' (Span.trans sp (Span.withField _ _)) hbd hstep
                (fun _ => by
                  have := hc.2.1; change ps.pos+1 ≤ p'.pos at this
                  exact ⟨by change ps.pos < p'.pos; omega,hlt⟩) h
          next he =>
            simp only [Except.ok.injEq] at h
            obtain ⟨_,rfl⟩ := Prod.mk.inj h
            exact .inl he
          next hk he =>
            split at h
            next => simp at h
            next r hr =>
              obtain ⟨v,p'⟩ := r
              dsimp only [] at h
              let X := { ps.advance with currentPath := ps.advance.currentPath.push (.index items.size) }
              have hsite' : Site ts true X := site_keep hsite rfl rfl
              have hc := parseNode_cf _ k v p' hr
              have sp := parseNode_floor X k v p' hr
              have hbd := hentries.2 X k v p' hsite' hk he hr
              have hstep : CF ps {p' with currentPath := ps.advance.currentPath} :=
                CF.trans ha (CF.trans (CF.withField _ _) (CF.trans hc (CF.withField _ _)))
              exact go X {p' with currentPath := ps.advance.currentPath} v hsite' (Span.trans sp (Span.withField _ _)) hbd hstep
                (fun _ => by
                  have := hc.2.1; change ps.pos+1 ≤ p'.pos at this
                  exact ⟨by change ps.pos < p'.pos; omega,hlt⟩) h
        next hfe =>
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          exact (hctx.2 hi).resolve_left hfe
      · rename_i hi
        have hz : items.size = 0 := by omega
        have hsite := hctx.1 hz
        split at h
        next hk =>
          split at h
          next => simp at h
          next r hr =>
            obtain ⟨mv,p'⟩ := r
            dsimp only [] at h
            let X := {ps with currentPath := ps.currentPath.push (.index items.size)}
            have hk' : X.peek? = some .key := hk
            have hsite' : Site ts true X := site_keep hsite rfl rfl
            have hc := parseSinglePairMapping_cf (parseNode_cf_all k) _ k (by omega) hk' mv p' hr
            have sp := parseSinglePairMapping_floor (parseNode_floor_all k) _ k (by omega) hk' mv p' hr
            have hbd := hentries.1 X k mv p' hsite' hk' hr
            have hstep : CF ps {p' with currentPath := ps.currentPath} :=
              CF.trans (CF.withField _ _) (CF.trans hc (CF.withField _ _))
            exact go X {p' with currentPath := ps.currentPath} mv hsite' (Span.trans sp (Span.withField _ _)) hbd hstep
              (fun hn => (hn hz).elim) h
        next he =>
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          exact .inl he
        next hk he =>
          split at h
          next => simp at h
          next r hr =>
            obtain ⟨v,p'⟩ := r
            dsimp only [] at h
            let X := {ps with currentPath := ps.currentPath.push (.index items.size)}
            have hsite' : Site ts true X := site_keep hsite rfl rfl
            have hc := parseNode_cf _ k v p' hr
            have sp := parseNode_floor X k v p' hr
            have hbd := hentries.2 X k v p' hsite' hk he hr
            have hstep : CF ps {p' with currentPath := ps.currentPath} :=
              CF.trans (CF.withField _ _) (CF.trans hc (CF.withField _ _))
            exact go X {p' with currentPath := ps.currentPath} v hsite' (Span.trans sp (Span.withField _ _)) hbd hstep
              (fun hn => (hn hz).elim) h


lemma map_closer {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (hentries : MapEntries ts)
    (ps : ParseState) (fuel : Nat) (items res : Array (YamlValue × YamlValue)) (q : ParseState)
    (hf : Enough ps fuel items.size) (hframe : Frame ts false ps)
    (hctx : (items.size = 0 → Site ts false ps) ∧ (items.size > 0 → Boundary ps))
    (h : parseFlowMappingLoop ps fuel items = .ok (res,q)) : Closer q := by
  induction fuel generalizing ps items with
  | zero => unfold Enough at hf; split at hf <;> omega
  | succ k ih =>
    unfold parseFlowMappingLoop at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    next he =>
      simp only [Except.ok.injEq] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj h
      exact .inr he
    next hne =>
      have go (X p1 p2 : ParseState) (key val : YamlValue)
          (hsX : Site ts false X) (sp1 : Span X p1) (sp2 : Span p1 p2)
          (hbd : Boundary p2)
          (hc : CF ps X) (hc1 : CF X p1) (hc2 : CF p1 p2)
          (hg : items.size ≠ 0 → ps.pos < X.pos ∧ ps.pos < ps.tokens.size)
          (hl : parseFlowMappingLoop p2 k (items.push (key,val)) = .ok (res,q)) :
          Closer q := by
        have hc3 := CF.trans hc (CF.trans hc1 hc2)
        exact ih _ _ (enoughNext hf (by simp) hc3 (fun hn => by
          obtain ⟨hh,hlt⟩ := hg hn
          have hp := hc1.2.1
          have hp2 := hc2.2.1
          exact ⟨by omega,hlt⟩))
          (frame_span hs hsX.1 (Span.trans sp1 sp2))
          ⟨fun he => by simp at he,fun _ => hbd⟩ hl
      split at h
      · rename_i hi
        split at h
        next hfe =>
          have hlt := pos_lt_of_peek hfe
          have ha : CF ps ps.advance := CF.advance_neutral hfe rfl
          have hsite := site_after_comma hs hframe hfe
          have hg : items.size ≠ 0 → ps.pos < ps.advance.pos ∧ ps.pos < ps.tokens.size :=
            fun _ => ⟨by simp [ParseState.advance], hlt⟩
          split at h
          next he =>
            simp only [Except.ok.injEq] at h
            obtain ⟨_,rfl⟩ := Prod.mk.inj h
            exact .inr he
          next hk =>
            split at h
            next => simp at h
            next r hr =>
              obtain ⟨key,p1⟩ := r
              split at h
              next => simp at h
              next r' hr' =>
                obtain ⟨val,p2⟩ := r'
                dsimp only [] at h
                have hc1 := parseExplicitKey_cf (parseNode_cf_all k) ps.advance.advance k
                  (Nat.le_refl _) key p1 hr
                have hc2 := parseFlowMappingValue_cf (parseNode_cf_all k) p1 k
                  (Nat.le_refl _) _ _ val p2 hr'
                have sp1 := parseExplicitKey_floor (parseNode_floor_all k) ps.advance.advance k
                  (Nat.le_refl _) key p1 hr
                have sp2 := parseFlowMappingValue_floor (parseNode_floor_all k) p1 k
                  (Nat.le_refl _) _ _ val p2 hr'
                have hbd := hentries.1 ps.advance k key p1 val p2 _ _ hsite hk hr hr'
                exact go ps.advance p1 p2 key val hsite
                  (Span.trans (Span.advance_neutral hk rfl) sp1) sp2 hbd ha
                  (CF.trans (CF.advance_neutral hk rfl) hc1) hc2 hg h
          next hk he =>
            split at h
            next => simp at h
            next r hr =>
              obtain ⟨key,p1⟩ := r
              split at h
              next => simp at h
              next r' hr' =>
                obtain ⟨val,p2⟩ := r'
                dsimp only [] at h
                have hc1 := parseNode_cf _ k key p1 hr
                have hc2 := parseFlowMappingValue_cf (parseNode_cf_all k) p1 k
                  (Nat.le_refl _) _ _ val p2 hr'
                have sp1 := parseNode_floor ps.advance k key p1 hr
                have sp2 := parseFlowMappingValue_floor (parseNode_floor_all k) p1 k
                  (Nat.le_refl _) _ _ val p2 hr'
                have hbd := hentries.2 ps.advance k key p1 val p2 _ _ hsite he hk hr hr'
                exact go ps.advance p1 p2 key val hsite sp1 sp2 hbd ha hc1 hc2 hg h
        next hfe =>
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          exact (hctx.2 hi).resolve_left hfe
      · rename_i hi
        have hz : items.size = 0 := by omega
        have hsite := hctx.1 hz
        split at h
        next he =>
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h
          exact .inr he
        next hk =>
          split at h
          next => simp at h
          next r hr =>
            obtain ⟨key,p1⟩ := r
            split at h
            next => simp at h
            next r' hr' =>
              obtain ⟨val,p2⟩ := r'
              dsimp only [] at h
              have hc1 := parseExplicitKey_cf (parseNode_cf_all k) ps.advance k
                (Nat.le_refl _) key p1 hr
              have hc2 := parseFlowMappingValue_cf (parseNode_cf_all k) p1 k
                (Nat.le_refl _) _ _ val p2 hr'
              have sp1 := parseExplicitKey_floor (parseNode_floor_all k) ps.advance k
                (Nat.le_refl _) key p1 hr
              have sp2 := parseFlowMappingValue_floor (parseNode_floor_all k) p1 k
                (Nat.le_refl _) _ _ val p2 hr'
              have hbd := hentries.1 ps k key p1 val p2 _ _ hsite hk hr hr'
              exact go ps p1 p2 key val hsite
                (Span.trans (Span.advance_neutral hk rfl) sp1) sp2 hbd (CF.refl _)
                (CF.trans (CF.advance_neutral hk rfl) hc1) hc2 (fun hn => (hn hz).elim) h
        next hk he =>
          split at h
          next => simp at h
          next r hr =>
            obtain ⟨key,p1⟩ := r
            split at h
            next => simp at h
            next r' hr' =>
              obtain ⟨val,p2⟩ := r'
              dsimp only [] at h
              have hc1 := parseNode_cf _ k key p1 hr
              have hc2 := parseFlowMappingValue_cf (parseNode_cf_all k) p1 k
                (Nat.le_refl _) _ _ val p2 hr'
              have sp1 := parseNode_floor ps k key p1 hr
              have sp2 := parseFlowMappingValue_floor (parseNode_floor_all k) p1 k
                (Nat.le_refl _) _ _ val p2 hr'
              have hbd := hentries.2 ps k key p1 val p2 _ _ hsite he hk hr hr'
              exact go ps p1 p2 key val hsite sp1 sp2 hbd (CF.refl _) hc1 hc2 (fun hn => (hn hz).elim) h

lemma any_of_entries {input : String} {ts : Array (Positioned YamlToken)}
    (hs : scanFiltered input = .ok ts) (hseq : SeqEntries ts) (hmap : MapEntries ts) :
    AnyCloser ts := by
  constructor
  · intro p k items q ht hp hf hr
    have hsite := site_after_open (b := true) hs ht hp
    have he : Enough p.advance k (#[] : Array YamlValue).size := by
      unfold Bound rem at hf; unfold Enough
      simp only [Array.size_empty,↓reduceIte]
      omega
    exact seq_closer hs hseq _ k #[] items q he hsite.1
      ⟨fun _ => hsite,fun hh => by simp at hh⟩ hr
  · intro p k items q ht hp hf hr
    have hsite := site_after_open (b := false) hs ht hp
    have he : Enough p.advance k (#[] : Array (YamlValue × YamlValue)).size := by
      unfold Bound rem at hf; unfold Enough
      simp only [Array.size_empty,↓reduceIte]
      omega
    exact map_closer hs hmap _ k #[] items q he hsite.1
      ⟨fun _ => hsite,fun hh => by simp at hh⟩ hr

end L4YAML.Tests.Guards.FlowEntryReduction
