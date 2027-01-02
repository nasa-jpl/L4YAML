module
public import L4YAML.Proofs.GrammarEquivalence.PropertyDoubleOrigin

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.IndentStackCover
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.CloseStaleExplicitKey L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.KeySlot L4YAML.Proofs.CursorReplay
open L4YAML.Tests.Guards.IndicatorKindClosure L4YAML.Tests.Guards.TraceIndicatorRoute
open L4YAML.Tests.Guards.PropertyDoubleOrigin
namespace L4YAML.Tests.Guards.ContentFrontierClosure
set_option maxHeartbeats 4000000

private lemma fresh_of_possible_offset {sc p : ScannerState} {c : Char}
    (B : KeysBehindCursor sc)
    (hp : scanNextToken_preprocess sc = .ok (some (p, c)))
    (hposs : p.simpleKey.possible = true)
    (hfresh : p.simpleKey.pos.offset = p.offset) :
    p.simpleKeyAllowed = true := by
  cases hfalse : p.simpleKeyAllowed with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
    have ha : u.simpleKeyAllowed = false := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed,
        saveSimpleKey_allowed] at hfalse
      exact hfalse
    have hkey : p.simpleKey = sc.simpleKey := by
      rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKey,
        (saveSimpleKey_stale ha).1]
      rcases hu with rfl | rfl
      · exact skipToContent_preserves_simpleKey _ _ hw
      · show (unwindIndents w w.col).simpleKey = sc.simpleKey
        rw [unwindIndents_preserves_simpleKey]
        exact skipToContent_preserves_simpleKey _ _ hw
    have hlt := B.1 (by rwa [← hkey] : sc.simpleKey.possible = true)
    have hle := preprocess_offset_ge sc p c hp
    rw [← hkey] at hlt
    omega


private lemma preprocess_allowed_of_line_eq {sc p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess sc = .ok (some (p, c))) (hl : p.line = sc.line) :
    p.simpleKeyAllowed = sc.simpleKeyAllowed := by
  obtain ⟨u, w, hw, hs, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hlu : u.line = w.line := by
    rcases hu with rfl | rfl
    · rfl
    · exact unwindIndents_preserves_line _ _
  have hlw : w.line = sc.line := by
    rw [← hlu, ← hl, hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have haw : w.simpleKeyAllowed = sc.simpleKeyAllowed := by
    unfold skipToContent at hw
    exact skipToContentLoop_allowed_of_line_eq _ hw hlw
  rw [hs, L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_simpleKeyAllowed, saveSimpleKey_allowed]
  rcases hu with rfl | rfl
  · exact haw
  · show (unwindIndents w w.col).simpleKeyAllowed = sc.simpleKeyAllowed
    rw [L4YAML.Proofs.EntryBoundaryLayout.unwindIndents_preserves_simpleKeyAllowed, haw]



/-- A real block end is the last real token after a pop, even after reservation. -/
lemma realPrev_of_pop {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hne : p.indents ≠ s.indents) : RealPrev p := by
  obtain ⟨u,sk,hsk,hsave,hcases⟩ := preprocess_save_elim hp
  have his := skipToContent_preserves_indents s sk hsk
  obtain ⟨ts,t,ht,hv⟩ : ∃ (ts : Array (Positioned YamlToken)) (t : Positioned YamlToken),
      u.tokens = ts.push t ∧ t.val = .blockEnd := by
    rcases hcases with rfl | rfl
    · exact (hne (by rw [hsave,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents,his])).elim
    · rcases unwindIndents_eq_or_blockEnd sk (sk.col : Int) with h | h
      · exact (hne (by rw [hsave,closeStaleExplicitKey_indents,saveSimpleKey_preserves_indents]; rw [h,his])).elim
      · exact h
  have hPrev : RealPrev u := by
    unfold RealPrev
    rw [ht]
    exact realPrev_push_real (by rw [hv]; decide) (by rw [hv]; rfl)
  unfold RealPrev at hPrev ⊢
  rw [hsave,closeStaleExplicitKey_tokens]
  rcases saveSimpleKey_tokens_shape u with hq | ⟨a,ha,hq⟩
  · rw [hq]; exact hPrev
  · rw [hq]; exact realPrev_push_placeholder ha (realPrev_push_placeholder ha hPrev)

/-- A successful property step at block depth leaves its last property's
line, its flags down, and no directives allowed. -/
lemma property_flags_of_prefix {input : String} {s : ScannerState}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0) (hdp : s.directivesPresent = false) (hpl : PropLast s) :
    s.needIndentCheck = false ∧ s.simpleKeyAllowed = false ∧ s.allowDirectives = false := by
  obtain ⟨prev,q,c,path,h0,hq,_,hcs,hc⟩ := property_step_of_prefix path h0 hdp hpl
  have hnf : q.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hq,h0]; rfl
  have hpk : (adOf q).peek? = some c := by rw [adOf_peek]; exact preprocess_some_peek hq
  obtain ⟨hn,hsk⟩ := dispatchContent_prop_flags hpk hcs.2.2 hc
  have ha : (adOf q).allowDirectives = false := allowDirectives_update_false q
  refine ⟨?_,hsk,(L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ hcs.2.2).trans ha⟩
  rw [hn]
  unfold adOf; split <;> exact preprocess_nic_false_of_noflow prev q c hq hnf

/-- A content landing at the top level has a new fresh key. If the prior
token is a property, it was on an earlier line or was popped away. Thus
the left-arm residue is universally impossible. -/
lemma content_left_residue_refuted {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hle : (p.col : Int) ≤ p.currentIndent) :
    ¬ ContentStayResidue s p c := by
  have b := bundle_of_prefix B.2.2.1
  have hnf : p.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,B.2.1]; rfl
  have hf := L4YAML.Proofs.ColFloor.preprocessFloor b.cf b.base p c hp hnf
  have heq : p.currentIndent = (p.col : Int) := by omega
  have hdp : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hc.1
  intro h
  rcases h with hdir | ⟨hnr,hna⟩ | hon
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hallowed,_,_,_⟩ := B.2.2.2.2.1
    have hnil := levelsOf_eq_nil_iff.mp (hallowed hdir)
    have hsz : s.indents.size ≤ 1 := by
      have hh := congrArg List.length hnil
      simp at hh; omega
    have hsc := b.base.currentIndent_of_size_le_one hsz
    have hci := preprocess_currentIndent_le hp b.mono b.base
    omega
  · have hreal := lastReal_of_prefix B.2.2.1 hdp
    by_cases hpl : PropLast s
    · obtain ⟨hnic,hsk,_⟩ := property_flags_of_prefix B.2.2.1 B.2.1 hdp hpl
      have hposs := preprocess_possible_of_live0 ((keyLive_of_prefix B.2.2.1).1 B.2.1) hnf hp
      have hpos := left_preprocess_fresh B.2.2.1 B.2.1 hp hle
      have hflag := fresh_of_possible_offset b.kbc hp hposs (by rw [hpos]; rfl)
      have hline : s.line < p.line := by
        have hge := preprocess_line_ge hp
        by_cases hl : p.line = s.line
        · have h := preprocess_allowed_of_line_eq hp hl
          rw [hsk,hflag] at h
          cases h
        · omega
      by_cases hind : p.indents = s.indents
      · obtain ⟨k,hk,hkp⟩ := hpl.top hreal
        have hkpos : k = s.tokens.size-1 := by
          rw [lastTokenReal_prevRealIdx hreal] at hk
          exact (Option.some.inj hk).symm
        have hpropOnLine := property_last_on_line B.2.2.1 B.2.1 hdp hpl
        have hlineTok : s.tokens[k]!.pos.line = s.line := by
          unfold lastTokenIsNodePropertyOnLine at hpropOnLine
          rw [L4YAML.Proofs.PropsRunLineCoupling.lastRealToken_of_real hreal,← hkpos] at hpropOnLine
          simpa [hkp] using hpropOnLine
        rcases preprocess_tokens_of_indents_eq hp hind with h | ⟨q,hq,h⟩
        · apply hna
          unfold PropAbove
          rw [h]
          exact ⟨k,hk,hkp,by omega⟩
        · apply hna
          unfold PropAbove
          have hlt := prevRealIdx?_lt hk
          rw [h]
          refine ⟨k,by rw [prevRealIdx?_push_placeholder_top hq,prevRealIdx?_push_placeholder_top hq]; exact hk,?_,?_⟩
          · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hlt]
            exact hkp
          · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hlt,hlineTok]
            omega
      · exact hnr (realPrev_of_pop hp hind)
    · have hprev : RealPrev s := ⟨_,lastTokenReal_prevRealIdx hreal,
        nonprop_top_of_not_propLast hreal hpl _ (lastTokenReal_prevRealIdx hreal)⟩
      exact hnr (preprocess_realPrev hprev hp)
  · exact Bool.noConfusion ((landing_on_stack_of_floor_eq heq).symm.trans hon)

/-- The non-node park is right of its line start, or at the root sentinel.
The actual prior step is a property or indicator, except for a root marker. -/
lemma nonnode_col_or_root {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hn : ¬ NodeLast s) : 0 < s.col ∨ s.currentIndent < 0 := by
  by_cases htop : s.currentIndent < 0
  · exact .inr htop
  · left
    have hdp : s.directivesPresent = false := by
      rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
      exact hc.1
    by_cases hpl : PropLast s
    · have hflag := (property_flags_of_prefix B.2.2.1 B.2.1 hdp hpl).2.1
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hls⟩ := B.2.2.2.2.1
      by_cases he : s.col = 0
      · have := hls he
        rw [hflag] at this
        cases this
      · omega
    · obtain ⟨u,hu,hkind⟩ := last_block_indicator_at_open_level B.2.2.1 B.2.1 hdp (by omega) hn hpl
      have hwd : L4YAML.Proofs.StepFacts.indicator u.val = some 1 := by
        rcases hkind with h | h | h <;> rw [h] <;> rfl
      have h := (L4YAML.Proofs.StepFacts.behind_of_prefix B.2.2.1).1 u (by rw [hu]; simp) 1 (by rw [hwd]; simp)
      omega

/-- Carry the real top property and the second real property (if present)
through a preprocessing that kept the stack, past two reserved slots. -/
lemma prop_top_kept {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hdp : s.directivesPresent = false) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hkeep : p.indents = s.indents) (hpl : PropLast s) :
    ∃ k, prevRealIdx? p.tokens p.tokens.size = some k ∧ p.tokens[k]! = s.tokens[s.tokens.size - 1]! ∧
      p.tokens[k]!.val.isNodeProperty = true ∧
      (PropFull s → ∃ j, prevRealIdx? p.tokens k = some j ∧ p.tokens[j]!.val.isNodeProperty = true) := by
  have hreal := lastReal_of_prefix path hdp
  obtain ⟨i,hi,hip⟩ := hpl.top hreal
  rw [lastTokenReal_prevRealIdx hreal] at hi
  obtain rfl := Option.some.inj hi
  let k := s.tokens.size - 1
  have hklt : k < s.tokens.size := by have := hreal.1; dsimp [k]; omega
  have hk : prevRealIdx? s.tokens s.tokens.size = some k := lastTokenReal_prevRealIdx hreal
  rcases preprocess_tokens_of_indents_eq hp hkeep with he | ⟨a,ha,he⟩
  · rw [he]
    refine ⟨k,hk,rfl,hip,?_⟩
    exact full_prev_property
  · rw [he]
    refine ⟨k,by rw [prevRealIdx?_push_placeholder_top ha,prevRealIdx?_push_placeholder_top ha]; exact hk,?_,?_,?_⟩
    · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hklt]
    · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ hklt]
      exact hip
    · intro hfull
      obtain ⟨j,hj,hjp⟩ := full_prev_property hfull
      have hjlt := prevRealIdx?_lt hj
      refine ⟨j,?_,?_⟩
      · rw [prevRealIdx?_push k (by rw [Array.size_push]; omega),prevRealIdx?_push k (by omega)]
        exact hj
      · rw [push_getElem!_below _ (by rw [Array.size_push]; omega),push_getElem!_below _ (by dsimp [k] at hklt; omega)]
        exact hjp

/-- All content owed behind a non-node now reduces precisely to an ALIAS that
follows a property. Left, under-run, dangling, duplicate, full, and other
property arms have actual native payments or are impossible. -/
lemma content_owed_only_alias {input : String} {s p t : ScannerState} {c : Char}
    (B : BaseStep input s t) (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hc : ContentStep p t c) (hn : ¬ NodeLast s)
    (ho : ContentOwed ⟨input.toList,0⟩ s p c) : c = '*' ∧ PropLast s := by
  rcases ho with ⟨hr,hres,_,hdup,hopen,hfull,_⟩ | ⟨hle,hres⟩
  · have hf := floor_of_right hp (notBoundary_of_col0 hc.not_boundary) hr
    have hcol := nonnode_col_or_root B hp hc hn
    have hne := content_ne_comment hc.2.2
    rcases hres with hfin | hund | ⟨hchar,hpl,hrest⟩
    · obtain ⟨a,z,hcorr,_,_,_,hlast⟩ := hfin
      have hstay := hlast.resolve_left hn
      have hdp : s.directivesPresent = false := by
        rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
        exact hc.1
      have hdir := (property_flags_of_prefix B.2.2.1 B.2.1 hdp hstay.1).2.2
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hls⟩ := B.2.2.2.2.1
      exact (hopen ⟨propOpen_of_stayProp B.1 B.2.1 hp hcorr hls hstay,hdir⟩).elim
    · exact (by have := hund.col hp hne hcol; omega)
    · by_cases hal : c = '*'
      · exact ⟨hal,hpl⟩
      · have hpr : c = '&' ∨ c = '!' := by
          rcases hchar with h | h | h
          · exact .inl h
          · exact .inr h
          · exact (hal h).elim
        have hdp : s.directivesPresent = false := by
          rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
          exact hc.1
        have hdir := (property_flags_of_prefix B.2.2.1 B.2.1 hdp hpl).2.2
        have hkeep := (preprocess_indents_or_underIndent (h_nb := notBoundary_of_col0 hc.not_boundary) hp).resolve_right (by omega)
        obtain ⟨k,hk,hget,hkp,hprev⟩ := prop_top_kept B.2.2.1 hdp hp hkeep hpl
        have hreal := lastReal_of_prefix B.2.2.1 hdp
        rcases hrest with hbad | hbad | hbad | hbad | hbad | hbad
        · exact (hal hbad).elim
        · obtain ⟨j,hj,hjp⟩ := hprev hbad
          exact (hfull ⟨hdir,hpr,k,j,hk,hkp,hj,hjp⟩).elim
        · obtain ⟨hca,u,hu,hua⟩ := hbad
          have he : s.tokens[s.tokens.size-1]! = u := by
            rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by have := hreal.1; omega)] at hu
            exact (getElem!_pos s.tokens _ (by have := hreal.1; omega)).trans (Option.some.inj hu)
          exact (hdup ⟨hdir,k,hk,.inl ⟨hca,by rw [hget,he]; exact hua⟩⟩).elim
        · obtain ⟨hct,u,hu,hut⟩ := hbad
          have he : s.tokens[s.tokens.size-1]! = u := by
            rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by have := hreal.1; omega)] at hu
            exact (getElem!_pos s.tokens _ (by have := hreal.1; omega)).trans (Option.some.inj hu)
          exact (hdup ⟨hdir,k,hk,.inr ⟨hct,by rw [hget,he]; exact hut⟩⟩).elim
        · omega
        · exact (by have := hbad.col hp hne hcol; omega)
  · exact (content_left_residue_refuted B hp hc hle hres).elim



open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.TraceSidesCensus


end L4YAML.Tests.Guards.ContentFrontierClosure
