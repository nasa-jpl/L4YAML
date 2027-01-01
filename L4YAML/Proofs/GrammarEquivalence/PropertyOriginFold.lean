module
public import L4YAML.Proofs.GrammarEquivalence.RepairedTraceCut

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute L4YAML.Tests.Guards.PropertyRouteCarrier L4YAML.Tests.Guards.PropertySeqAtRoute
open L4YAML.Tests.Guards.IffGapCensus L4YAML.Tests.Guards.TraceSidesCensus
namespace L4YAML.Tests.Guards.PropertyOriginFold

/-- Only scanner facts characterize the origin. Frame evidence is not part of
this recognizer; it is kept separately by the fold from the birth step. -/
inductive PropertyOrigin (input : String) : ScannerState → Prop where
  | first {s p t c} : ScanPrefix input s → s.flowLevel = 0 →
      0 < s.col → 0 ≤ s.currentIndent →
      (∃ u, s.tokens.back? = some u ∧ (u.val = .value ∨ u.val = .key)) →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → (c = '&' ∨ c = '!') → p.currentIndent < (p.col : Int) →
      PropertyOrigin input t
  | more {s p t c} : PropertyOrigin input s → ScanPrefix input s → s.flowLevel = 0 → 0 < s.col →
      scanNextToken_preprocess s = .ok (some (p,c)) → scanNextToken s = .ok (some t) →
      ContentStep p t c → ((c = '!' ∧ AnchorLast s) ∨ (c = '&' ∧ TagLast s)) →
      ¬ PropFull s → p.currentIndent < (p.col : Int) → PropertyOrigin input t

/-- No ghost state: this is a proposition about the same current scanner state
and the actual pending route. -/
def OriginCertificate (input : String) (s : ScannerState) : Prop :=
  PropertyOrigin input s → PropOutPark ⟨input.toList,0⟩ s

lemma origin_seed (input : String) : OriginCertificate input (scanSeed input) := by
  intro h
  cases h with
  | first p _ _ _ _ _ h => exact (p.seed_no_pred h).elim
  | more _ p _ _ _ h => exact (p.seed_no_pred h).elim

/-- Actual invariant transition: only the immediate predecessor is needed.
The original frames at the birth step are enough to furnish the route. -/
lemma origin_step {input : String} {s t : ScannerState} (path : ScanPrefix input s)
    (T : TFrames0 ⟨input.toList,0⟩ s) (C : OriginCertificate input s)
    (hok : scanNextToken s = .ok (some t)) : OriginCertificate input t := by
  intro h
  cases h with
  | first p h0 hcol htop hlast hp h hc hcr hr =>
    obtain rfl := p.pred_unique path h hok
    exact propOutPark_birth (outPark_of_frames_value T htop hlast) h0 hcol hp h hc hcr hr
  | more prev p h0 hcol hp h hc hother hn hr =>
    obtain rfl := p.pred_unique path h hok
    exact propOutPark_more (C prev) h0 hcol hp h hc hother hn hr

lemma origin_after_flow {input : String} {s t : ScannerState} (path : ScanPrefix input s)
    (h1 : 1 ≤ s.flowLevel) (hok : scanNextToken s = .ok (some t)) : OriginCertificate input t := by
  intro h
  cases h with
  | first p h0 _ _ _ _ h =>
    obtain rfl := p.pred_unique path h hok
    omega
  | more _ p h0 _ _ h =>
    obtain rfl := p.pred_unique path h hok
    omega

structure FramesColonGapOrigin (KR KS : ScannerState → Prop) (input : String) : Prop where
  block : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → PropColonKey ⟨input.toList, 0⟩ sc →
    ScanPrefix input sc → OriginCertificate input sc →
    ((∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, '%')) → s_prep.col = 0 →
        scanDirective s_prep = .ok s' → s'.col = 0 ∧ s'.simpleKeyAllowed = false) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s') →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        ContentOwed ⟨input.toList, 0⟩ sc s_prep c) →
      (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → IndicatorStep s_prep s' c →
        c = '-' ∨ c = '?' →
        IndicatorOwed ⟨input.toList, 0⟩ sc s_prep c) →
      (∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, ':')) → IndicatorStep s_prep s' ':' →
        ColonOwed ⟨input.toList, 0⟩ sc s_prep) →
      TFrames0 ⟨input.toList, 0⟩ s') ∧
    ((∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧ (PropLast sc → PropOwed sc s_prep s' c) ∧
          (c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c)) →
      s'.simpleKeyAllowed = false → PropColonKey ⟨input.toList, 0⟩ s') ∧
    ((∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
        c = '&' ∨ c = '!' → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧
          (PropStepClear input sc → PropRunOwed sc s_prep c)) →
      PropAheadFree ⟨input.toList, 0⟩ s')
  flowOpen : ∀ sc s', scanNextToken sc = .ok (some s') → sc.flowLevel = 0 → 1 ≤ s'.flowLevel →
    Depth0 ⟨input.toList, 0⟩ sc → TFrames0 ⟨input.toList, 0⟩ sc → PropColonKey ⟨input.toList, 0⟩ sc →
    ScanPrefix input sc →
    (OpenOwed ⟨input.toList, 0⟩ sc s' → FlowInv ⟨input.toList, 0⟩ s') ∧
    (OpenResidue sc ∨ OpenOwed ⟨input.toList, 0⟩ sc s' → FlowFramesInv ⟨input.toList, 0⟩ s') ∧ KR s' ∧
    (∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
      KeyOpenOwed input sc s_prep → KS s')
  flowStep : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → 1 ≤ s'.flowLevel →
    KR sc → KR s' ∧ (KS sc → KS s')
  /-- The base `]` / `}`: `ColonKey` is owed only off `KS` (a key's open on a side). -/
  flowClose : ∀ sc s', scanNextToken sc = .ok (some s') → 1 ≤ sc.flowLevel → s'.flowLevel = 0 →
    Depth0 ⟨input.toList, 0⟩ s' → KR sc →
    (s'.col = 0 ∧ s'.simpleKeyAllowed = false → TFrames0 ⟨input.toList, 0⟩ s') ∧
    (KS sc → PropColonKey ⟨input.toList, 0⟩ s') ∧ PropAheadFree ⟨input.toList, 0⟩ s'

def IndicatorFrontierOrigin (input : String) : Prop :=
  ∀ s t p c, BaseStep input s t → t.flowLevel = 0 →
    scanNextToken_preprocess s = .ok (some (p,c)) → BlockGate p c → IndicatorStep p t c →
    c = '-' ∨ c = '?' → ¬ NodeLast s →
    ((p.currentIndent < (p.col : Int) ∧ IndicatorOpenResidue ⟨input.toList,0⟩ s p c) ∨
      ((p.col : Int) ≤ p.currentIndent ∧ (¬ ∃ ks, StayTop p c ks) ∧ ¬ SeqAt s p c) ∨
      ((p.col : Int) ≤ p.currentIndent ∧ SeqAt s p c ∧ PropLast s ∧ ¬ PropertyOrigin input s)) →
    TFrames0 ⟨input.toList,0⟩ t

/-- Replacement for refutation-only SideIndicatorRest. It produces the actual
required TFrames0 when the dispatcher takes an owed arm. The old, impossible
proposition is not assumed anywhere. -/
lemma indicator_rest_produce_origin {input : String} (F : IndicatorFrontierOrigin input)
    {s t p : ScannerState} {c : Char} (C : OriginCertificate input s) (B : BaseStep input s t) (hz : t.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) (hg : BlockGate p c)
    (hi : IndicatorStep p t c) (hcr : c = '-' ∨ c = '?') (hn : ¬ NodeLast s)
    (ho : IndicatorOwed ⟨input.toList,0⟩ s p c) : TFrames0 ⟨input.toList,0⟩ t := by
  rcases ho with h | ⟨hle, hbad | hstay | ⟨hseq,hres⟩⟩
  · exact F _ _ _ _ B hz hp hg hi hcr hn (.inl h)
  · exact F _ _ _ _ B hz hp hg hi hcr hn (.inr (.inl ⟨hle,hbad.1,hbad.2⟩))
  · exact (left_indicator_no_stay B.2.2.1 B.2.1 hp hi (hcr.elim Or.inl (fun h => .inr (.inl h))) hle hstay.2).elim
  · by_cases path : PropertyOrigin input s
    · have hchar := hseq.1
      subst c
      obtain ⟨_,hkeep,ks,htop⟩ := hseq
      exact (propOutPark_seqAt (C path) B.2.2.1 B.2.1 hp hi hle hkeep htop).back_step
        B.2.2.2.2.1 B.1 hp (hi.not_boundary hp)
    · have hchar := hseq.1
      subst c
      exact F _ _ _ _ B hz hp hg hi hcr hn (.inr (.inr ⟨hle,hseq,seqAtResidue_only_prop B hp hi hle hn hres,path⟩))

/-- The original frames gap with the false side replaced by actual production.
All closed sides are taken from their existing universal payers, and the
colon block uses the newly proved universal colon obligation. -/
lemma framesColonGap_origin {input : String}
    (hcontent : SideContentRest input) (hind : IndicatorFrontierOrigin input)
    (hkey : SideKey input) (hahead : SideAheadRest input) (hclose : SideCloseKeyRest input) :
    FramesColonGapOrigin (ScanPrefix input) (KeyOpenPath input) input where
  block := fun sc s' h_ok h0 h0' hD hT hK path C => by
    have B : BaseStep input sc s' := ⟨h_ok, h0, path, hD, hT, hK⟩
    refine ⟨fun hdir hmk hc hi hk => ?_, fun hkk ha => ?_, fun hk => ?_⟩
    rotate_left 2
    · by_cases hv : PropValueStep sc s'
      · exact (sideAheadValue input) sc s' B h0' hv
      · by_cases hq : PropSeqStep sc s'
        · exact (sideAheadSeq input) sc s' B h0' hq
        · exact hahead sc s' B h0' hv hq hk
    · obtain ⟨s_prep, c, hp, hd | hm | hf | hin | hcs⟩ := step_kind h_ok
      · obtain ⟨rfl, hcol, hg, hsd⟩ := hd
        exact absurd (hdir _ hp hcol hsd) ((sideDirective input) _ _ _ B h0' hp hcol hg hsd)
      · exact absurd hm (hmk _ _ hp)
      · have hfl : (adOf s_prep).flowLevel = 0 := by
          have := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
          unfold adOf; split <;> simp_all
        have := not_flow_of_block hf.2 hfl
        omega
      · obtain ⟨hg, hin⟩ := hin
        rcases hin.char with rfl | rfl | rfl
        · by_cases hn : NodeLast sc
          · exact (sideIndicatorNode input _ _ _ _ B h0' hp hg hin (.inl rfl) hn (hi _ _ hp hin (.inl rfl))).elim
          · exact indicator_rest_produce_origin hind C B h0' hp hg hin (.inl rfl) hn (hi _ _ hp hin (.inl rfl))
        · by_cases hn : NodeLast sc
          · exact (sideIndicatorNode input _ _ _ _ B h0' hp hg hin (.inr rfl) hn (hi _ _ hp hin (.inr rfl))).elim
          · exact indicator_rest_produce_origin hind C B h0' hp hg hin (.inr rfl) hn (hi _ _ hp hin (.inr rfl))
        · exact (L4YAML.Tests.Guards.TraceColonRest.block_colon_owed_false B hp hg hin (hk _ hp hin)).elim
      · obtain ⟨hg, hn, hcs⟩ := hcs
        exact absurd (hc _ _ hp hcs) ((Classical.em (NodeLast _)).elim
          ((sideContentNode input) _ _ _ _ B h0' hp hg hn hcs) (hcontent _ _ _ _ B h0' hp hg hn hcs))
    · by_cases hcs : ∃ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) ∧
          ContentStep s_prep s' c
      · obtain ⟨s_prep, c, hp, hcs⟩ := hcs
        obtain ⟨h1, h2, h3⟩ := hkk _ _ hp hcs
        exact hkey _ _ _ _ B h0' hp hcs ha h1 h2 h3
      · exact (sideKeyStay input) _ _ B h0' (fun s_prep c hp h => hcs ⟨s_prep, c, hp, h⟩) ha
  flowOpen := fun sc s' h_ok h0 h1 hD hT hK path => by
    have B : BaseStep input sc s' := ⟨h_ok, h0, path, hD, hT, hK⟩
    have hO : ¬ OpenOwed ⟨input.toList, 0⟩ sc s' := by
      by_cases hd : StayProp sc
      · exact (sideOpenProp input) _ _ B h1 hd
      by_cases hn : NodeLast sc
      · exact (sideOpenNode input) _ _ B h1 hn
      by_cases hp : PropLast sc
      · exact (sideOpenRest input) _ _ B h1 (fun h => h.elim hn hd) hp
      · exact (sideOpenReal input) _ _ B h1 (fun h => h.elim hn hd) hp
    refine ⟨fun h => absurd h hO, ?_, path.step h_ok,
      fun s_prep c hp hres => .opened path h_ok h0 h1 hp hres⟩
    rintro (h | h)
    · exact absurd h (open_no_residue (dirInv_of_prefix path).2 h_ok h0 h1)
    · exact absurd h hO
  flowStep := fun sc s' h_ok h1 h1' path => ⟨path.step h_ok, fun hk => hk.step h_ok h1 h1'⟩
  flowClose := fun sc s' h_ok h1 h0' hD path => by
    have C : CloseStep input sc s' := ⟨h_ok, h1, h0', path, hD⟩
    exact ⟨fun h => absurd h ((sideCloseLine input) _ _ C),
      fun hk => (hk.split ValueLineOpen).elim ((sideCloseKeyValue input) _ _ C) fun hv =>
        (hv.split SeqLevelOpen).elim (fun h => (sideCloseKeySeq input) _ _ C (h.mono fun _ h => h.2))
          (hclose _ _ C),
      (sideCloseAhead input) _ _ C⟩

lemma FramesColonGapOrigin.framesKeyGap {KR KS : ScannerState → Prop} {input : String}
    (g : FramesColonGapOrigin KR KS input) :
    FramesKeyGap (fun sc => PropColonKey ⟨input.toList, 0⟩ sc ∧ PropAhead ⟨input.toList, 0⟩ sc ∧
        ScanPrefix input sc ∧ (PropStepClear input sc → PropKey ⟨input.toList, 0⟩ sc) ∧ OriginCertificate input sc)
      (fun sc => KR sc ∧ ScanPrefix input sc) KS input where
  seed := ⟨.inr (scanSeed_colonKey input), scanSeed_propAhead input, .seed,
    fun hcl => by
      cases hcl with
      | first p h => exact absurd h p.seed_no_pred
      | more _ p h => exact absurd h p.seed_no_pred, origin_seed input⟩
  block := fun sc s' h_ok h0 h0' hD hT ⟨hK, hA, path, hPK, C⟩ => by
    obtain ⟨h_t, h_k, h_a⟩ := g.block sc s' h_ok h0 h0' hD hT hK path C
    refine ⟨fun hdir _ hc hi => ?_, ?_, ?_, path.step h_ok, fun hcl => by
      cases hcl with
      | first p h _ hp hcs hc hno =>
        obtain rfl := p.pred_unique path h h_ok
        exact (propAhead_of_prop hT h0 hp hcs h_ok hc).resolve_right hno
      | more hcl0 p h _ hp hcs hc hno =>
        obtain rfl := p.pred_unique path h h_ok
        exact (propKey_of_propKey hT (hPK hcl0) h0 hp hcs h_ok hc).resolve_right hno, origin_step path hT C h_ok⟩
    · by_cases hm : ¬ ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ¬ MarkerStep s_prep s'
      · obtain ⟨s_prep, hm⟩ := Classical.not_forall.mp hm
        obtain ⟨c, hm⟩ := Classical.not_forall.mp hm
        obtain ⟨hp, hm⟩ := Classical.not_imp.mp hm
        exact marker_of_frames0_run hD (dirInv_of_prefix path).2 hT h0 hp (Classical.not_not.mp hm)
          (dangling_none_of_step h_ok hp)
      replace h_t := h_t hdir (Classical.not_not.mp hm)
      by_cases hk : ∀ s_prep, scanNextToken_preprocess sc = .ok (some (s_prep, ':')) →
          IndicatorStep s_prep s' ':' → ColonOwed ⟨input.toList, 0⟩ sc s_prep
      · exact h_t hc hi hk
      · obtain ⟨s_prep, hk⟩ := Classical.not_forall.mp hk
        obtain ⟨hp, hk⟩ := Classical.not_imp.mp hk
        obtain ⟨his, hk⟩ := Classical.not_imp.mp hk
        exact (keyColon_of_colonKey hT hK.colonKey h0 hD.2.2.akpi hD.2.2.sound hp his
          (colonWalk_of_step hD.2.2 h0 hp his) h_ok).resolve_right hk
    · by_cases ha : s'.simpleKeyAllowed = true
      · exact .inr (colonKey_of_allowed h0' ha)
      have ha : s'.simpleKeyAllowed = false := by simpa using ha
      by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
          ContentStep s_prep s' c →
          KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧ (PropLast sc → PropOwed sc s_prep s' c)
      · by_cases hr : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
            ContentStep s_prep s' c → c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c
        · exact h_k (fun s_prep c hp hcs => ⟨(hc _ _ hp hcs).1, (hc _ _ hp hcs).2, hr _ _ hp hcs⟩) ha
        · obtain ⟨s_prep, hr⟩ := Classical.not_forall.mp hr
          obtain ⟨c, hr⟩ := Classical.not_forall.mp hr
          obtain ⟨hp, hr⟩ := Classical.not_imp.mp hr
          obtain ⟨hcs, hr⟩ := Classical.not_imp.mp hr
          obtain ⟨hch, hr⟩ := Classical.not_imp.mp hr
          obtain ⟨hcl, hr⟩ := Classical.not_imp.mp hr
          exact .inl ((propKey_of_propKey hT (hPK hcl) h0 hp hcs h_ok hch).resolve_right hr)
      · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
        exact (propColonKey_of_content hT hA h0 hp hcs h_ok ha).resolve_right hc
    · by_cases hc : ∀ s_prep c, scanNextToken_preprocess sc = .ok (some (s_prep, c)) →
          ContentStep s_prep s' c → c = '&' ∨ c = '!' → KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c ∧
            (PropStepClear input sc → PropRunOwed sc s_prep c)
      · exact .inr (h_a hc)
      · obtain ⟨s_prep, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨c, hc⟩ := Classical.not_forall.mp hc
        obtain ⟨hp, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨hcs, hc⟩ := Classical.not_imp.mp hc
        obtain ⟨hcp, hc⟩ := Classical.not_imp.mp hc
        by_cases hko : KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c
        · obtain ⟨hcl, hno⟩ := Classical.not_imp.mp fun h => hc ⟨hko, h⟩
          exact .inl ((propKey_of_propKey hT (hPK hcl) h0 hp hcs h_ok hcp).resolve_right hno)
        · exact .inl ((propAhead_of_prop hT h0 hp hcs h_ok hcp).resolve_right hko)
  flowOpen := fun sc s' h h0 h1 hD hT ⟨hK, _, path, hPK, _⟩ => by
    obtain ⟨inv, frames, key, slot⟩ := g.flowOpen sc s' h h0 h1 hD hT hK path
    exact ⟨inv, frames, ⟨key, path.step h⟩,
      fun s_prep c hp hres => slot s_prep c hp (keyOpenOwed_of_residue hPK hres)⟩
  flowStep := fun sc s' h h1 h1' ⟨hR, path⟩ => by
    obtain ⟨key, slot⟩ := g.flowStep sc s' h h1 h1' hR
    exact ⟨⟨key, path.step h⟩, slot⟩
  flowClose := fun sc s' h_ok h1 h0' hD ⟨hR, path⟩ hS => by
    obtain ⟨h_t, h_k, h_a⟩ := g.flowClose sc s' h_ok h1 h0' hD hR
    refine ⟨h_t, ?_, .inr h_a, path.step h_ok, fun hcl => by
      cases hcl with
      | first p h hz =>
        obtain rfl := p.pred_unique path h h_ok
        omega
      | more _ p h hz =>
        obtain rfl := p.pred_unique path h h_ok
        omega, origin_after_flow path h1 h_ok⟩
    rcases hS with hS | hS
    · exact h_k hS
    · refine .inr fun s_prep s'' hp his => ?_
      rcases hS s_prep s'' hp his with h | h | h | h
      · exact .inl ⟨_, h⟩
      · exact .inr (.inl ⟨_, h⟩)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr h)))

/-- The three residuals now close the real trace leaf through the new fold,
which automatically constructs the property-route certificate at every birth
and transports it through the subsequent property steps. -/
lemma scanTraceGap_of_origin_residual {input : String}
    (content : SideContentRest input) (indicator : IndicatorFrontierOrigin input)
    (demand : RemainingKeyDemand input) : ∃ B BF, ScanTraceGap B BF input := by
  obtain ⟨key,ahead,close⟩ := (remaining_key_demand_iff input).mp demand
  exact ⟨_,_,(framesColonGap_origin content indicator key ahead close).framesKeyGap.framesFlowGap.framesGap.gap⟩

lemma traceAll_of_origin_residual (hcontent : SideAll SideContentRest)
    (hind : SideAll IndicatorFrontierOrigin) (hkey : SideAll RemainingKeyDemand) : TraceAll :=
  fun input tokens hs hq => scanTraceGap_of_origin_residual
    (hcontent input tokens hs hq) (hind input tokens hs hq) (hkey input tokens hs hq)

end L4YAML.Tests.Guards.PropertyOriginFold
