module
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrailingClosure
public import L4YAML.Proofs.GrammarEquivalence.NodePropertyAtStep
public import L4YAML.Proofs.GrammarEquivalence.UndefinedAliasAtStep
public import L4YAML.Proofs.GrammarEquivalence.GrammarFullPreprocessTab
public import L4YAML.Proofs.GrammarEquivalence.GrammarHistorySelection
public import L4YAML.Proofs.GrammarEquivalence.StreamFresh
public import L4YAML.Proofs.GrammarEquivalence.StreamLanding
public import L4YAML.Proofs.GrammarEquivalence.StreamGuardSource
public import L4YAML.Proofs.GrammarEquivalence.GrammarStreamClosure
public import L4YAML.Proofs.GrammarEquivalence.IffGapCensus
public import L4YAML.Proofs.GrammarEquivalence.UniversalShape27
public import L4YAML.Proofs.GrammarEquivalence.FuelClosure
public import L4YAML.Proofs.GrammarEquivalence.ActualTripleSeparation
public import L4YAML.Proofs.GrammarEquivalence.KeyContentComplete

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil L4YAML.Tests.Guards.GrammarSuccessPropertyUntil L4YAML.Tests.Guards.GrammarOwnedColonGrammar
namespace L4YAML.Tests.Guards.GrammarBareOwnerTail

def TailNonComplete (ts : Array (Positioned YamlToken)) : Prop :=
  ∃ (base : Array (Positioned YamlToken)) (v : Positioned YamlToken), ts=base.push v ∧ v.val≠.placeholder ∧ v.val.completesFlowValue=false

lemma tail_push {ts : Array (Positioned YamlToken)} {v : Positioned YamlToken}
    (hn : v.val≠.placeholder) (hc : v.val.completesFlowValue=false) :
    TailNonComplete (ts.push v) := ⟨ts,v,rfl,hn,hc⟩

lemma marker_tail {s : ScannerState} (h : RootTail s) : TailNonComplete s.tokens := by
  obtain ⟨v,hv,hm⟩ := h
  obtain ⟨a,b,he⟩ := Array.eq_push_of_size_ne_zero (xs:=s.tokens) (by
    intro h; rw [Array.eq_empty_of_size_eq_zero h] at hv; cases hv)
  rw [he,Array.back?_push] at hv
  obtain rfl := Option.some.inj hv
  exact ⟨a,b,he,by rcases hm with h|h|h <;> simp [h],by rcases hm with h|h|h <;> simp [h,YamlToken.completesFlowValue]⟩

lemma owner_tail {i : String} {t : ScannerState} {o : Owner}
    (h : OwnerReceipt i t o) (hroot : ∀ q, o=.root q → RootTail t) : TailNonComplete t.tokens := by
  cases h with
  | root => exact marker_tail (hroot _ rfl)
  | sequence _ _ _ _ _ hd =>
    rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ hd]
    exact tail_push (by simp) (by simp [YamlToken.completesFlowValue])
  | explicitKey _ _ _ _ _ hd =>
    rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ hd]
    exact tail_push (by simp) (by simp [YamlToken.completesFlowValue])
  | explicitValue _ _ _ _ _ hd | implicitValue _ _ _ _ _ hd | emptyValue _ _ _ _ _ hd =>
    rw [L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hd]
    exact tail_push (by simp) (by simp [YamlToken.completesFlowValue])

lemma prep_anchor_tail {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hal : skipSep q=skipSep (surf i s)) (h : SCNsAnchorProperty q r) :
    TailNonComplete t.tokens := by
  obtain ⟨xs,col,rfl⟩ := anchor_head h
  obtain ⟨p,c,hp,hcorr,hhead⟩ := prepared_boundary path hs hal rfl
  simp at hhead; subst c
  obtain ⟨name,ht⟩ := dispatchContent_anchor_tokens
    (L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs)
  rw [ht]
  exact tail_push (by simp) (by simp [YamlToken.completesFlowValue])

lemma prep_tag_tail {i : String} {s t : ScannerState} {q r : SurfPos}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hal : skipSep q=skipSep (surf i s)) (h : SCNsTagProperty q r) :
    TailNonComplete t.tokens := by
  obtain ⟨xs,col,rfl⟩ := tag_head h
  obtain ⟨p,c,hp,hcorr,hhead⟩ := prepared_boundary path hs hal rfl
  simp at hhead; subst c
  obtain ⟨handle,suffix,ht⟩ := dispatchContent_tag_tokens
    (L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hs)
  rw [ht]
  exact tail_push (by simp) (by simp [YamlToken.completesFlowValue])

/-- An original owner preparation consumes only property heads and
separators. It never finishes a node before the node's real source start. -/
lemma prep_tail {i : String} {s t : ScannerState} {q r : SurfPos} {n : Nat}
    (h : PrepPlan n q r) (path : ScanPrefix i s) (hs : Segment s t)
    (hstart : skipSep q=skipSep (surf i s)) (hend : skipSep r=skipSep (surf i t))
    (hbase : TailNonComplete s.tokens) : TailNonComplete t.tokens := by
  induction h generalizing s t with
  | nil =>
    cases hs with
    | nil => exact hbase
    | cons hs ht =>
      have hlt := (native_success_advance path hs).2
      have hle := (segment_suffix (.step path hs) ht).length_le
      have he := congrArg (fun v : SurfPos => v.chars.length) (hstart.symm.trans hend)
      omega
  | cons q mid r h1 ht ih =>
    cases h1 with
    | trivia _ hsep => exact ih path hs (hsep.symm.trans hstart) hend hbase
    | anchor hfloor h =>
      cases hs with
      | nil =>
        have hlt := anchor_source_progress h
        have hle := (prep_plan_suffix ht).length_le
        have he := congrArg (fun v : SurfPos => v.chars.length) (hstart.trans hend.symm)
        omega
      | cons hstep htail =>
        have hprior := prep_anchor_tail path hstep hstart h
        obtain ⟨xs,col,rfl⟩ := anchor_head h
        obtain ⟨p,c,hp,hcorr,hhead⟩ := prepared_boundary path hstep hstart rfl
        simp at hhead; subst c
        have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hstep
        have hpk : (adOf p).peek?=some '&' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
        obtain ⟨hct,_,_⟩ := native_anchor_span (ad_corr hcorr) hpk h hd
        exact ih (.step path hstep) htail (by rw [surf_of_corr (prefix_input (.step path hstep)) hct]) hend hprior
    | tag hfloor h hstop =>
      cases hs with
      | nil =>
        have hlt := tag_source_progress h hstop
        have hle := (prep_plan_suffix ht).length_le
        have he := congrArg (fun v : SurfPos => v.chars.length) (hstart.trans hend.symm)
        omega
      | cons hstep htail =>
        have hprior := prep_tag_tail path hstep hstart h
        obtain ⟨xs,col,rfl⟩ := tag_head h
        obtain ⟨p,c,hp,hcorr,hhead⟩ := prepared_boundary path hstep hstart rfl
        simp at hhead; subst c
        have hd := L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hstep
        have hpk : (adOf p).peek?=some '!' := by rw [adOf_peek]; exact preprocess_peek_eq _ _ _ hp
        obtain ⟨hct,_,_⟩ := native_tag_span (ad_corr hcorr) hpk h hstop hd
        exact ih (.step path hstep) htail (by rw [surf_of_corr (prefix_input (.step path hstep)) hct]) hend hprior

lemma owner_prep_tail {i : String} {s : ScannerState} {A : Warrant} {o : Owner}
    {q a b : SurfPos}
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A) (ha : A o)
    (hstart : OwnerStart o a) (hp : PrepPlan o.floor a q) :
    TailNonComplete s.tokens := by
  obtain ⟨a',u,hs,hu,hseg,_,_,hal,hrec⟩ := hb.env _ ha
  have he := owner_start_unique hstart hs
  subst a'
  have hroot : ∀ x, o=.root x → RootTail u := by
    intro x hx
    subst o
    obtain ⟨v,hv,hvl,_,hvr⟩ := henv.rootReady x ha
    have eh : a=x := by cases hstart; rfl
    rw [eh] at hal
    have he := same_skip_prefix hu hv (hal.symm.trans hvl)
    exact he.symm ▸ hvr
  exact prep_tail hp hu hseg hal hb.aligned (owner_tail hrec hroot)

lemma custody_tail {i : String} {s : ScannerState} {A : Warrant} {o : Owner}
    {q b : SurfPos}
    (hb : AtBoundary i s A q) (henv : WindowEnv i b A) (ha : A o) (h : Custody o q) :
    TailNonComplete s.tokens := by
  obtain ⟨a,hs,hp⟩ := custody_plan h
  exact owner_prep_tail hb henv ha hs hp

lemma tail_not_complete {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (h : TailNonComplete s.tokens) :
    (match lastRealTokenVal? p.tokens with | some v => v.completesFlowValue | none => false)=false := by
  obtain ⟨u,w,hskip,hp',hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hwt := skipToContent_preserves_tokens s w hskip
  have ht : TailNonComplete u.tokens := by
    rcases hu with rfl|rfl
    · rwa [hwt]
    · rcases unwindIndents_tokens_shape w (w.col:Int) with he|⟨a,v,he,hval⟩
      · rwa [he,hwt]
      · rw [he]; apply tail_push <;> simp [hval,YamlToken.completesFlowValue]
  obtain ⟨a,v,he,hn,hc⟩ := ht
  have hreal : LastTokenReal u.tokens := by rw [he]; exact lastTokenReal_push hn
  rw [hp',L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_tokens,
    saveSimpleKey_preserves_lastRealTokenVal u hreal,he,lastRealTokenVal_push hn]
  exact hc

lemma bare_owner_tail {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (h : TailNonComplete s.tokens) :
    BareDocumentAtStep.Ok false (scanNextToken_checkBareDocument p) := by
  unfold scanNextToken_checkBareDocument
  have ht := tail_not_complete hp h
  cases he : lastRealTokenVal? p.tokens with
  | none => simp [he]; exact BareDocumentAtStep.ok_ok _
  | some v => simp [he] at ht; simp [he,ht]; exact BareDocumentAtStep.ok_ok _

end L4YAML.Tests.Guards.GrammarBareOwnerTail
