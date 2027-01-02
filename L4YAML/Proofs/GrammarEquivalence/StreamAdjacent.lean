module
public import L4YAML.Proofs.GrammarEquivalence.StreamMarker
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeTag
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeAnchor

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarEntryMeasure
open L4YAML.Tests.Guards.GrammarBlockCustody (Segment)
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Tests.Guards.GrammarAcceptancePlan L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowAdjacency
namespace L4YAML.Tests.Guards.StreamAdjacent

def Before (s : ScannerState) (q : SurfPos) :=
  ∀ p, scanNextToken_preprocess s=.ok (some (p,':')) → ScannerSurfCorr p (skipSep q) →
    isValueCandidate (adOf p)=false → scanNextToken_checkAdjacentValue (adOf p) ':'=.ok ()

lemma before_trivia {s : ScannerState} {q r : SurfPos} (h : Before s q) (he : skipSep q=skipSep r) : Before s r := by
  unfold Before at *; rwa [←he]

lemma armed {s : ScannerState} {q : SurfPos} (h : s.simpleKeyAllowed=true) : Before s q := by
  intro p hp _ _
  have ha := preprocess_simpleKeyAllowed_mono h hp
  have hu : (adOf p).simpleKeyAllowed=true := by unfold adOf; split <;> exact ha
  simp [scanNextToken_checkAdjacentValue,hu]

lemma fresh {s : ScannerState} {q : SurfPos} (h : FreshAt s q) (hz : s.flowLevel=0)
    (hq : skipSep q=q) : Before s q := by
  intro p hp hc hv
  rw [hq] at hc
  have hf := native_outside hz hp
  rcases h _ _ hp hc with ha|hl
  · exact armed (q:=q) ha p hp (by rwa [hq]) hv
  obtain ⟨u,k,hskip,hp',hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hlu : u.line=k.line := by
    rcases hu with rfl|rfl
    · rfl
    · exact unwindIndents_preserves_line _ _
  have hpl : p.line=u.line := by
    rw [hp',L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
      L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]
  have hk : k.line≠s.line := by intro h; exact hl (hpl.trans (hlu.trans h))
  have hka := L4YAML.Proofs.StaleCursorFloor.skipToContent_allowed_of_line_ne hskip (by unfold ScannerState.inFlow at *; rwa [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp] at hf) hk
  have ha := preprocess_simpleKeyAllowed_of_walk hskip hka hp
  have hu : (adOf p).simpleKeyAllowed=true := by unfold adOf; split <;> exact ha
  simp [scanNextToken_checkAdjacentValue,hu]

lemma follow {s : ScannerState} {q : SurfPos} (h : KeyFollow q) (hz : s.flowLevel=0) : Before s q := by
  intro p hp hc hv
  obtain ⟨r,hi,hr⟩ := h
  have he : skipSep q=skipSep r := by cases hi with
    | none => rfl
    | some _ h => exact sepInLine_skip h
  obtain ⟨cs,col,rfl,hb⟩ := colonAt_shape hr
  rw [he,skipSep_stop (lit_sepStop (.mk cs col : GLit ':' _ _) (by decide))] at hc
  have hd := (block_candidate (ad_corr hc) rfl (ad_noflow (native_outside hz hp))).2.2
  rw [hd,colon_literal_blank (.mk cs col) hr] at hv; contradiction

lemma after_prop {u t : ScannerState} {r : SurfPos} {c : Char}
    (hd : scanNextToken_dispatchContent u c=.ok t) (h : c='&' ∨ c='!') : Before t r := by
  intro p hp _ _
  obtain ⟨tok,hprop,htok⟩ := dispatchContent_tokens_push_prop hd h
  let tk : Positioned YamlToken := {pos:=u.currentPos,val:=tok}
  have hne : tk.val≠.placeholder := by intro he; change tok=.placeholder at he; rw [he] at hprop; contradiction
  have hn : tok.completesFlowValue=false := by cases hv : tok <;> rw [hv] at hprop <;> first | rfl | contradiction
  obtain ⟨a,k,hskip,he,hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have htk := (skipToContent_preserves_tokens _ _ hskip).trans htok
  have hua : a.tokens=k.tokens ∨ ∃ (ts : Array (Positioned YamlToken)) (v : Positioned YamlToken), a.tokens=ts.push v ∧ v.val=.blockEnd := by
    rcases hu with rfl|rfl
    · exact .inl rfl
    · rcases unwindIndents_eq_or_blockEnd k k.col with hid|hx
      · have hh := congrArg ScannerState.tokens hid; exact .inl hh
      · exact .inr hx
  have had : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
  unfold scanNextToken_checkAdjacentValue
  rw [had,he,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_tokens]
  rcases hua with h|⟨ts,v,ht,hv⟩
  · rw [htk] at h
    rw [saveSimpleKey_preserves_lastRealTokenVal _ (by rw [h]; exact lastTokenReal_push hne),h,lastRealTokenVal_push hne]
    simp [tk,hn]
  · have hne : v.val≠.placeholder := by rw [hv]; nofun
    rw [saveSimpleKey_preserves_lastRealTokenVal _ (by rw [ht]; exact lastTokenReal_push hne),ht,lastRealTokenVal_push hne,hv]
    simp [YamlToken.completesFlowValue]

lemma property_step {i : String} {s t : ScannerState} {q r : SurfPos} {A : Warrant}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (h : Ordinary q r)
    (hs : scanNextToken s=.ok (some t)) (hh : Property q) : Before t r := by
  obtain ⟨p,c,hp,_,he⟩ := productive_native_landing path hb (.ordinary h) hs
  rcases hh with hh|hh
  · cases Option.some.inj (he.symm.trans hh)
    exact after_prop (GrammarTapeAnchor.native_anchor_dispatch hp hs) (.inl rfl)
  · cases Option.some.inj (he.symm.trans hh)
    exact after_prop (GrammarTapeTag.native_tag_dispatch hp hs) (.inr rfl)

end L4YAML.Tests.Guards.StreamAdjacent
