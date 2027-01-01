module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedStreamRun

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLicensedKeyExec L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarLicensedStreamRun
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (add)
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
namespace L4YAML.Tests.Guards.GrammarEntryRenewal

/-- The same renewal witness serves both an implicit key and an explicit
    or empty-key value marker. A fresh native save at the source colon is
    already in the correct column, whether or not scanValueClearKey clears
    it afterwards.  No special stale-key reconstruction is necessary. -/
lemma renewed_direct {s p : ScannerState} {q : SurfPos}
    (hdepth : s.flowLevel=0) (h : FreshAt s q)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hc : ScannerSurfCorr p q) :
    (scanValueClearKey (adOf p)).simpleKey.possible=true →
      (scanValueClearKey (adOf p)).simpleKey.pos.col=(scanValueClearKey (adOf p)).col := by
  have ha := mode_prepare (.fresh rfl h) hdepth hp hc (.refl q)
  have hak := ad_active ha
  have hcol : (adOf p).simpleKey.pos.col=(adOf p).col := by
    rw [hak.column,adOf_preserves_col,←hc.col_eq]
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,hdepth]
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,hz]
  have hf' : (adOf p).inFlow=false := by unfold adOf; split <;> exact hf
  exact effective_direct_ready hf' (fun _ => .inl hcol)


/-- Exact physical separation, not a guessed source column, is sufficient
    to renew the native key even when the previous content lowered the flag.
    CRLF is accounted for by the original scanner correspondence. -/
lemma renewed_from_gap {i : String} {s : ScannerState} {q : SurfPos}
    (path : ScanPrefix i s) (hb : BreakBetween (surf i s) q) : FreshAt s q := by
  intro p c hp hc
  obtain ⟨a,ha⟩ := corr_of_prefix path
  have hb' : BreakBetween a q := by simpa only [surf_of_corr (prefix_input path) ha] using hb
  have hin := L4YAML.Proofs.TabIndentBridge.preprocess_input hp
  exact .inr (fun he => not_breakBetween_of_line ha hc hin (by omega) hb')

lemma renewed_from_armed {s : ScannerState} {q : SurfPos} (ha : s.simpleKeyAllowed=true) :
    FreshAt s q := fun _ _ _ _ => .inl ha



/-- If native plain scanning consumes additional inline whitespace,
    an original subsequent line break is still available to preparation. -/
lemma gap_after_line_span {a r q : SurfPos} (hw : LineSpan a r)
    (hb : BreakBetween a q) : BreakBetween r q := by
  obtain ⟨ws,hws,hn,_⟩ := hw
  obtain ⟨mid,hmid,ch,hmem,hbr⟩ := hb
  change a.chars=mid++q.chars at hmid
  have hno : ∀ c ∈ ws, ¬isLineBreakProp c := by
    intro c hc h
    have hn' := List.all_eq_true.mp hn c hc
    have hh := (isLineBreak_iff c).mpr h
    rw [hh] at hn'; contradiction
  rcases List.append_eq_append_iff.mp (hws.symm.trans hmid) with ⟨rest,h1,h2⟩ | ⟨rest,h1,h2⟩
  · rw [h1] at hmem
    exact ⟨rest,h2,ch,(List.mem_append.mp hmem).resolve_left (fun hh => hno ch hh hbr),hbr⟩
  · have hh : ch ∈ ws := by rw [h1]; exact List.mem_append.mpr (.inl hmem)
    exact (hno ch hh hbr).elim

/-- All source entries have the same readiness obligation, independent of
    whether they begin with a value marker or a nonempty implicit key. -/
inductive EntryStart (i : String) (s : ScannerState) (b e q : SurfPos) : Prop where
  | implicit {A colon after ev} : AtBoundary i s A q →
      TImplicitKey q colon ev → colonAt colon=true → GLit ':' colon after →
      Linear (add A (.implicitValue q colon)) (RootEnv b) after e →
      EntryStart i s b e q
  | explicit {A r} : AtBoundary i s A q → GLit ':' q r → colonAt q=true →
      Linear (add A (.explicitValue q)) (RootEnv b) r e → EntryStart i s b e q
  | empty {A r} : AtBoundary i s A q → GLit ':' q r → colonAt q=true →
      Linear (add A (.emptyValue q)) (RootEnv b) r e → EntryStart i s b e q




end L4YAML.Tests.Guards.GrammarEntryRenewal
