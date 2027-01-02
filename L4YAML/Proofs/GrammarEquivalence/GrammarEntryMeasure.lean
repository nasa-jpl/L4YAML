module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedBodyCursor
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedKeyProgram

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.Acceptance L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Effect Domain comp)
open L4YAML.Tests.Guards.GrammarContextTape (inside inside_inFlowCtx)
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarFloorUntil L4YAML.Tests.Guards.GrammarFloorReplay
open L4YAML.Tests.Guards.GrammarNativePhaseStack L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarOriginLedger L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarKeyLineWitness L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarSourceTapeSpan
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.GrammarFloorInterior
open L4YAML.Tests.Guards.GrammarBlockCustody (Segment)
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarLicensedKeyExec L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ColFloor
namespace L4YAML.Tests.Guards.GrammarEntryMeasure

def Ready (i : String) (s : ScannerState) (q : SurfPos) : Prop :=
  s.simpleKeyAllowed=true ∨ q.chars.length < s.col + (surf i s).chars.length

lemma Ready.suffix {i : String} {s : ScannerState} {q r : SurfPos}
    (h : Ready i s q) (hs : r.chars <:+ q.chars) : Ready i s r :=
  h.imp_right (Nat.lt_of_le_of_lt hs.length_le)

lemma span_total {q r : SurfPos} (h : LineSpan q r) :
    q.col + q.chars.length=r.col + r.chars.length := by
  obtain ⟨a,ha,_,hc⟩ := h
  rw [ha,List.length_append,hc]; omega

lemma same_line_total {i : String} {s p : ScannerState} {c : Char} {q : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (_hc : ScannerSurfCorr p q) (hn : c≠'#') (ha : q=skipSep (surf i s)) (hl : p.line=s.line) :
    s.col + (surf i s).chars.length=q.col+q.chars.length := by
  obtain ⟨u,k,hskip,hp',hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hpk := preprocess_peek_eq _ _ _ hp
  rw [hp',L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,
    L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek] at hpk
  rw [hp',L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_line,
    L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line] at hl
  have hk : k.line=s.line ∧ k.peek?=some c := by
    rcases hu with rfl|rfl
    · exact ⟨hl,hpk⟩
    · rw [unwindIndents_preserves_line] at hl
      change (unwindIndents k k.col).peek?=some c at hpk
      rw [unwindIndents_peek] at hpk
      exact ⟨hl,hpk⟩
  have hw : (skipWhitespace s).peek?=some c := by
    rcases skipToContent_same_line_peek hskip hk.1 with h|⟨_,h⟩
    · exact h.symm.trans hk.2
    · rw [hk.2] at h; contradiction
  obtain ⟨a,hs⟩ := corr_of_prefix path
  obtain ⟨r,hwhite,hr⟩ := skipWhitespace_corr s a hs
  have he := (peek_eq_head_of_corr hr).symm.trans hw
  have ht := span_total (star hwhite (fun _ _ => white))
  rw [surf_of_corr (prefix_input path) hs,gstar_sswhite_skip hwhite] at ha
  rw [surf_of_corr (prefix_input path) hs,←hs.col_eq,ht]
  suffices q=r by rw [this]
  have hblank := prep_not_blank hp
  rw [ha]
  obtain ⟨cs,col⟩ := r
  cases cs with
  | nil => simp at he
  | cons d ds =>
    simp at he; subst d
    simp [isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool] at hblank
    simp [skipSep,skip,hblank,hn]

def Entry (i : String) (s : ScannerState) (q : SurfPos) : Prop :=
  s.simpleKeyAllowed=true ∨ q.col+q.chars.length < s.col + (surf i s).chars.length

lemma line_entry {i : String} {s : ScannerState} {q r : SurfPos} {n : Nat}
    (h : Ready i s q) (hl : AtLine q) (hi : SIndent n q r) (hne : r.chars≠[]) : Entry i s r := by
  rcases hl with hc|hempty
  · unfold Entry
    rw [sindent_col hi,hc,Nat.zero_add,←sindent_length hi]
    exact h
  · have := (sIndent_suffix hi).length_le
    simp [hempty] at this
    contradiction

lemma Entry.fresh {i : String} {s : ScannerState} {key : SurfPos}
    (h : Entry i s key) (path : ScanPrefix i s) (ha : key=skipSep (surf i s))
    (hh : key.chars.head?≠some '#') : FreshAt s key := by
  intro p c hp hc
  rcases h with hf | hlt
  · exact .inl hf
  right
  intro hl
  have hn : c≠'#' := by
    intro he; subst c
    exact hh ((peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq _ _ _ hp))
  exact (Nat.ne_of_lt hlt) (same_line_total path hp hc hn ha hl).symm

lemma Entry.direct {i : String} {s p : ScannerState} {q r : SurfPos} {A : Warrant}
    (h : Entry i s q) (path : ScanPrefix i s) (hb : AtBoundary i s A q)
    (hl : GLit ':' q r) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hc : ScannerSurfCorr p q) :
    (scanValueClearKey (adOf p)).simpleKey.possible=true →
      (scanValueClearKey (adOf p)).simpleKey.pos.col=(scanValueClearKey (adOf p)).col := by
  have hr := h.fresh path ((skipSep_stop (lit_sepStop hl (by decide))).symm.trans hb.aligned)
    (by cases hl; simp)
  have ha := mode_prepare (.fresh rfl hr) hb.depth hp hc (.refl _)
  apply effective_direct_ready (ad_noflow (native_outside hb.depth hp))
  intro _
  left
  rw [adOf_preserves_col,←hc.col_eq]
  exact (ad_active ha).column

end L4YAML.Tests.Guards.GrammarEntryMeasure
