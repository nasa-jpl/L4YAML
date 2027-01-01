module
public import L4YAML.Proofs.GrammarEquivalence.GrammarSourceTabFloor

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarEntryOrigin L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutStreamRun
open L4YAML.Tests.Guards.GrammarLayoutNativeCut L4YAML.Tests.Guards.GrammarBorrowedWhite
open L4YAML.Tests.Guards.GrammarBadTabLanding L4YAML.Tests.Guards.GrammarSourceTabFloor
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarPreprocessTab

lemma member_flow_preprocess_tab {i : String} {s : ScannerState}
    (hm : Member i) (path : ScanPrefix i s) (hf : s.inFlow=true)
    (l c : Nat) : scanNextToken_preprocess s≠.error (.tabInIndentation l c) := by
  obtain ⟨r,hl⟩ := native_layout hm path hf
  obtain ⟨p,d,hp,_,_⟩ := borrowed_layout_preprocess path (borrowed_of_layout path hf hl) hf
  rw [hp]; simp

lemma bad_at_selected {i : String} {s : ScannerState} {A : Warrant} {q : SurfPos} {l c : Nat}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (he : scanNextToken_preprocess s=.error (.tabInIndentation l c)) : BadTab s q := by
  obtain ⟨p,hp⟩ := corr_of_prefix path
  have hbad := bad_preprocess hp he
  have hal := hb.aligned
  rw [surf_of_corr (prefix_input path) hp] at hal
  rw [←hal,skipSep_stop hstop] at hbad
  exact hbad

lemma entry_preprocess_tab {i : String} {s : ScannerState} {A : Warrant} {q : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hor : EntryOriginIn i A q) (l c : Nat) :
    scanNextToken_preprocess s≠.error (.tabInIndentation l c) := by
  intro he
  exact entry_cannot_bad_tab (prefix_input path) hor (bad_at_selected path hb hstop he)

lemma custody_preprocess_tab {i : String} {s : ScannerState} {A : Warrant} {q : SurfPos}
    {o : Owner} (path : ScanPrefix i s) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (ha : A o) (hcu : Custody o q) (henv : SourceEnv i A)
    (hroot : o.floor=0 → tabNextOk q.chars=true) (l c : Nat) :
    scanNextToken_preprocess s≠.error (.tabInIndentation l c) := by
  intro he
  have hfloor := (warrant_floor_at_custody (hb.env _ ha) hcu hb.aligned).1
  exact bad_tab_at_floor_false (prefix_input path) hfloor
    (custody_tab_floor hcu (henv _ ha)) hroot (bad_at_selected path hb hstop he)

/-- All lexical heads in this family are explicitly accepted after a tab
at the stream floor, while the source owner excludes tabs below any positive
floor. This covers properties as well as aliases, quotes and flow openers. -/
lemma ordinary_source_tab_ok {A : Warrant} {q r : SurfPos} (h : ValueOrdinary A q r) :
    tabNextOk q.chars=true := by
  cases h with
  | tag _ _ h _ => obtain ⟨_,_,rfl⟩ := tag_head h; rfl
  | anchor _ _ h => obtain ⟨_,_,rfl⟩ := anchor_head h; rfl
  | alias _ _ h _ => obtain ⟨_,_,rfl⟩ := alias_head h; rfl
  | single _ _ h _ _ => cases h; cases ‹GLit '\'' q _›; rfl
  | double _ _ h _ => cases h; cases ‹GLit '"' q _›; rfl
  | seq _ _ h _ _ => cases h <;> cases ‹GLit '[' q _› <;> rfl
  | map _ _ h _ _ => cases h <;> cases ‹GLit '{' q _› <;> rfl

lemma ordinary_owner {A : Warrant} {q r : SurfPos} (h : ValueOrdinary A q r) :
    ∃ o, A o ∧ Custody o q := by
  cases h <;> exact ⟨_,by assumption,by assumption⟩

lemma ordinary_preprocess_tab {i : String} {s : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (h : ValueOrdinary A q r)
    (henv : SourceEnv i A) (l c : Nat) :
    scanNextToken_preprocess s≠.error (.tabInIndentation l c) := by
  obtain ⟨o,ha,hcu⟩ := ordinary_owner h
  exact custody_preprocess_tab path hb (productive_sepStop (A:=A) (.ordinary h.source)) ha hcu henv
    (fun _ => ordinary_source_tab_ok h) l c


/-- The only productive schedule arms still requiring a top-level tab
receipt are plain scalars and block scalar headers. When the owner has
a positive floor, those arms are already safe. Every original entry,
property, alias, quote and flow collection is discharged. -/
lemma productive_bad_tab_frontier {i : String} {s : ScannerState} {A B : Warrant}
    {m n : Option SurfPos} {q r : SurfPos} {l c : Nat}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q)
    (h : SProductive i A B m n q r) (henv : SourceEnv i A)
    (he : scanNextToken_preprocess s=.error (.tabInIndentation l c)) :
    NativeFloor s=0 := by
  have hstop := productive_sepStop h.source
  cases h with
  | ordinary ho _ _ => exact (ordinary_preprocess_tab path hb ho henv l c he).elim
  | dash hor _ _ _ _ | question hor _ _ _ _ | explicitColon hor _ _ _ _ _ _ | emptyColon hor _ _ _ _ _ | implicitPair hor _ _ _ _ _ _ =>
    exact (entry_preprocess_tab path hb hstop hor l c he).elim
  | nodePlain ha hcu _ _ _ _ _ | literal ha hcu _ _ _ _ | folded ha hcu _ _ _ _ =>
    have hfloor := (warrant_floor_at_custody (hb.env _ ha) hcu hb.aligned).1
    by_cases hz : NativeFloor s=0
    · exact hz
    · exact (custody_preprocess_tab path hb hstop ha hcu henv
        (fun h => (hz (hfloor.trans h)).elim) l c he).elim

end L4YAML.Tests.Guards.GrammarPreprocessTab
