module
public import L4YAML.Proofs.GrammarEquivalence.GrammarCollectionLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarKeyInteriorReplay

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarExplicitHistory
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule L4YAML.Tests.Guards.GrammarBlockPropertyScheduleNative
open L4YAML.Tests.Guards.GrammarPropertyBodyRun L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedKeyExec L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase phase_ready)
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.GrammarDispatchChoice L4YAML.Tests.Guards.GrammarIndicatorTab
open L4YAML.Tests.Guards.GrammarPlainAcceptance L4YAML.Tests.Guards.GrammarBlockPlainSource
open L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarEntryRenewal L4YAML.Tests.Guards.GrammarLayoutNativeCut
open L4YAML.Tests.Guards.GrammarHashReceipts L4YAML.Tests.Guards.GrammarHashReady
open L4YAML.Tests.Guards.GrammarEntryOrigin L4YAML.Tests.Guards.GrammarLineStamp L4YAML.Tests.Guards.GrammarEntryLineHistory
open L4YAML.Tests.Guards.PendingLineOrigin L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Proofs.PendingKeySound L4YAML.Proofs.PendingKeysStable
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarKeyInteriorReplay (strict_interior dash_interior key_mode_interior segment_not_at_end)
open L4YAML.Tests.Guards.GrammarFrameRetention L4YAML.Tests.Guards.GrammarCollectionLanding
namespace L4YAML.Tests.Guards.GrammarCollectionInterior
lemma key_program_interior {floor : Nat} {i : String} {s t : ScannerState} {A : Warrant}
    {key q colon after : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hfloor : 0<floor) (hcol : floor≤key.col) (hk : TImplicitKey key colon ev)
    (hcolon : colonAt colon=true) (hl : GLit ':' colon after)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hlin : LineSpan key q)
    (hprog : KeyProgram key q colon) : KeyInteriorStep ((floor:Int)-1) s := by
  rcases key_next hprog hb hlin with ⟨hbc,hline⟩|⟨a,r,hba,hline,hprod,hrest⟩
  · have hmode := mode_trivia hm (boundary_same_skip hb hbc) (key_start_stop hk) (skipSep_stop (lit_sepStop hl (by decide)))
    obtain ⟨p,hp,hcorr,_⟩ := actual_colon_receipt path hbc hl hcolon hs
    exact key_mode_interior hfloor hcol hbc hmode hline hp hcorr
  · have hmode := mode_trivia hm (boundary_same_skip hb hba) (key_start_stop hk)
        (skipSep_stop (productive_sepStop (KeyProductive.source (A:=A) hprod)))
    obtain ⟨p,c,hp,hcorr,_⟩ := productive_native_landing path hba (KeyProductive.source (A:=A) hprod) hs
    exact key_mode_interior hfloor hcol hba hmode hline hp hcorr

lemma productive_interior {floor : Nat} {i : String} {s t : ScannerState} {A B : Warrant}
    {m n : Option SurfPos} {q r : SurfPos}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hfloor : 0<floor) (hb : AtBoundary i s A q) (hphase : NativePhase i s m)
    (hprod : SProductive i A B m n q r floor) : KeyInteriorStep ((floor:Int)-1) s := by
  cases hprod with
  | ordinary ho _ hcol =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.ordinary ho.source) hs
    apply strict_interior hfloor hcol hb.depth hp hcorr
    intro t _ hchar _
    subst c
    cases ho with
    | tag _ _ h _ _ _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
    | anchor _ _ h _ _ => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
    | alias _ _ h _ _ _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh
    | seq _ _ h _ _ => rw [(seq_source_head_strict h).1] at hh; contradiction
    | map _ _ h _ _ => rw [(map_source_head_strict h).1] at hh; contradiction
    | single _ _ h _ _ => cases h; cases ‹GLit '\'' q _›; simp at hh
    | double _ _ h _ => cases h; cases ‹GLit '"' q _›; simp at hh
  | nodePlain ha hcu h hc hf _ hcol =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.nodePlain ha hcu h hc hf) hs
    apply strict_interior hfloor hcol hb.depth hp hcorr
    intro t he _ _
    obtain ⟨a,hp1,_⟩ := plain_steps (c:=.flowOut) h
    have hcan := plain_first_can (ad_corr hcorr) (ad_noflow (native_outside hb.depth hp)) hh (block_first_ok (by rfl) hp1)
    rw [plain_dispatch_none _ _ (ad_noflow (native_outside hb.depth hp)) hcan] at he
    cases he
  | literal ha hcu h he _ hcol =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.literal ha hcu h he) hs
    apply strict_interior hfloor hcol hb.depth hp hcorr
    intro t _ hchar _
    subst c; cases h; simp at hh
  | folded ha hcu h he _ hcol =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.folded ha hcu h he) hs
    apply strict_interior hfloor hcol hb.depth hp hcorr
    intro t _ hchar _
    subst c; cases h; simp at hh
  | dash _ _ hl hblank _ hcol =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.dash hl hblank) hs
    have he : c='-' := Option.some.inj (hh.symm.trans (show q.chars.head?=some '-' from by cases hl; rfl))
    subst c
    exact dash_interior hfloor hcol hb.depth hp hcorr hl hblank
  | question _ _ hl hblank _ hcol =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.question hl hblank) hs
    apply strict_interior hfloor hcol hb.depth hp hcorr
    intro t _ hchar _
    subst c; cases hl; simp at hh
  | explicitColon _ hr hl hcolon _ _ hcol | emptyColon _ hr hl hcolon _ hcol =>
    obtain ⟨p,hp,hcorr,_⟩ := actual_colon_receipt path hb hl hcolon hs
    exact key_mode_interior hfloor hcol hb (.fresh rfl (phase_ready path hphase hr (by cases hl; simp))) (.refl _) hp hcorr
  | implicitPair _ hr hk hcolon _ hl _ hcol =>
    have hready := phase_ready path hphase hr (by
      have hlen := (implicit_key_requirements hk).2.2
      intro he; rw [he] at hlen; simp at hlen)
    exact GrammarCollectionInterior.key_program_interior path hs hfloor hcol hk hcolon hl hb (.fresh rfl hready) (.refl _) (original_key_program hk hcolon)

lemma cursor_interior {floor : Nat} {target : Warrant} {i : String}
    {s t : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t)) (hfloor : 0<floor)
    (hcur : RCursor i s b e floor target) :
    AtBoundary i s target e ∨ KeyInteriorStep ((floor:Int)-1) s := by
  cases hcur with
  | block hb hphase hlin hhash hinput henv =>
    rcases next_scheduled hlin hb hphase hinput henv.source with ⟨hd,_,_⟩|⟨C,D,k,l,a,r,hba,hpa,hprod,hsrc,hsourceEnv,hrest⟩
    · exact .inl hd
    · exact .inr (GrammarCollectionInterior.productive_interior path hs hfloor hba hpa hprod)
  | flow hcut _ _ _ _ _ =>
    exact .inr (.inl (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega))
  | key hk hc hl hb hm hline hprog _ _ _ _ _ hcol _ =>
    exact .inr (GrammarCollectionInterior.key_program_interior path hs hfloor hcol hk hc hl hb hm hline hprog)
  | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ =>
    exact .inr (.inl (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega))

lemma segment_not_at_end {i : String} {s u t : ScannerState} {e : SurfPos} {A : Warrant}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some u)) (ht : Segment u t)
    (hend : skipSep e=skipSep (surf i t)) (hb : AtBoundary i s A e) : False := by
  have hl := (native_success_advance path hs).2
  have hm := (segment_suffix (.step path hs) ht).length_le
  rw [←hb.aligned, hend] at hl
  omega

/-- Replay the exact successful scanner segment against any local grammar
schedule. No assumption of scanner acceptance beyond the supplied segment
is used, and it cannot run past the schedule's original source endpoint. -/
lemma segment_key_interior {floor : Nat} {target : Warrant} {docEnd : SurfPos}
    {i : String} {s t : ScannerState} {b e : SurfPos}
    (hseg : Segment s t) (path : ScanPrefix i s) (hm : Member i)
    (hdoc : DocumentWindow i b docEnd) (hendoc : docEnd.chars.length≤e.chars.length)
    (hpos : (skipSep (surf i s)).chars.length<b.chars.length)
    (hcur : RCursor i s b e floor target) (hfloor : 0<floor)
    (hend : skipSep e=skipSep (surf i t)) : KeyInterior ((floor:Int)-1) s t := by
  induction hseg with
  | nil => exact .nil _
  | cons hs ht ih =>
    rcases GrammarCollectionInterior.cursor_interior path hs hfloor hcur with hb|hi
    · exact (segment_not_at_end path hs ht hend hb).elim
    · rcases step_scheduled_body_at hm path hdoc hendoc (.inr hpos) (fun _ => hpos) hcur hs with hb|hr
      · exact (segment_not_at_end path hs ht hend hb).elim
      · have hnext := (native_success_advance path hs).2
        exact .cons hs hi (ih (.step path hs) (by omega) hr hend)


/-- The shared source-floor replay preserves an actual ancestor frame
through every successful native descendant, including nested flow. -/
lemma segment_keeps_frame {s t : ScannerState} {e : IndentEntry}
    (h : KeyInterior e.column s t) (hm : e∈s.indents) : e∈t.indents := by
  induction h with
  | nil => exact hm
  | cons hs hi ht ih =>
    apply ih
    rcases hi with hf|⟨p,c,hp,hcol,hstruct,_⟩
    · exact flow_keeps_frame hf hs hm
    · apply body_step_keeps_frame hp hs hstruct hm
      rcases hcol with h|⟨h,_,_⟩ <;> omega

end L4YAML.Tests.Guards.GrammarCollectionInterior
