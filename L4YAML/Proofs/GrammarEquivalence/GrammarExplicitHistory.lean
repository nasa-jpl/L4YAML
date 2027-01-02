module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyHistory
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutScheduleNative
public import L4YAML.Proofs.GrammarEquivalence.PendingLineOrigin
public import L4YAML.Proofs.GrammarEquivalence.ReservationMarks
public import L4YAML.Proofs.GrammarEquivalence.FlowFollowTransport

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutScheduleNative L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarEntryLineHistory L4YAML.Tests.Guards.GrammarEntryTab
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarLineStamp
open L4YAML.Tests.Guards.GrammarPropertyHistory
namespace L4YAML.Tests.Guards.GrammarExplicitHistory


open L4YAML.Tests.Guards.PendingLineOrigin L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Proofs.PendingKeySound L4YAML.Proofs.PendingKeysStable

/-- The exact original source question of every surviving native pending
line, including marks that survive nested flows and stack unwinding. -/
def NativeQuestionOrigin (i : String) (s : ScannerState) (l : Nat) : Prop :=
  ∃ u v t, ScanPrefix i u ∧ scanNextToken_preprocess u=.ok (some (v,'?')) ∧
    scanNextToken u=.ok (some t) ∧ scanKey (adOf v)=.ok t ∧
    (adOf v).inFlow=false ∧ v.line=l ∧
    (skipSep (surf i s)).chars.length<(skipSep (surf i u)).chars.length

lemma mark_step_exact {i : String} {s t : ScannerState} (path : ScanPrefix i s)
    (hs : scanNextToken s=.ok (some t)) {j : Nat} {e : IndentEntry} {l : Nat}
    (hm : MarkLine t j e l) : MarkLine s j e l ∨ NativeQuestionOrigin i t l := by
  obtain ⟨p,c,hpre,harms⟩ := step_arms hs
  have hprep := preprocess_marks hpre
  have had : MarkLineLe (adOf p) p := by unfold adOf; split <;> exact .of_eq rfl rfl
  have hadline : (adOf p).line=p.line := by unfold adOf; split <;> rfl
  have prev (h : MarkLineLe t (adOf p)) := (h.trans (had.trans hprep)) j e l hm
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · exact .inl ((structural_marks hstr).trans hprep j e l hm)
  · exact .inl (prev (flow_marks hflow))
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨hc,he⟩ | ⟨hc,he⟩ | ⟨hc,he⟩
    · by_cases hf : (adOf p).inFlow=false
      · exact .inl (prev (blockEntry_marks hf he))
      · have hf' : (adOf p).inFlow=true := by simpa using hf
        rw [hc] at hblock
        unfold scanNextToken_dispatchBlockIndicators at hblock
        simp [hf',pure,Except.pure] at hblock
    · by_cases hf : (adOf p).inFlow=false
      · rcases key_marks hf he hm with hold | hl
        · exact .inl (hprep j e l (had j e l hold))
        · subst c
          rw [hadline] at hl
          exact .inr ⟨s,p,t,path,hpre,hs,he,hf,hl.symm,(native_success_advance path hs).2⟩
      · have hf' : (adOf p).inFlow=true := by simpa using hf
        exact .inl (prev (.of_eq (L4YAML.Proofs.FlowIndentStable.scanKey_indents_of_inFlow hf' he)
          (scanKey_pendingKeys_of_inFlow hf' he)))
    · exact .inl (prev (value_marks he))
  · exact .inl (prev (content_marks hcontent))

lemma mark_origin {i : String} {s : ScannerState} (path : ScanPrefix i s)
    {j : Nat} {e : IndentEntry} {l : Nat} (hm : MarkLine s j e l) : NativeQuestionOrigin i s l := by
  induction path with
  | seed =>
    have he : (scanSeed i).pendingKeys = #[none] := by
      unfold scanSeed
      split
      · change ((ScannerState.mk' i).emit .streamStart).advance.pendingKeys = #[none]
        rw [advance_preserves_pendingKeys]; rfl
      · rfl
    have hn := hm.2.2
    rw [he] at hn
    by_cases hj : j=0
    · subst j; simp at hn
    · rw [Array.getElem?_eq_none (by simp; omega)] at hn
      cases hn
  | @step s t path hs ih =>
    rcases mark_step_exact path hs hm with hold|hnew
    · obtain ⟨u,v,w,hu,hv,hw,hkey,hf,hl,hlen⟩ := ih hold
      exact ⟨u,v,w,hu,hv,hw,hkey,hf,hl,Nat.lt_trans (native_success_advance path hs).2 hlen⟩
    · exact hnew

/-- Line-entry indentation excludes even a hidden pending question's
same-line register: not just the visible property and marker history. -/
lemma line_entry_no_pending_mark {i : String} {s p : ScannerState} {A : Warrant}
    {a q : SurfPos} {n : Nat} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hsrc : a.chars<:+i.toList) (hline : AtLine a) (hind : SIndent n a q)
    (hq : q.chars≠[]) : NoMarkAt p p.line := by
  intro j e hm
  have hm' := preprocess_marks hp j e p.line hm
  obtain ⟨u,v,t,hu,hv,ht,_,_,hvl,hlen⟩ := mark_origin path hm'
  obtain ⟨x,hcx⟩ := corr_of_prefix hu
  obtain ⟨y,hcy,hy⟩ := land_skip hcx hv
  have hhead : y.chars.head?=some '?' := (peek_eq_head_of_corr hcy).symm.trans (preprocess_peek_eq u v '?' hv)
  have hyStop : SepStop y := by
    obtain ⟨cs,col⟩ := y
    cases cs with
    | nil => simp at hhead
    | cons d tl => simp at hhead; subst d; simp [SepStop]
  have hyLen : q.chars.length<y.chars.length := by
    rw [←hb.aligned,skipSep_stop hstop,surf_of_corr (prefix_input hu) hcx,hy,skipSep_stop hyStop] at hlen
    exact hlen
  have hvi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hv).trans (prefix_input hu)
  have hpi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
  exact line_entry_no_earlier_content hcy hc hvi hpi hvl.symm hsrc hline hind hyLen hq hhead (by decide) (by decide)

open L4YAML.Proofs.IndentStackMono
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase phase_ready)

/-- A live mark at a prepared colon's column is the innermost mark:
a strictly increasing native stack has no level beyond that cursor. -/
lemma marked_at_cursor_register {p : ScannerState}
    (hs : Sound p) (hm : Mono p) (hf : p.flowLevel=0)
    (hbound : p.currentIndent≤(p.col:Int))
    {j : Nat} {e : IndentEntry} {l : Nat} (hmark : MarkLine p j e l)
    (hcol : e.column=(p.col:Int)) :
    p.currentIndent=(p.col:Int) ∧ p.explicitKeyLine=some l ∧ p.explicitKeyCol=(p.col:Int) := by
  obtain ⟨hsz,he,hpk⟩ := hmark
  have hj := (Array.getElem?_eq_some_iff.mp he).1
  have hci := hm.le_currentIndent e (Array.mem_of_getElem? he)
  have hci' : p.currentIndent=(p.col:Int) := by omega
  have htop : j+1=p.indents.size := by
    by_cases h : j+1<p.indents.size
    · have hh := hm j h
      have he' := (Array.getElem?_eq_some_iff.mp he).2
      rw [he',hcol] at hh
      have hc := hm.le_currentIndent _ (Array.getElem_mem h)
      omega
    · omega
  have hcs : p.indentColumns[j]?=some (p.col:Int) := by
    rw [indentColumns_getElem?,he]; simp [hcol]
  have hreg := hs.reg hf
  rw [innermostPendingKey_eq,innermost_eq_go,hsz,←htop,go,hpk,hcs] at hreg
  simp at hreg
  exact ⟨hci',hreg.1,hreg.2⟩

lemma fresh_offset {p : ScannerState} {q : SurfPos} (hc : ScannerSurfCorr p q)
    (ha : Active p q) : p.simpleKey.pos.offset=p.offset := by
  obtain ⟨pre,hpre,hb,_⟩ := ha.sourcePrefix
  obtain ⟨post,hpost,hbp⟩ := hc.input_prefix
  have he : pre=post := List.append_cancel_right (hpre.symm.trans hpost)
  rw [he,hbp] at hb
  exact hb.symm

/-- With a mark at the cursor and an actual fresh reservation, a line
origin clears the phantom simple key and classifies the colon explicitly.
This is the precise remaining pending-journal obligation. -/
def HasMarkAt (p : ScannerState) (col : Nat) : Prop :=
  ∃ j e l, MarkLine p j e l ∧ e.column=(col:Int)

lemma line_colon_not_implicit_of_mark {i : String} {s p : ScannerState} {A : Warrant}
    {a q : SurfPos} {n : Nat}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q) (hstop : SepStop q)
    (hsrc : a.chars<:+i.toList) (hline : AtLine a) (hind : SIndent n a q)
    (hq : q.chars≠[]) (ha : Active p q) (hmark : HasMarkAt p p.col) :
    ¬ StreamStamp.Writes (adOf p) := by
  obtain ⟨j,e,l,hm,hcol⟩ := hmark
  have hn := line_entry_no_pending_mark path hp hc hb hstop hsrc hline hind hq
  have hneq : p.line≠l := by intro h; subst l; exact hn _ _ hm
  have hfl : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hb.depth
  have hnf : p.inFlow=false := by simp [ScannerState.inFlow,hfl]
  have hsp := preprocess_sound hp (bundle_of_prefix path).sound (bundle_of_prefix path).mono
  have hmp := preprocess_mono hp (bundle_of_prefix path).mono
  have hbound := prepared_floor path hp hnf
  rw [adOf_preserves_indent,adOf_preserves_col] at hbound
  obtain ⟨hci,hel,hec⟩ := marked_at_cursor_register hsp hmp hfl hbound hm hcol
  have hpos := fresh_offset hc ha
  let d := adOf p
  have hdf : d.inFlow=false := by unfold d adOf; split <;> exact hnf
  have hdc : d.currentIndent=(d.col:Int) := by
    unfold d
    rwa [adOf_preserves_indent,adOf_preserves_col]
  have hdl : d.explicitKeyLine=some l := by unfold d adOf; split <;> exact hel
  have hde : d.explicitKeyCol=(d.col:Int) := by unfold d adOf; split <;> exact hec
  have hdp : d.simpleKey.possible=true := by unfold d adOf; split <;> exact ha.possible
  have hdo : d.simpleKey.pos.offset=d.offset := by unfold d adOf; split <;> exact hpos
  have hdn : d.line≠l := by unfold d adOf; split <;> exact hneq
  have hclear : (scanValueClearKey d).simpleKey.possible=false := by
    unfold scanValueClearKey
    simp [hdl,hdp,hdo,hdn,hdc,emptyKeyNested]
  have hreg := scanValueClearKey_core d
  have hed : (scanValueClearKey d).explicitKeyLine=some l := hreg.2.2.2.1.trans hdl
  have hco : (scanValueClearKey d).explicitKeyCol=(d.col:Int) := hreg.2.2.2.2.1.trans hde
  change ¬ StreamStamp.Writes d
  simp [StreamStamp.Writes,hdf,hclear,hed,hco]

/-- Conversely, explicit classification itself demands a live native
mark at the colon's exact column. Thus the obligation is not an artifact
of the sufficient proof's representation. -/
lemma explicit_requires_mark {i : String} {s p : ScannerState}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hf : p.inFlow=false) (hw : ¬StreamStamp.Writes (adOf p)) : HasMarkAt p p.col := by
  have hnf : (adOf p).inFlow=false := by unfold adOf; split <;> exact hf
  unfold StreamStamp.Writes at hw
  have he : ((scanValueClearKey (adOf p)).explicitKeyLine.isSome &&
      !(scanValueClearKey (adOf p)).simpleKey.possible &&
      ((adOf p).inFlow || ((adOf p).col:Int) == (scanValueClearKey (adOf p)).explicitKeyCol))=true := by
    cases h : ((scanValueClearKey (adOf p)).explicitKeyLine.isSome &&
      !(scanValueClearKey (adOf p)).simpleKey.possible &&
      ((adOf p).inFlow || ((adOf p).col:Int) == (scanValueClearKey (adOf p)).explicitKeyCol))
    · exact (hw ⟨hnf,h⟩).elim
    · rfl
  simp only [Bool.and_eq_true,hnf,Bool.false_or,beq_iff_eq,Option.isSome_iff_exists] at he
  obtain ⟨⟨⟨l,hl⟩, _⟩,hcol⟩ := he
  obtain ⟨j,e,hm,hc⟩ := explicit_mark_at_colon path hp hf hl hcol
  exact ⟨j,e,l,hm,hc⟩

/-- Nothing except the survival of a native mark remains in the explicit
value classification, once the original source pair and renewal are known. -/
lemma explicit_colon_classification_iff {i : String} {s p : ScannerState} {A : Warrant}
    {q r : SurfPos} {m : Option SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q)
    (hphase : NativePhase i s m) (hr : Ready m q) (hl : GLit ':' q r)
    (henv : SourceEnv i A) (hlink : ExplicitColonLink A q) :
    (¬StreamStamp.Writes (adOf p)) ↔ HasMarkAt p p.col := by
  have hfl : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp]; exact hb.depth
  have hnf : p.inFlow=false := by simp [ScannerState.inFlow,hfl]
  constructor
  · exact explicit_requires_mark path hp hnf
  · intro hm
    obtain ⟨key,a,b,ev,ha,hq,_,hbody,hi,hcol⟩ := hlink
    have hsrc : b.chars<:+i.toList := (tBlockIndented_suffix hbody).trans ((glit_suffix hq).trans (henv _ ha))
    have hstop := GrammarLicensedExecution.lit_sepStop hl (by decide)
    have hnonempty : q.chars≠[] := by cases hl; simp
    have hready := phase_ready path hphase hr hnonempty
    have hactive := mode_prepare (.fresh rfl hready) hb.depth hp hc (.refl q)
    exact line_colon_not_implicit_of_mark path hp hc hb hstop hsrc (end_indented hbody) hi hnonempty hactive hm

open L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Proofs.PreprocessIndentStable

/-- Unwinding never drops a marked level at or below the landing column. -/
lemma unwind_keeps_mark {s : ScannerState} (col : Int) (fuel : Nat)
    {j : Nat} {e : IndentEntry} {l : Nat} (hmark : MarkLine s j e l) (hcol : e.column≤col) :
    MarkLine (unwindIndentsLoop s col fuel) j e l := by
  induction fuel generalizing s with
  | zero => simpa [unwindIndentsLoop] using hmark
  | succ fuel ih =>
    unfold unwindIndentsLoop
    split
    · rename_i hgate
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hgate
      obtain ⟨hsz,he,hpk⟩ := hmark
      have hj := (Array.getElem?_eq_some_iff.mp he).1
      have hbelow : j<s.indents.size-1 := by
        by_cases h : j=s.indents.size-1
        · have hci := currentIndent_eq_last (s:=s) (by omega)
          have het := (Array.getElem?_eq_some_iff.mp he).2
          subst j
          rw [het] at hci
          omega
        · omega
      apply ih
      · change MarkLine { (s.emit .blockEnd) with indents:=s.indents.pop, pendingKeys:=s.pendingKeys.pop } j e l
        refine ⟨by simp [hsz],?_,?_⟩
        · simp only [Array.getElem?_pop,if_pos hbelow]
          exact he
        · simp only [Array.getElem?_pop,hsz,if_pos hbelow]
          exact hpk
    · exact hmark

/-- The native stale-key operation preserves exactly those individual
marks for which its own gate is down. -/
lemma stale_keeps_mark {s : ScannerState}
    {j : Nat} {e : IndentEntry} {l : Nat} (hmark : MarkLine s j e l)
    (hgate : ∀ c, s.peek?=some c → PendingKeys.staleGate (s.col:Int) e.column c (s.peekAt? 1)=false) :
    MarkLine (closeStaleExplicitKey s) j e l := by
  rcases closeStaleExplicitKey_cases s with he|⟨c,hc,he⟩
  · rwa [he]
  · rw [he]
    obtain ⟨hsz,hind,hpk⟩ := hmark
    have hcol : s.indentColumns[j]?=some e.column := by rw [indentColumns_getElem?,hind]; rfl
    have hj := (Array.getElem?_eq_some_iff.mp hpk).1
    change (PendingKeys.closeStale s.indentColumns s.pendingKeys (s.col:Int) c (s.peekAt? 1)).size=s.indents.size ∧
      s.indents[j]?=some e ∧
      (PendingKeys.closeStale s.indentColumns s.pendingKeys (s.col:Int) c (s.peekAt? 1))[j]?=some (some l)
    refine ⟨by rw [closeStale_size,hsz],hind,?_⟩
    rw [closeStale_getElem?,if_pos hj,hcol]
    simp [hgate c hc,hpk]

lemma preprocess_keeps_mark {s p : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    {j : Nat} {e : IndentEntry} {l : Nat} (hmark : MarkLine s j e l)
    (hcol : e.column≤(p.col:Int))
    (hgate : PendingKeys.staleGate (p.col:Int) e.column c (p.peekAt? 1)=false) :
    MarkLine p j e l := by
  obtain ⟨u,w,hw,he,hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hp
  have hpc : p.col=u.col := by
    rw [he,closeStaleExplicitKey_col,saveSimpleKey_col]
  have huw : u.col=w.col := by
    rcases hu with rfl|rfl
    · rfl
    · exact unwindIndents_col _ _
  have hmW : MarkLine w j e l := by
    unfold MarkLine
    rw [skipToContent_preserves_indents _ _ hw,skipToContent_preserves_pendingKeys _ _ hw]
    exact hmark
  have hcolW : e.column≤(w.col:Int) := by rwa [hpc,huw] at hcol
  have hmU : MarkLine u j e l := by
    rcases hu with rfl|rfl
    · exact hmW
    · change MarkLine (unwindIndents w w.col) j e l
      exact unwind_keeps_mark _ _ hmW hcolW
  have hmS : MarkLine (saveSimpleKey u) j e l := by
    unfold MarkLine
    rw [saveSimpleKey_preserves_indents,saveSimpleKey_preserves_pendingKeys]
    exact hmU
  rw [he]
  apply stale_keeps_mark hmS
  intro d hd
  have hpd := preprocess_peek_eq _ _ _ hp
  have hpe : (saveSimpleKey u).peek?=some c := by rwa [he,L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek] at hpd
  have hdc := Option.some.inj (hd.symm.trans hpe)
  subst d
  rwa [←closeStaleExplicitKey_col (saveSimpleKey u),←closeStaleExplicitKey_peekAt? (saveSimpleKey u),←he]

/-- A pushed level does not disturb older exact marked slots. -/
lemma MarkLine.push_none {s t : ScannerState} {j : Nat} {e x : IndentEntry} {l : Nat}
    (hm : MarkLine s j e l) (hi : t.indents=s.indents.push x)
    (hp : t.pendingKeys=s.pendingKeys.push none) : MarkLine t j e l := by
  obtain ⟨hsz,he,hpk⟩ := hm
  have hj := (Array.getElem?_eq_some_iff.mp he).1
  refine ⟨by rw [hi,hp]; simp [hsz],?_,?_⟩
  · rw [hi,Array.getElem?_push_lt hj]; simpa [Array.getElem?_eq_getElem hj] using he
  · have hjp : j<s.pendingKeys.size := by omega
    rw [hp,Array.getElem?_push_lt hjp]; simpa [Array.getElem?_eq_getElem hjp] using hpk

lemma push_mapping_keeps {s : ScannerState} {j : Nat} {e : IndentEntry} {l : Nat}
    (hm : MarkLine s j e l) (col : Int) : MarkLine (pushMappingIndent s col) j e l := by
  unfold pushMappingIndent
  split
  · exact MarkLine.push_none hm rfl rfl
  · exact hm

lemma push_sequence_keeps {s : ScannerState} {j : Nat} {e : IndentEntry} {l : Nat}
    (hm : MarkLine s j e l) (col : Int) : MarkLine (pushSequenceIndent s col) j e l := by
  unfold pushSequenceIndent
  split
  · exact MarkLine.push_none hm rfl rfl
  · exact hm

lemma value_prepare_keeps {s : ScannerState} {j : Nat} {e : IndentEntry} {l : Nat}
    (hm : MarkLine s j e l) : MarkLine (scanValuePrepare s) j e l := by
  unfold scanValuePrepare
  repeat' split
  all_goals first | exact hm | exact MarkLine.push_none hm rfl rfl | exact push_mapping_keeps hm _

lemma close_other_keeps {s : ScannerState} {j : Nat} {e : IndentEntry} {l : Nat}
    (hm : MarkLine s j e l) {col : Int} (hne : e.column≠col) :
    MarkLine (s.clearPendingKeyAt col) j e l := by
  obtain ⟨hsz,he,hpk⟩ := hm
  have hj := (Array.getElem?_eq_some_iff.mp hpk).1
  have hcol : s.indentColumns[j]?=some e.column := by rw [indentColumns_getElem?,he]; rfl
  refine ⟨by simp [ScannerState.clearPendingKeyAt,closeAt_size,hsz],he,?_⟩
  change (PendingKeys.closeAt s.indentColumns s.pendingKeys col)[j]?=some (some l)
  rw [closeAt_getElem?,if_pos hj,hcol]
  simp [hne,hpk]

lemma block_entry_keeps {s t : ScannerState} {j : Nat} {e : IndentEntry} {l : Nat}
    (h : scanBlockEntry s=.ok t) (hnf : s.inFlow=false) (hm : MarkLine s j e l) :
    MarkLine t j e l := by
  have hw := push_sequence_keeps hm (s.col:Int)
  unfold MarkLine at hw ⊢
  rwa [scanBlockEntry_indents hnf h,scanBlockEntry_pendingKeys hnf h]

lemma deeper_key_keeps {s t : ScannerState} {j : Nat} {e : IndentEntry} {l : Nat}
    (h : scanKey s=.ok t) (hnf : s.inFlow=false) (hm : MarkLine s j e l)
    (hbound : s.currentIndent≤(s.col:Int)) (hdeep : e.column<(s.col:Int)) :
    MarkLine t j e l := by
  let u := pushMappingIndent s (s.col:Int)
  have hu : MarkLine u j e l := push_mapping_keeps hm _
  have hci : u.currentIndent=(s.col:Int) := by
    unfold u
    exact Int.le_antisymm (L4YAML.Proofs.IndentStackCover.pushMappingIndent_top_le hbound)
      (pushMappingIndent_le _ _)
  obtain ⟨hsz,he,hpk⟩ := hu
  have hj := (Array.getElem?_eq_some_iff.mp he).1
  have hne : j≠u.indents.size-1 := by
    intro h
    have hlast := currentIndent_eq_last (s:=u) (by omega)
    have he' := (Array.getElem?_eq_some_iff.mp he).2
    subst j
    rw [he'] at hlast
    omega
  unfold MarkLine
  rw [scanKey_indents hnf h,scanKey_pendingKeys hnf h]
  change (u.pendingKeys.set! (u.indents.size-1) (some s.line)).size=u.indents.size ∧
    u.indents[j]?=some e ∧ (u.pendingKeys.set! (u.indents.size-1) (some s.line))[j]?=some (some l)
  refine ⟨by simp [Array.set!_eq_setIfInBounds,hsz],he,?_⟩
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne (Ne.symm hne)]
  exact hpk

/-- A nested value may close its own register but not a strictly enclosing
mark. If the enclosing mark is the innermost register, the original
nested key position forces the scanner's survival branch. -/
lemma deeper_value_keeps {s t : ScannerState} {j : Nat} {e : IndentEntry} {l : Nat}
    (h : scanValue s=.ok t) (hnf : s.inFlow=false) (hm : MarkLine s j e l)
    (hs : Sound s) (hmono : Mono s) (hdeep : e.column<(s.col:Int))
    (hkey : s.simpleKey.possible=true → e.column<(s.simpleKey.pos.col:Int)) :
    MarkLine t j e l := by
  have hfl : s.flowLevel=0 := (inFlow_false_iff s).mp hnf
  have hr := hs.reg hfl
  have hcol : s.indentColumns[j]?=some e.column := by rw [indentColumns_getElem?,hm.2.1]; rfl
  have hregle := marked_le_innermost hs.slots hmono j l hm.2.2
  rw [hcol,←hr] at hregle
  simp at hregle
  let d := scanValueClearKey s
  have hcore := scanValueClearKey_core s
  have hdm : MarkLine d j e l := by unfold MarkLine d; rw [hcore.1,hcore.2.1]; exact hm
  have hdcol : d.explicitKeyCol=s.explicitKeyCol := hcore.2.2.2.2.1
  have hw := value_prepare_keeps hdm
  have hadv : MarkLine ((scanValuePrepare d).emit .value).advance j e l := by
    unfold MarkLine at hw ⊢
    rwa [L4YAML.Proofs.EmitterScannability.advance_preserves_indents,advance_preserves_pendingKeys]
  have hsurvive : e.column=d.explicitKeyCol → scanValueKeySurvives s d=true := by
    intro heq
    have hdeep' : (s.col:Int)>d.explicitKeyCol := by omega
    have hposs : d.simpleKey.possible=true → (d.simpleKey.pos.col:Int)>d.explicitKeyCol := by
      intro hposs
      have hk := scanValueClearKey_key s hposs
      exact (heq ▸ (show e.column<(d.simpleKey.pos.col:Int) by rw [hk]; exact hkey (by rw [hk] at hposs; exact hposs)))
    unfold scanValueKeySurvives
    cases he : d.explicitKeyLine <;> cases hpk : d.simpleKey.possible <;>
      simp_all [hnf,he,hpk,show (s.col:Int)≠d.explicitKeyCol by omega] <;> omega
  unfold scanValue at h
  simp only [bind,Except.bind] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Except.ok.injEq] at h
  subst h
  unfold MarkLine at hadv ⊢
  split
  · exact hadv
  · split
    · exact hadv
    · rename_i hsurv
      have hne : e.column≠d.explicitKeyCol := by
        intro he; exact hsurv (hsurvive he)
      exact close_other_keeps hadv hne

/-- A native step within the original explicit key's body. Flow steps
preserve the outer register wholesale; block steps must be strictly
deeper, including the start of any nested implicit key. -/
def KeyInteriorStep (col : Int) (s : ScannerState) : Prop :=
  s.inFlow=true ∨ ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧
    (col<(p.col:Int) ∨ (col=(p.col:Int) ∧ c='-' ∧ (p.peekAt? 1).all isBlankBool=true)) ∧
    scanNextToken_dispatchStructural p c=.ok none ∧
    (∀ t, scanNextToken_dispatchBlockIndicators (adOf p) c=.ok (some t) → c=':' → p.simpleKey.possible=true → col<(p.simpleKey.pos.col:Int))

lemma key_interior_keeps_mark {i : String} {s t : ScannerState}
    (path : ScanPrefix i s) (h : scanNextToken s=.ok (some t))
    {j : Nat} {e : IndentEntry} {l : Nat} (hm : MarkLine s j e l)
    (hint : KeyInteriorStep e.column s) : MarkLine t j e l := by
  rcases hint with hflow|⟨p,c,hpre,hcol,hstruct,hkey⟩
  · have haz := L4YAML.Tests.Guards.FlowFollowTransport.no_directive_in_flow_of_prefix path hflow
    have hdepth : 1≤s.flowLevel := by unfold ScannerState.inFlow at hflow; simp_all; omega
    obtain ⟨hi,hpk⟩ := flow_step_marks h hdepth haz
    unfold MarkLine at hm ⊢
    rwa [hi,hpk]
  · have hge : e.column≤(p.col:Int) := by rcases hcol with h|⟨h,_,_⟩ <;> omega
    have hstrict : c≠'-' → e.column<(p.col:Int) := by
      intro hn; rcases hcol with h|⟨_,h,_⟩; exact h; exact (hn h).elim
    have hgate : PendingKeys.staleGate (p.col:Int) e.column c (p.peekAt? 1)=false := by
      rcases hcol with h|⟨he,hc,hb⟩
      · simp [PendingKeys.staleGate,show ¬(p.col:Int)≤e.column by omega]
      · rw [he,hc]; cases hn : p.peekAt? 1 <;> simp_all [PendingKeys.staleGate,PendingKeys.indicatorAt]
    have hmp := preprocess_keeps_mark hpre hm hge hgate
    obtain ⟨p',c',he,harms⟩ := step_arms h
    rw [hpre] at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
    have had : MarkLine (adOf p) j e l := by unfold adOf; split <;> exact hmp
    by_cases hf : p.inFlow=true
    · have hsflow : s.inFlow=true := by
        unfold ScannerState.inFlow at hf ⊢
        rwa [preprocess_preserves_flowLevel _ _ _ hpre] at hf
      have haz := L4YAML.Tests.Guards.FlowFollowTransport.no_directive_in_flow_of_prefix path hsflow
      have hdepth : 1≤s.flowLevel := by unfold ScannerState.inFlow at hsflow; simp_all; omega
      obtain ⟨hi,hpk⟩ := flow_step_marks h hdepth haz
      unfold MarkLine at hm ⊢
      rwa [hi,hpk]
    · have hnf : p.inFlow=false := by simpa using hf
      have hdnf : (adOf p).inFlow=false := by unfold adOf; split <;> exact hnf
      have hbound := prepared_floor path hpre hnf
      have hdcol : (adOf p).col=p.col := adOf_preserves_col p
      have hdk : (adOf p).simpleKey=p.simpleKey := adOf_preserves_key p
      rcases harms with hs | hfl | hbl | ⟨_,hco⟩
      · rw [hstruct] at hs; cases hs
      · unfold MarkLine at had ⊢
        rwa [L4YAML.Proofs.FlowIndentStable.dispatchFlowIndicators_preserves_indents hfl,
          dispatchFlowIndicators_preserves_pendingKeys hfl]
      · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hbl with ⟨_,hd⟩|⟨hc,hd⟩|⟨hc,hd⟩
        · exact block_entry_keeps hd hdnf had
        · exact deeper_key_keeps hd hdnf had hbound (by rw [hdcol]; exact hstrict (by rw [hc]; decide))
        · have hsP := preprocess_sound hpre (bundle_of_prefix path).sound (bundle_of_prefix path).mono
          have hmP := preprocess_mono hpre (bundle_of_prefix path).mono
          have hsD : Sound (adOf p) := hsP.of_eq (by unfold adOf; split <;> rfl) (by unfold adOf; split <;> rfl) (by unfold adOf; split <;> rfl) (by unfold adOf; split <;> rfl) (by unfold adOf; split <;> rfl) (by unfold adOf; split <;> rfl)
          have hmD : Mono (adOf p) := by unfold adOf; split <;> exact hmP
          apply deeper_value_keeps hd hdnf had hsD hmD (by rw [hdcol]; exact hstrict (by rw [hc]; decide))
          intro hposs
          rw [hdk] at hposs ⊢
          exact hkey t hbl hc hposs
      · unfold MarkLine at had ⊢
        rwa [L4YAML.Proofs.IndentStackBase.dispatchContent_preserves_indents hco,
          dispatchContent_pendingKeys hco]

/-- The native segment inside a paired key: its source-floor witness is
the only requirement beyond the actual successful transitions. -/
inductive KeyInterior (col : Int) : ScannerState → ScannerState → Prop where
  | nil (s) : KeyInterior col s s
  | cons {s u t} : scanNextToken s=.ok (some u) → KeyInteriorStep col s →
      KeyInterior col u t → KeyInterior col s t

lemma key_interior_retains_mark {i : String} {s t : ScannerState}
    (path : ScanPrefix i s) {j : Nat} {e : IndentEntry} {l : Nat}
    (hm : MarkLine s j e l) (h : KeyInterior e.column s t) : MarkLine t j e l := by
  induction h with
  | nil => exact hm
  | cons hstep hint _ ih =>
    exact ih (.step path hstep) (key_interior_keeps_mark path hstep hm hint)

/-- A successful real question establishes a marked slot at its own
source column, with its original physical line. -/
lemma actual_question_mark {i : String} {s p t : ScannerState} {key : SurfPos}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'?')))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p key)
    (hz : p.flowLevel=0) (hd : scanKey (adOf p)=.ok t) :
    ∃ j e, MarkLine t j e p.line ∧ e.column=(key.col:Int) := by
  have ht := (bundle_of_prefix (.step path hs)).sound
  have hfl : t.flowLevel=0 := by rw [scanKey_preserves_flowLevel _ _ hd,adOf_flowLevel,hz]
  have hlc := L4YAML.Proofs.ExplicitKeyCoupling.scanKey_ok_explicitKey hd
  have hl : (adOf p).line=p.line := by unfold adOf; split <;> rfl
  rw [hl,adOf_preserves_col,←hc.col_eq] at hlc
  have hr := ht.reg hfl
  rw [hlc.1,hlc.2,innermostPendingKey_eq] at hr
  obtain ⟨j,_,hpk,hcol⟩ := innermost_some_mem _ _ _ _ hr.symm
  obtain ⟨col,hi,_⟩ := ht.slots.2 j _ hpk
  rw [hi] at hcol
  simp at hcol
  rw [indentColumns_getElem?] at hi
  obtain ⟨e,he,hec⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨j,e,⟨ht.slots.1,he,hpk⟩,hec.trans hcol⟩


end L4YAML.Tests.Guards.GrammarExplicitHistory
