module
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitHistory
public import L4YAML.Proofs.GrammarEquivalence.GrammarIndicatorTab
public import L4YAML.Proofs.GrammarEquivalence.ScannerOrder

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarExplicitHistory
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarLayoutBodyRun L4YAML.Tests.Guards.GrammarLayoutKeyProgram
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
namespace L4YAML.Tests.Guards.GrammarKeyInteriorReplay

/-- The enclosing key's column is strictly smaller than every ordinary
producer, including the start of any implicit key. The only allowed
equal-column producer is a genuine sequence entry. -/
lemma strict_interior {floor : Nat} {s p : ScannerState} {q : SurfPos} {c : Char}
    (hfloor : 0<floor) (hcol : floor≤q.col) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hk : ∀ t, scanNextToken_dispatchBlockIndicators (adOf p) c=.ok (some t) →
      c=':' → p.simpleKey.possible=true → (floor:Int)-1<(p.simpleKey.pos.col:Int)) :
    KeyInteriorStep ((floor:Int)-1) s := by
  have hf := native_outside hz hp
  have hpc : p.col≠0 := by rw [←hc.col_eq]; omega
  refine .inr ⟨p,c,hp,.inl (by rw [←hc.col_eq]; omega),?_,hk⟩
  simp [scanNextToken_dispatchStructural,hf,hpc,pure,Except.pure,bind,Except.bind]

lemma dash_interior {floor : Nat} {s p : ScannerState} {q r : SurfPos}
    (hfloor : 0<floor) (hcol : floor≤q.col+1) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,'-'))) (hc : ScannerSurfCorr p q)
    (hl : GLit '-' q r) (hblank : blankHead r.chars=true) :
    KeyInteriorStep ((floor:Int)-1) s := by
  have hf := native_outside hz hp
  have hq : q.chars='-'::r.chars := by cases hl; rfl
  have hpeek : p.peekAt? 1=r.chars.head? := by rw [peekAt_of_corr hc,hq]; cases r.chars <;> rfl
  have hblank' : (p.peekAt? 1).all isBlankBool=true := by rw [hpeek,←block_blank_eq]; exact hblank
  have hstruct := block_structural_none hf (marker_not_at_indicator hc hq (.inl rfl) hblank) (by decide : '-'≠'%')
  refine .inr ⟨p,'-',hp,?_,hstruct,?_⟩
  · by_cases h : floor≤q.col
    · exact .inl (by rw [←hc.col_eq]; omega)
    · exact .inr ⟨by rw [←hc.col_eq]; omega,rfl,hblank'⟩
  · intro t h he; contradiction

lemma key_mode_interior {floor : Nat} {i : String} {s p : ScannerState} {A : Warrant}
    {key q : SurfPos} {c : Char}
    (hfloor : 0<floor) (hcol : floor≤key.col)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hlin : LineSpan key q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q) :
    KeyInteriorStep ((floor:Int)-1) s := by
  have hactive := mode_prepare hm hb.depth hp hc hlin
  apply strict_interior hfloor (Nat.le_trans hcol hlin.col) hb.depth hp hc
  intro t _ _ _
  rw [hactive.column]; omega

lemma key_program_interior {floor : Nat} {i : String} {s t : ScannerState} {A : Warrant}
    {key q colon after : SurfPos} {ev : List L4YAML.Proofs.Serialization.SerializationWellFormed.Event}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hfloor : 0<floor) (hcol : floor≤key.col) (hk : TImplicitKey key colon ev)
    (hcolon : colonAt colon=true) (hl : GLit ':' colon after)
    (hb : AtBoundary i s A q) (hm : KeyMode s key q) (hlin : LineSpan key q)
    (hprog : KeyProgram q colon) : KeyInteriorStep ((floor:Int)-1) s := by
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
    | tag _ _ h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at hh
    | anchor _ _ h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at hh
    | alias _ _ h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at hh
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
  | dash _ _ hl hblank hcol =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.dash hl hblank) hs
    have he : c='-' := Option.some.inj (hh.symm.trans (show q.chars.head?=some '-' from by cases hl; rfl))
    subst c
    exact dash_interior hfloor hcol hb.depth hp hcorr hl hblank
  | question _ _ hl hblank hcol =>
    obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path hb (.question hl hblank) hs
    apply strict_interior hfloor hcol hb.depth hp hcorr
    intro t _ hchar _
    subst c; cases hl; simp at hh
  | explicitColon _ hr hl hcolon _ _ hcol | emptyColon _ hr hl hcolon _ hcol =>
    obtain ⟨p,hp,hcorr,_⟩ := actual_colon_receipt path hb hl hcolon hs
    exact key_mode_interior hfloor hcol hb (.fresh rfl (phase_ready path hphase hr (by cases hl; simp))) (.refl _) hp hcorr
  | implicitPair _ hr hk hcolon _ hl hcol =>
    have hready := phase_ready path hphase hr (by
      have hlen := (implicit_key_requirements hk).2.2
      intro he; rw [he] at hlen; simp at hlen)
    exact key_program_interior path hs hfloor hcol hk hcolon hl hb (.fresh rfl hready) (.refl _) (original_key_program hk hcolon)

lemma cursor_interior {floor : Nat} {target : Warrant} {i : String}
    {s t : ScannerState} {b e : SurfPos}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t)) (hfloor : 0<floor)
    (hcur : RCursor i s b e floor target) :
    AtBoundary i s target e ∨ KeyInteriorStep ((floor:Int)-1) s := by
  cases hcur with
  | block hb hphase hlin hhash hinput henv =>
    rcases next_scheduled hlin hb hphase hinput henv.source with ⟨hd,_,_⟩|⟨C,D,k,l,a,r,hba,hpa,hprod,hsrc,hsourceEnv,hrest⟩
    · exact .inl hd
    · exact .inr (productive_interior path hs hfloor hba hpa hprod)
  | flow hcut _ _ _ _ _ =>
    exact .inr (.inl (by have h := collection_depth path hcut; simp [ScannerState.inFlow]; omega))
  | key hk hc hl hb hm hline hprog _ _ _ _ _ hcol _ =>
    exact .inr (key_program_interior path hs hfloor hcol hk hc hl hb hm hline hprog)
  | keyFlow _ _ _ hcut _ _ _ _ _ _ _ _ _ _ _ _ =>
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
    rcases cursor_interior path hs hfloor hcur with hb|hi
    · exact (segment_not_at_end path hs ht hend hb).elim
    · rcases step_scheduled_body_at hm path hdoc hendoc (.inr hpos) (fun _ => hpos) hcur hs with hb|hr
      · exact (segment_not_at_end path hs ht hend hb).elim
      · have hnext := (native_success_advance path hs).2
        exact .cons hs hi (ih (.step path hs) (by omega) hr hend)

/-- A paired source key's original grammar body supplies its own native
interior certificate. The two length bounds place the replay within the
document's exact forbidden-free window. -/
lemma explicit_colon_from_source_body {i : String} {s p : ScannerState} {A : Warrant}
    {q r b docEnd : SurfPos} {m : Option SurfPos}
    (hm : Member i) (hdoc : DocumentWindow i b docEnd)
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hc : ScannerSurfCorr p q) (hb : AtBoundary i s A q)
    (hphase : NativePhase i s m) (hr : Ready m q) (hl : GLit ':' q r)
    (henv : SourceEnv i A) (hlink : ExplicitColonLink A q) (hcol : colonAt q=true)
    (hkeyBound : ∀ key, A (.explicitKey key) → key.chars.length≤b.chars.length)
    (hendBound : docEnd.chars.length≤q.chars.length) : ¬StreamStamp.Writes (adOf p) := by
  obtain ⟨key,a,e,ev,ha,hq,hblank,hbody,hi,hkeycol⟩ := hlink
  have hkeyInput : key.chars<:+i.toList := henv _ ha
  obtain ⟨start,t,hstart,ht,hseg,hdepth,hfloor,hland,hrec⟩ := hb.env _ ha
  have heq := owner_start_unique (.explicitKey hq) hstart
  subst start
  cases hrec with
  | explicitKey hu hv hstep hcv hz hd =>
    rename_i u v
    have hw := question_grant hu hv hstep hcv hz hq hd
    let W : Warrant := fun o => o=.explicitKey key
    have hba : AtBoundary i t W a := ⟨fun o ho => ho.symm ▸ hw,hland,hdepth⟩
    have hphase0 : NativePhase i t none := L4YAML.Proofs.PreprocessIndentStable.scanKey_simpleKeyAllowed hd
    have hhash := hash_question (ad_corr hcv) hq (by cases hq; exact blankBool_head hblank.2) hd
    have haCol : a.col=key.col+1 := by cases hq; rfl
    have hfollow : OwnerFollow (key.col+1) e := next_colon hi hl (end_indented hbody)
    obtain ⟨n,hlin,_⟩ := scheduled_indented (A:=W) (floor:=key.col+1) hbody (.explicitKey key) rfl
        (.explicitKey hq) (.explicitKey _) rfl (Nat.le_refl _) haCol hfollow none (ready_seed _)
    have hcur : RCursor i t b e (key.col+1) W := .block hba hphase0 hlin hhash
      ((glit_suffix hq).trans hkeyInput) ⟨(fun o ho => by change o=.explicitKey key at ho; subst o; exact hkeyInput),
        (fun k hk => by change Owner.explicitKey k=Owner.explicitKey key at hk; obtain rfl := Owner.explicitKey.inj hk; exact hkeyBound _ ha),
        (fun x hx => by change Owner.explicitValue x=Owner.explicitKey key at hx; cases hx),
        (fun x hx => by change Owner.root x=Owner.explicitKey key at hx; cases hx)⟩
    have hpos : (skipSep (surf i t)).chars.length<b.chars.length := by
      have hlt := (native_success_advance hu hstep).2
      have hsame : key=skipSep (surf i u) := by
        obtain ⟨x,hcx⟩ := corr_of_prefix hu
        obtain ⟨y,hcy,hy⟩ := land_skip hcx hv
        have hyq := surf_of_corr (L4YAML.Proofs.TabIndentBridge.preprocess_input hv |>.trans (prefix_input hu)) hcy
        have hkq := surf_of_corr (L4YAML.Proofs.TabIndentBridge.preprocess_input hv |>.trans (prefix_input hu)) hcv
        have he : y=key := hyq.symm.trans hkq
        rw [surf_of_corr (prefix_input hu) hcx,hy,he,skipSep_stop (lit_sepStop hq (by decide))]
      rw [←hsame] at hlt
      exact Nat.lt_of_lt_of_le hlt (hkeyBound key ha)
    have hend : skipSep e=skipSep (surf i s) := (sindent_skip hi).trans hb.aligned
    have hdocEnd := Nat.le_trans hendBound (sIndent_suffix hi).length_le
    have hint := segment_key_interior hseg ht hm hdoc hdocEnd hpos hcur (by omega) hend
    have hint' : KeyInterior (key.col:Int) t s := by simpa using hint
    obtain ⟨j,entry,hm0,he⟩ := actual_question_mark hu hv hstep hcv hz hd
    have hmS := key_interior_retains_mark ht hm0 (by rwa [he])
    have hce : entry.column=(p.col:Int) := by rw [he,←hc.col_eq,hkeycol]
    have hnext : (p.peekAt? 1).all isBlankBool=true := by
      have hsrc : q.chars=':'::r.chars := by cases hl; rfl
      rw [peekAt_of_corr hc,hsrc,show (':'::r.chars)[1]?=r.chars.head? by cases r.chars <;> rfl,←block_blank_eq]
      exact colon_literal_blank hl hcol
    have hgate : PendingKeys.staleGate (p.col:Int) entry.column ':' (p.peekAt? 1)=false := by
      rw [hce]
      cases h : p.peekAt? 1 <;> simp_all [PendingKeys.staleGate,PendingKeys.indicatorAt]
    have hmP := preprocess_keeps_mark hp hmS (by omega) hgate
    apply (explicit_colon_classification_iff path hp hc hb hphase hr hl henv
      ⟨key,a,e,ev,ha,hq,hblank,hbody,hi,hkeycol⟩).mpr
    exact ⟨j,entry,v.line,hmP,hce⟩

lemma prepared_source_landing {i : String} {s p : ScannerState} {q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hc : ScannerSurfCorr p q) (hn : c≠'#') : skipSep (surf i s)=q := by
  obtain ⟨x,hcx⟩ := corr_of_prefix path
  obtain ⟨y,hcy,hy⟩ := land_skip hcx hp
  have hi := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
  have he : y=q := (surf_of_corr hi hcy).symm.trans (surf_of_corr hi hc)
  rw [surf_of_corr (prefix_input path) hcx,hy,prep_noncomment_stop hp hcy hn,he]

lemma comparable_same_landing {i : String} {s t : ScannerState}
    (hs : ScanPrefix i s) (ht : ScanPrefix i t)
    (he : skipSep (surf i s)=skipSep (surf i t)) : s=t := by
  have trans {a b : ScannerState} (h : L4YAML.Tests.Guards.ScannerOrder.Forward a b) : Segment a b := by
    induction h with
    | refl => exact .nil _
    | cons h _ ih => exact .cons h ih
  rcases L4YAML.Tests.Guards.ScannerOrder.prefix_comparable hs ht with h|h
  · exact segment_same_landing_eq hs (trans h) he
  · exact (segment_same_landing_eq ht (trans h) he.symm).symm

/-- Every retained explicit-value producer is certified by its original
paired grammar key, irrespective of the later scanner state that uses it. -/
lemma explicit_value_source_no_write {i : String} {b x : SurfPos} {u v : ScannerState}
    (hm : Member i) (hu : ScanPrefix i u)
    (hv : scanNextToken_preprocess u=.ok (some (v,':'))) (hc : ScannerSurfCorr v x)
    (h : ExplicitValueSource i b x) : ¬StreamStamp.Writes (adOf v) := by
  obtain ⟨docEnd,s,p,A,m,r,hdoc,hs,hp,hcorr,hb,hphase,hr,hl,henv,hlink,hcol,hbound,hend⟩ := h
  have he := comparable_same_landing hu hs
    ((prepared_source_landing hu hv hc (by decide)).trans (prepared_source_landing hs hp hcorr (by decide)).symm)
  subst s
  have he' : v=p := (Prod.mk.inj (Option.some.inj (Except.ok.inj (hv.symm.trans hp)))).1
  subst p
  exact explicit_colon_from_source_body hm hdoc hu hv hc hb hphase hr hl henv hlink hcol hbound hend

end L4YAML.Tests.Guards.GrammarKeyInteriorReplay
