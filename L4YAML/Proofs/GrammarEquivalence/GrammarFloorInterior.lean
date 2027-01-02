module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFloorReplay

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
namespace L4YAML.Tests.Guards.GrammarFloorInterior

/-- The middle of a single original collection has floor ONE. Its final
    outer closer is a separate original source producer. -/
def InnerProgram (kind : Bool) (a m : SurfPos) : Prop :=
  ∃ (v : Role) (endPS : List Bool) (locked : Bool),
    Tape a m [kind] [kind] .fresh v [false,false] endPS [] [] 1 locked

lemma inner_balanced {a m : SurfPos} {e : Effect} {Q : Demand} {kind : Bool} {k : Option Bool}
    (h : Balanced true e .fresh Q a m k)
    (hk : ∀ b, k=some b → [kind].head?=some b) (hd : Domain e false) :
    InnerProgram kind a m := by
  obtain ⟨after,q,ht,_,_⟩ := h [kind] rfl hk .fresh rfl false [false] hd
  exact ⟨after,q::[false],e==.quiet,ht⟩

inductive CollectionProgram : SurfPos → SurfPos → Prop where
  | seq {q a m r} : GLit '[' q a → InnerProgram true a m → GLit ']' m r → CollectionProgram q r
  | map {q a m r} : GLit '{' q a → InnerProgram false a m → GLit '}' m r → CollectionProgram q r

lemma sequence_program {n : Nat} {ctx : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TFlowSequence n ctx q r ev) : CollectionProgram q r :=
  match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 => .seq h0
      (inner_balanced (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1) (k:=none) (by simp) trivial) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 => .seq h0
      (inner_balanced (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1)
        (tFlowSeqEntriesTape (inside_inFlowCtx _) h2 (safeSeqClose h3)
          (litStop_of_lit h3 (by simp)))) (by simp) (by simp [Domain,comp])) h3

lemma mapping_program {n : Nat} {ctx : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TFlowMapping n ctx q r ev) : CollectionProgram q r :=
  match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 => .map h0
      (inner_balanced (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1) (k:=none) (by simp) trivial) h2
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 => .map h0
      (inner_balanced (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1)
        (tFlowMapEntriesTape (inside_inFlowCtx _) h2 (safeMapClose h3)
          (litStop_of_lit h3 (by simp)))) (by simp) (by simp [Domain,comp])) h3

lemma collection_program {q r : SurfPos} (ho : FlowOrdinary q r) : CollectionProgram q r := by
  cases ho with
  | seq h _ _ _ => exact sequence_program h
  | map h _ _ _ => exact mapping_program h

/-- A locally active original collection has a protected inner floor and
    the actual original outer closing character still in source. -/
inductive CollectionCut (i : String) (s : ScannerState) (r : SurfPos) : Prop where
  | seq {m endPS locked} : GLit ']' m r → FloorUntil i s m [true] endPS 1 locked → CollectionCut i s r
  | map {m endPS locked} : GLit '}' m r → FloorUntil i s m [false] endPS 1 locked → CollectionCut i s r

lemma floor_equal_stack {i : String} {s : ScannerState} {m : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (h : FloorUntil i s m endStack endPS minDepth locked)
    (hf : s.flowStack.toList.reverse≠[])
    (he : skipSep (surf i s)=skipSep m) : s.flowStack.toList.reverse=endStack := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,⟨hq,_⟩,_,ht,_,_,_,_,_⟩ := h
  have he' := hq.trans he
  rcases L4YAML.Tests.Guards.GrammarOwnedColonCut.next ht with ⟨hz,_,_,_,_,_⟩ |
    ⟨r,k,x,y,rs,nextLive,nextEx,hrel,hn,hfrag,hrest,hdelta,hex,hquiet,hnotes,henotes,hown⟩
  · exact hz
  · have hlt := significant_flow_progress hfrag hf
    have hle := (tape_suffix hrest).length_le
    have hskip := (skip_suffix false m.chars m.col).length_le
    change (skipSep m).chars.length ≤ m.chars.length at hskip
    rw [he'] at hlt
    omega

lemma collection_depth {i : String} {s : ScannerState} {r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r) : 0<s.flowLevel := by
  cases h with | seq _ ht | map _ ht => exact floor_native_depth path ht

lemma floor_eof_impossible {i : String} {s : ScannerState} {r m : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool} {c : Char}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok none)
    (h : FloorUntil i s m endStack endPS minDepth locked)
    (hl : GLit c m r) (hsep : ¬(c=' ' ∨ c='\t') ∧ ¬(c='\n' ∨ c='\r') ∧ c≠'#') : False := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,⟨hq,_⟩,_,ht,_,_,_,_,_⟩ := h
  have hx := L4YAML.Tests.Guards.RefusalEndReceipt.exhausted_of_scan_none path hs
  unfold L4YAML.Tests.Guards.RefusalFlowEnd.Exhausted at hx
  rw [←hq] at hx
  rcases L4YAML.Tests.Guards.GrammarOwnedColonCut.next ht with ⟨_,_,_,hempty,_,_⟩ |
    ⟨r,k,x,y,rs,nextLive,nextEx,hrel,hn,hfrag,hrest,hdelta,hex,hquiet,hnotes,henotes,hown⟩
  · have hm : skipSep m=m := skipSep_stop (lit_sepStop hl hsep)
    rw [hempty,hm] at hx
    cases hl; simp at hx
  · exact hn hx

lemma collection_eof_impossible {i : String} {s : ScannerState} {r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r) (hs : scanNextToken s=.ok none) : False := by
  cases h with
  | seq hl ht => exact floor_eof_impossible path hs ht hl (by decide)
  | map hl ht => exact floor_eof_impossible path hs ht hl (by decide)

lemma enter_floor_seq {i : String} {s p t : ScannerState} {q a m : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,'['))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hl : GLit '[' q a)
    (ht : t=scanFlowSequenceStart (adOf p)) (hinner : InnerProgram true a m) :
    ∃ endPS locked, FloorUntil i t m [true] endPS 1 locked := by
  subst t
  obtain ⟨v,endPS,locked,htape⟩ := hinner
  have hpz : p.flowLevel=0 := by rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hz]
  have haz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpz]
  have hnf : (adOf p).inFlow=false := by simp [ScannerState.inFlow,haz]
  have hsync := FlowSync_preprocess s p '[' hp (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hsyncad : FlowSync (adOf p) := by unfold adOf; split <;> exact hsync
  have hzstack : (adOf p).flowStack.size=0 := hsyncad.1.symm.trans haz
  have hstack : (adOf p).flowStack=#[] := Array.size_eq_zero_iff.mp hzstack
  have hstack' : (scanFlowSequenceStart (adOf p)).flowStack.toList.reverse=[true] := by
    rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceStart_pushes_true,hstack]
    rfl
  have hsize : (adOf p).simpleKeyStack.size=(adOf p).flowLevel := hsyncad.2.trans hsyncad.1.symm
  obtain ⟨hcor,htoks⟩ := scanFlowSequenceStart_accepts (adOf p) (ad_corr hc) hl
  have hrole := role_after_push htoks (by decide)
  have hreal : LastTokenReal (scanFlowSequenceStart (adOf p)).tokens := by rw [htoks]; exact lastTokenReal_push (by simp)
  have hphase := seq_open_sync (Sync.zero (s:=adOf p) (m:=keyMark (adOf p).tokens (adOf p).simpleKey) haz) hsize
  have hledger := L4YAML.Tests.Guards.GrammarOriginLedger.open_seq (s:=adOf p)
    (ks:=#[]) (o:=none) (by simp [haz]) (KpSound.empty _) (PreparedOrigin.none _)
  have halign : Aligned (scanFlowSequenceStart (adOf p)) ((#[] : Array (Option SurfPos)).push none) none [] := by
    exact ⟨hledger,by simp,by simp⟩
  have hex := (L4YAML.Tests.Guards.GrammarLiveFlowKey.live_prefix (.step path hs)).explicitSize
  refine ⟨endPS,locked,a,.fresh,v,[false,false],[],[],_,none,?_,Or.inr hrole,?_,
    hphase,halign,ExplicitAligned.seed hex,fun _ => hreal,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hs)) hcor]; exact ⟨rfl,.inl rfl⟩
  · rwa [hstack']
  · intro _ _; exact ⟨rfl,rfl⟩

lemma enter_floor_map {i : String} {s p t : ScannerState} {q a m : SurfPos}
    (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hp : scanNextToken_preprocess s=.ok (some (p,'{'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hl : GLit '{' q a)
    (ht : t=scanFlowMappingStart (adOf p)) (hinner : InnerProgram false a m) :
    ∃ endPS locked, FloorUntil i t m [false] endPS 1 locked := by
  subst t
  obtain ⟨v,endPS,locked,htape⟩ := hinner
  have hpz : p.flowLevel=0 := by rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hz]
  have haz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpz]
  have hnf : (adOf p).inFlow=false := by simp [ScannerState.inFlow,haz]
  have hsync := FlowSync_preprocess s p '{' hp (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hsyncad : FlowSync (adOf p) := by unfold adOf; split <;> exact hsync
  have hzstack : (adOf p).flowStack.size=0 := hsyncad.1.symm.trans haz
  have hstack : (adOf p).flowStack=#[] := Array.size_eq_zero_iff.mp hzstack
  have hstack' : (scanFlowMappingStart (adOf p)).flowStack.toList.reverse=[false] := by
    rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingStart_pushes_false,hstack]
    rfl
  have hsize : (adOf p).simpleKeyStack.size=(adOf p).flowLevel := hsyncad.2.trans hsyncad.1.symm
  obtain ⟨hcor,htoks⟩ := scanFlowMappingStart_accepts (adOf p) (ad_corr hc) hl
  have hrole := role_after_push htoks (by decide)
  have hreal : LastTokenReal (scanFlowMappingStart (adOf p)).tokens := by rw [htoks]; exact lastTokenReal_push (by simp)
  have hphase := map_open_sync (Sync.zero (s:=adOf p) (m:=keyMark (adOf p).tokens (adOf p).simpleKey) haz) hsize
  have hledger := L4YAML.Tests.Guards.GrammarOriginLedger.open_map (s:=adOf p)
    (ks:=#[]) (o:=none) (by simp [haz]) (KpSound.empty _) (PreparedOrigin.none _)
  have halign : Aligned (scanFlowMappingStart (adOf p)) ((#[] : Array (Option SurfPos)).push none) none [] := by
    exact ⟨hledger,by simp,by simp⟩
  have hex := (L4YAML.Tests.Guards.GrammarLiveFlowKey.live_prefix (.step path hs)).explicitSize
  refine ⟨endPS,locked,a,.fresh,v,[false,false],[],[],_,none,?_,Or.inr hrole,?_,
    hphase,halign,ExplicitAligned.seed hex,fun _ => hreal,?_⟩
  · rw [surf_of_corr (prefix_input (.step path hs)) hcor]; exact ⟨rfl,.inl rfl⟩
  · rwa [hstack']
  · intro _ _; exact ⟨rfl,rfl⟩

/-- The whole original collection enters its protected floor-one middle
    at the actual native opener. The exact original outer closer is
    reserved and is not in the replayable interior tape. -/
lemma enter_collection {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (ho : FlowOrdinary q r)
    (hs : scanNextToken s=.ok (some t)) :
    CollectionCut i t r ∧ NativeEnv i t A := by
  obtain ⟨p,c,hp,hcorr,hhead⟩ := productive_native_landing path h (.ordinary ho.source) hs
  cases collection_program ho with
  | seq hl hinner hclose =>
    have hh : q.chars.head?=some '[' := by cases hl; rfl
    have he : c='[' := Option.some.inj (hhead.symm.trans hh)
    subst c
    obtain ⟨_,_,_,hcase⟩ := actual_outer_open hp hs h.depth (.inl rfl)
    rcases hcase with ⟨_,ht⟩|⟨hbad,_⟩
    · obtain ⟨endPS,locked,hcut⟩ := enter_floor_seq path h.depth hp hs hcorr hl ht hinner
      exact ⟨.seq hclose hcut,h.env.forward hs⟩
    · cases hbad
  | map hl hinner hclose =>
    have hh : q.chars.head?=some '{' := by cases hl; rfl
    have he : c='{' := Option.some.inj (hhead.symm.trans hh)
    subst c
    obtain ⟨_,_,_,hcase⟩ := actual_outer_open hp hs h.depth (.inr rfl)
    rcases hcase with ⟨hbad,_⟩|⟨_,ht⟩
    · cases hbad
    · obtain ⟨endPS,locked,hcut⟩ := enter_floor_map path h.depth hp hs hcorr hl ht hinner
      exact ⟨.map hclose hcut,h.env.forward hs⟩

open L4YAML.Tests.Guards.GrammarFlowSuccessfulPart
open L4YAML.Tests.Guards.GrammarFlowCommon
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarAcceptancePlan

lemma flow_close_no_none {p : ScannerState} {c : Char}
    (h : c=']' ∨ c='}') : scanNextToken_dispatchFlowIndicators p c≠.ok none := by
  intro hd
  have hd := L4YAML.Proofs.FlowAdjacency.peel_flowAdj hd
  rcases h with rfl|rfl
  all_goals simp only [bind,Except.bind,pure,Except.pure] at hd
  all_goals repeat' split at hd
  all_goals simp_all

lemma actual_close_dispatch {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hs : scanNextToken s=.ok (some t))
    (hf : s.inFlow=true) (hc : c=']' ∨ c='}') :
    scanNextToken_dispatchFlowIndicators (adOf p) c=.ok (some t) := by
  have hf' : p.inFlow=true := by unfold ScannerState.inFlow at *; rwa [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
  have hpk := preprocess_peek_eq s p c hp
  have h0 : p.peekAt? 0=p.peek? := rfl
  have hmarker : p.col=0 → atDocumentStart p=false ∧ atDocumentEnd p=false := by
    intro _; rcases hc with rfl|rfl <;> simp [atDocumentStart,atDocumentEnd,h0,hpk]
  have hd := inside_structural_none hf' (actual_floor hf hp hs) hmarker
    (c:=c) (by rcases hc with rfl|rfl <;> decide)
  have hn := flow_close_no_none (p:=adOf p) hc
  cases recipe_of_success hs with
  | structural hpre _ hstr => rw [hp] at hpre; cases hpre; rw [hd] at hstr; cases hstr
  | flow hpre _ _ _ hfl => rw [hp] at hpre; cases hpre; exact hfl
  | indicator hpre _ _ _ hfl _ => rw [hp] at hpre; cases hpre; exact (hn hfl).elim
  | content hpre _ _ _ hfl _ _ _ => rw [hp] at hpre; cases hpre; exact (hn hfl).elim

lemma seq_close_eq {p t : ScannerState} (h : scanNextToken_dispatchFlowIndicators p ']'=.ok (some t)) :
    t=scanFlowSequenceEnd p := by
  have h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals simp_all

lemma map_close_eq {p t : ScannerState} (h : scanNextToken_dispatchFlowIndicators p '}'=.ok (some t)) :
    t=scanFlowMappingEnd p := by
  have h := L4YAML.Proofs.FlowAdjacency.peel_flowAdj h
  simp only [bind,Except.bind,pure,Except.pure] at h
  repeat' split at h
  all_goals simp_all

/-- The actual reserved outer closing token is executed only after the
    certified interior is exhausted. Its precise original endpoint follows
    from the native bracket producer. -/
lemma run_reserved_close_seq {i : String} {s t : ScannerState} {m r : SurfPos}
    {endPS : List Bool} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s m [true] endPS 1 locked)
    (he : skipSep (surf i s)=skipSep m) (hl : GLit ']' m r)
    (hs : scanNextToken s=.ok (some t)) : t.flowLevel=0 ∧ skipSep (surf i t)=skipSep r := by
  have hpos := floor_native_depth path h
  have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hsne : s.flowStack.toList.reverse≠[] := by
    intro hh; have hsize : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    rw [hh] at hsize; simp at hsize; omega
  have hstack := floor_equal_stack h hsne he
  have hs1 : s.flowLevel=1 := by
    have hsize : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    rw [hstack] at hsize; exact hsize.symm
  obtain ⟨p,c,hp,hc,hh⟩ := prepared_boundary path hs he.symm (skipSep_stop (lit_sepStop hl (by decide)))
  have hchar : m.chars.head?=some ']' := by cases hl; rfl
  have hec : c=']' := Option.some.inj (hh.symm.trans hchar)
  subst c
  have hfl := actual_close_dispatch hp hs hf (.inl rfl)
  have ht := seq_close_eq hfl
  subst t
  have hcorr := (scanFlowSequenceEnd_accepts (adOf p) (ad_corr hc) hl).1
  have hpf : (adOf p).flowLevel=1 := by rw [adOf_flowLevel,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hs1]
  exact ⟨by rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowSequenceEnd_flowLevel_pos _ (by omega),hpf],
    by rw [surf_of_corr (prefix_input (.step path hs)) hcorr]⟩

lemma run_reserved_close_map {i : String} {s t : ScannerState} {m r : SurfPos}
    {endPS : List Bool} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s m [false] endPS 1 locked)
    (he : skipSep (surf i s)=skipSep m) (hl : GLit '}' m r)
    (hs : scanNextToken s=.ok (some t)) : t.flowLevel=0 ∧ skipSep (surf i t)=skipSep r := by
  have hpos := floor_native_depth path h
  have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hsne : s.flowStack.toList.reverse≠[] := by
    intro hh; have hsize : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    rw [hh] at hsize; simp at hsize; omega
  have hstack := floor_equal_stack h hsne he
  have hs1 : s.flowLevel=1 := by
    have hsize : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    rw [hstack] at hsize; exact hsize.symm
  obtain ⟨p,c,hp,hc,hh⟩ := prepared_boundary path hs he.symm (skipSep_stop (lit_sepStop hl (by decide)))
  have hchar : m.chars.head?=some '}' := by cases hl; rfl
  have hec : c='}' := Option.some.inj (hh.symm.trans hchar)
  subst c
  have hfl := actual_close_dispatch hp hs hf (.inr rfl)
  have ht := map_close_eq hfl
  subst t
  have hcorr := (scanFlowMappingEnd_accepts (adOf p) (ad_corr hc) hl).1
  have hpf : (adOf p).flowLevel=1 := by rw [adOf_flowLevel,L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp,hs1]
  exact ⟨by rw [L4YAML.Proofs.ScannerFlowCollection.scanFlowMappingEnd_flowLevel_pos _ (by omega),hpf],
    by rw [surf_of_corr (prefix_input (.step path hs)) hcorr]⟩

/-- A successful actual transition within a single original flow collection
    either retains the protected interior or finishes at its exact outer
    closing source position. It cannot silently return to block depth early. -/
lemma step_collection {i : String} {s t : ScannerState} {A : Warrant} {b e r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r) (he : NativeEnv i s A)
    (hdoc : DocumentWindow i b e) (hinside : (skipSep (surf i s)).chars.length<b.chars.length)
    (hend : e.chars.length≤r.chars.length) (hs : scanNextToken s=.ok (some t)) :
    AtBoundary i t A r ∨ (CollectionCut i t r ∧ NativeEnv i t A) := by
  have hpos := collection_depth path h
  have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
  cases h with
  | @seq m endPS locked hl ht =>
    by_cases hfinished : skipSep (surf i s)=skipSep m
    · obtain ⟨hz,hend'⟩ := run_reserved_close_seq path ht hfinished hl hs
      exact .inl ⟨he.forward hs,hend'.symm,hz⟩
    · have hle := (glit_suffix hl).length_le
      exact .inr ⟨.seq hl (preserve_floor_inside path hf ht hfinished hinside hdoc (Nat.le_trans hend hle) hs),he.forward hs⟩
  | @map m endPS locked hl ht =>
    by_cases hfinished : skipSep (surf i s)=skipSep m
    · obtain ⟨hz,hend'⟩ := run_reserved_close_map path ht hfinished hl hs
      exact .inl ⟨he.forward hs,hend'.symm,hz⟩
    · have hle := (glit_suffix hl).length_le
      exact .inr ⟨.map hl (preserve_floor_inside path hf ht hfinished hinside hdoc (Nat.le_trans hend hle) hs),he.forward hs⟩

lemma reserved_close_seq_corr {i : String} {s t : ScannerState} {m r : SurfPos}
    {endPS : List Bool} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s m [true] endPS 1 locked)
    (he : skipSep (surf i s)=skipSep m) (hl : GLit ']' m r)
    (hs : scanNextToken s=.ok (some t)) : ScannerSurfCorr t r := by
  have hpos := floor_native_depth path h
  have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hsne : s.flowStack.toList.reverse≠[] := by
    intro hh; have hsize : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    rw [hh] at hsize; simp at hsize; omega
  have hstack := floor_equal_stack h hsne he
  have hs1 : s.flowLevel=1 := by
    have hsize : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    rw [hstack] at hsize; exact hsize.symm
  obtain ⟨p,c,hp,hc,hh⟩ := prepared_boundary path hs he.symm (skipSep_stop (lit_sepStop hl (by decide)))
  have hchar : m.chars.head?=some ']' := by cases hl; rfl
  have hec : c=']' := Option.some.inj (hh.symm.trans hchar)
  subst c
  have hfl := actual_close_dispatch hp hs hf (.inl rfl)
  have ht := seq_close_eq hfl
  subst t
  have hcorr := (scanFlowSequenceEnd_accepts (adOf p) (ad_corr hc) hl).1
  exact hcorr

lemma reserved_close_map_corr {i : String} {s t : ScannerState} {m r : SurfPos}
    {endPS : List Bool} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s m [false] endPS 1 locked)
    (he : skipSep (surf i s)=skipSep m) (hl : GLit '}' m r)
    (hs : scanNextToken s=.ok (some t)) : ScannerSurfCorr t r := by
  have hpos := floor_native_depth path h
  have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hsne : s.flowStack.toList.reverse≠[] := by
    intro hh; have hsize : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    rw [hh] at hsize; simp at hsize; omega
  have hstack := floor_equal_stack h hsne he
  have hs1 : s.flowLevel=1 := by
    have hsize : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    rw [hstack] at hsize; exact hsize.symm
  obtain ⟨p,c,hp,hc,hh⟩ := prepared_boundary path hs he.symm (skipSep_stop (lit_sepStop hl (by decide)))
  have hchar : m.chars.head?=some '}' := by cases hl; rfl
  have hec : c='}' := Option.some.inj (hh.symm.trans hchar)
  subst c
  have hfl := actual_close_dispatch hp hs hf (.inr rfl)
  have ht := map_close_eq hfl
  subst t
  have hcorr := (scanFlowMappingEnd_accepts (adOf p) (ad_corr hc) hl).1
  exact hcorr

lemma collection_close_corr {i : String} {s t : ScannerState} {b e r : SurfPos}
    (path : ScanPrefix i s) (h : CollectionCut i s r)
    (hdoc : DocumentWindow i b e) (hinside : (skipSep (surf i s)).chars.length<b.chars.length)
    (hend : e.chars.length≤r.chars.length) (hs : scanNextToken s=.ok (some t)) (hz : t.flowLevel=0) :
    ScannerSurfCorr t r := by
  have hpos := collection_depth path h
  have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
  cases h with
  | @seq m endPS locked hl ht =>
    by_cases hfinished : skipSep (surf i s)=skipSep m
    · exact reserved_close_seq_corr path ht hfinished hl hs
    · have hle := (glit_suffix hl).length_le
      have ht' := preserve_floor_inside path hf ht hfinished hinside hdoc (Nat.le_trans hend hle) hs
      have hf' := floor_native_depth (.step path hs) ht'
      omega
  | @map m endPS locked hl ht =>
    by_cases hfinished : skipSep (surf i s)=skipSep m
    · exact reserved_close_map_corr path ht hfinished hl hs
    · have hle := (glit_suffix hl).length_le
      have ht' := preserve_floor_inside path hf ht hfinished hinside hdoc (Nat.le_trans hend hle) hs
      have hf' := floor_native_depth (.step path hs) ht'
      omega

end L4YAML.Tests.Guards.GrammarFloorInterior
