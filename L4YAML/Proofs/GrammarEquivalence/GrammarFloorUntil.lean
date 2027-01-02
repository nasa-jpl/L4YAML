module
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarOwnedCut
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin QuietAt)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarExplicitSpanCut
open L4YAML.Tests.Guards.GrammarExplicitOriginAlignment
open L4YAML.Tests.Guards.GrammarNativeLanding
open L4YAML.Tests.Guards.GrammarTrackedSpanCut L4YAML.Tests.Guards.GrammarOriginAlignment
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
open L4YAML.Tests.Guards.GrammarRoleCut (RoleRel)
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarNativePhaseStack L4YAML.Tests.Guards.GrammarNativeEntryMark
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarOwnedColonCut (OwnerReceipt)
open L4YAML.Tests.Guards.GrammarSourceTapeSpan
namespace L4YAML.Tests.Guards.GrammarFloorUntil
def FloorUntil (i : String) (s : ScannerState) (e : SurfPos)
    (endStack endPS : List Bool) (minDepth : Nat) (locked : Bool) : Prop :=
  ∃ q before after ps live ex ks o,
    (skipSep q = skipSep (surf i s) ∧ (q = surf i s ∨ L4YAML.Proofs.ScannerCoupling.CommentOk s)) ∧
    RoleRel s.flowStack.toList.reverse (nativeRole s) before ∧
    Tape q e s.flowStack.toList.reverse endStack before after ps endPS live ex minDepth locked ∧
    Sync s ps (activeMark s) ∧ Aligned s ks o live ∧ ExplicitAligned s ex ∧
    (s.flowStack.toList.reverse ≠ [] → LastTokenReal s.tokens) ∧
    (s.inFlow = true → nativeRole s = .fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none)

structure FloorSourceStep (i : String) (s p : ScannerState) (c : Char) (e : SurfPos)
    (endStack endPS : List Bool) (minDepth : Nat) (locked : Bool) where
  landing : SurfPos
  finish : SurfPos
  nextStack : List Bool
  before : Role
  after : Role
  finalRole : Role
  phase : List Bool
  nextPhase : List Bool
  live : List Origin
  nextLive : List Origin
  explicit : List Origin
  nextExplicit : List Origin
  parked : Array (Option SurfPos)
  active : Option SurfPos
  corr : ScannerSurfCorr p landing
  byte : landing.chars.head?=some c
  role : RoleRel s.flowStack.toList.reverse (nativeRole s) before
  phaseSync : Sync s phase (activeMark s)
  align : Aligned s parked active live
  explicitAlign : ExplicitAligned s explicit
  real : s.inFlow=true → LastTokenReal s.tokens
  fresh : s.inFlow=true → nativeRole s=.fresh → s.simpleKeyAllowed=true ∧ s.explicitKeyLine=none
  fragment : Significant landing finish s.flowStack.toList.reverse nextStack before after phase nextPhase
  rest : Tape finish e nextStack endStack after finalRole nextPhase endPS nextLive nextExplicit minDepth locked
  delta : Delta s.flowLevel landing before live nextLive
  explicitDelta : ExplicitDelta s.flowLevel landing before explicit nextExplicit
  liveQuiet : ∀ n ∈ nextLive, QuietAt n.depth s.flowStack.toList.reverse nextStack before after phase nextPhase
  owner : OwnerReceipt s.flowStack.toList.reverse nextStack before phase nextPhase landing live explicit
  explicitQuiet : ∀ n ∈ nextExplicit, QuietAt n.depth s.flowStack.toList.reverse nextStack before after phase nextPhase

lemma floor_source_step {i : String} {s p : ScannerState} {c : Char} {e : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (ht : FloorUntil i s e endStack endPS minDepth locked) (hf : s.inFlow=true)
    (hnend : skipSep (surf i s)≠skipSep e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hhash : c ≠ '#') :
    Nonempty (FloorSourceStep i s p c e endStack endPS minDepth locked) := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,⟨hq,_⟩,hrole,hTape,hphase,hAlign,hExplicit,hreal,hfresh⟩ := ht
  obtain ⟨sp,hs⟩ := corr_of_prefix path
  obtain ⟨landing,hcl,hskip⟩ := land_skip hs hp
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hp
  have hhead := (peek_eq_head_of_corr hcl).symm.trans hpk
  have hland : skipSep q=landing := by rw [hq,surf_of_corr (prefix_input path) hs,hskip,prep_noncomment_stop hp hcl hhash]
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hstack : agrees s s.flowStack.toList.reverse := rfl
  have halen : s.flowStack.toList.reverse.length=s.flowLevel := (agreesSize hstack hsync).symm
  rcases L4YAML.Tests.Guards.GrammarOwnedColonCut.next hTape with ⟨hzero,_,_,hempty,_,_⟩ | ⟨r,k,x,y,rs,ls,es,hrel,hn,hfrag,hrest,hdelta,hex,_,hquiet,henotes,hown⟩
  · exact (hnend (hq.symm.trans hempty)).elim
  · rw [hland,halen] at hdelta hex
    rw [hland] at hfrag hown
    have hreal' : s.inFlow=true → LastTokenReal s.tokens := by
      intro hf
      apply hreal
      intro he
      have hfa := L4YAML.Tests.Guards.GrammarRoleFlowSeek.flow_agrees (s:=s) (a:=s.flowStack.toList.reverse) rfl hsync
      simp [he,hf] at hfa
    exact ⟨⟨landing,r,k,x,y,v,ps,rs,live,ls,ex,es,ks,o,hcl,hhead,hrole.trans hrel,hphase,hAlign,hExplicit,hreal',hfresh,hfrag,hrest,hdelta,hex,hquiet,hown,henotes⟩⟩


/-- The selected fragment cannot extend past the actual end of its document. -/
lemma floor_selected_within {i : String} {s p : ScannerState} {c : Char} {e : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (src : FloorSourceStep i s p c e endStack endPS minDepth locked) : e.chars.length ≤ src.finish.chars.length :=
  (tape_suffix src.rest).length_le

/-- A tape cannot lower the real native depth beneath its certified floor. -/
lemma floor_native_depth {i : String} {s : ScannerState} {e : SurfPos}
    {endStack endPS : List Bool} {minDepth : Nat} {locked : Bool}
    (path : ScanPrefix i s) (h : FloorUntil i s e endStack endPS minDepth locked) :
    minDepth≤s.flowLevel := by
  obtain ⟨q,u,v,ps,live,ex,ks,o,⟨hq,_⟩,hrole,hTape,hrest⟩ := h
  have hlen := hTape.erase.bounds.1
  have hsync := (L4YAML.Tests.Guards.FlowEofLeaf.prefix_keys path).1
  have hl : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
  rwa [hl] at hlen

end L4YAML.Tests.Guards.GrammarFloorUntil
