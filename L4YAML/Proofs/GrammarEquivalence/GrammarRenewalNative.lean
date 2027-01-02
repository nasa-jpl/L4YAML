module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalSchedule

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarRenewalSchedule L4YAML.Tests.Guards.GrammarEntryRenewal
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add Licensed)
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarBlockPlainSource L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop
open L4YAML.Tests.Guards.GrammarBlockPlainOwnedReplay
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarRenewalNative

/-- The precise discharged/dirty state of the original scanner key flag.
    An unarmed source endpoint is transported only through inline white,
    which cannot consume the line break that renews a later entry. -/
def NativePhase (i : String) (s : ScannerState) (m : Option SurfPos) : Prop :=
  match m with
  | none => s.simpleKeyAllowed=true
  | some a => LineSpan a (surf i s)

lemma phase_ready {i : String} {s : ScannerState} {m : Option SurfPos} {q : SurfPos}
    (path : ScanPrefix i s) (hp : NativePhase i s m) (hr : Ready m q) (hne : q.chars≠[]) :
    FreshAt s q := by
  rcases hr with rfl|⟨a,rfl,hgap⟩|he
  · exact renewed_from_armed hp
  · exact renewed_from_gap path (gap_after_line_span hp hgap)
  · exact (hne he).elim

lemma phase_corr {i : String} {s : ScannerState} {r : SurfPos}
    (path : ScanPrefix i s) (hc : ScannerSurfCorr s r) : NativePhase i s (some r) := by
  unfold NativePhase
  rw [surf_of_corr (prefix_input path) hc]
  exact .refl _

/-- Strengthen the prior exact block plain receipt: the extra native
    characters at its endpoint are the actual inline-white span. -/
lemma plain_owned_phase {i : String} {s p t : ScannerState}
    {o : Owner} {q r e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hw : NativeWarrant i s o) (hc : Custody o q)
    (he : skipSep q=skipSep (surf i s)) (hcorr : ScannerSurfCorr p q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hg : SNsPlainMultiLine o.floor .flowOut q r)
    (hcomment : SSLComments r e) (hfollow : OwnerFollow o.floor e)
    (hfree : SForbiddenFree q r) (hd : scanPlainScalar (adOf p)=.ok t) :
    NativePhase i t (some r) := by
  obtain ⟨hf,hz⟩ := prepared_floor_at_custody hw hc he hcorr hp
  have hpz : p.flowLevel=0 := by rwa [preprocess_preserves_flowLevel _ _ _ hp]
  have hadz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hpz]
  have hflow : (adOf p).inFlow=false := by simp [ScannerState.inFlow,hadz]
  have hadcorr := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcorr
  have hdoc : (adOf p).col=0 → atDocumentBoundary (adOf p)=false :=
    fun _ => boundary_false hadcorr (forbidden_head hfree (plain_multi_strict hg))
  have hfloor : (o.floor:Int)>(adOf p).currentIndent := by
    unfold NativeFloor at hf
    omega
  have hci : (max 0 ((adOf p).currentIndent+1)).toNat≤o.floor := by exact Nat.le_of_eq hf
  cases hg with
  | mk _ first hfirst hnext =>
    have hfirstcol := block_first_line_col hfirst
    have hlastcol : 1≤r.col := plain_next_col hnext hfirstcol
    obtain ⟨w,b,hwhite,hstop,hstrict⟩ := comments_plain_end hcomment hlastcol hfollow
    obtain ⟨pre,hpre⟩ := snsPlainOneLine_suffix hfirst
    have hlen := plain_one_strict hfirst
    have hfree' : SForbiddenFree _ r := hfree.restrict hpre.symm (by intro hz; omega)
    have hnext' := block_nextLines_exact (by rfl : GrammarBlockPlainSource.BlockCtx .flowOut) hnext hfirstcol hfree'
    obtain ⟨u,_,hu,hcorr',_⟩ := scan_block_plain_extended (adOf p) hflow hadcorr
      (block_one_line_ok (by rfl) hfirst) hnext' hwhite (extended_source_end hstop hf)
      hstrict hdoc hfloor hci
    rw [hd] at hu
    cases hu
    unfold NativePhase
    rw [surf_of_corr (prefix_input (.step path hs)) hcorr']
    exact star hwhite (fun _ _ => white)

inductive SProductive : Warrant → Warrant → Option SurfPos → Option SurfPos → SurfPos → SurfPos → Prop where
  | ordinary {A m q r} : Ordinary q r → SProductive A A m (some r) q r
  | nodePlain {A m o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → SProductive A A m (some r) q r
  | literal {A m o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → SProductive A A m none q r
  | folded {A m o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → SProductive A A m none q r
  | dash {A m q r} : Ready m q → GLit '-' q r → blankHead r.chars=true →
      SProductive A (add A (.sequence q)) m none q r
  | question {A m q r} : Ready m q → GLit '?' q r → BlockQuestionAt r →
      SProductive A (add A (.explicitKey q)) m none q r
  | explicitColon {A m q r} : Ready m q → GLit ':' q r → colonAt q=true →
      SProductive A (add A (.explicitValue q)) m none q r
  | implicitPair {A m key q r ev} : Ready m key → TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r →
      SProductive A (add A (.implicitValue key q)) m none key r
  | emptyColon {A m q r} : Ready m q → GLit ':' q r → colonAt q=true →
      SProductive A (add A (.emptyValue q)) m none q r

lemma next_scheduled {i : String} {s : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : Schedule A B m n q r) (hb : AtBoundary i s A q) (hp : NativePhase i s m) :
    (AtBoundary i s B r ∧ NativePhase i s n) ∨
      ∃ C D k l a b, AtBoundary i s C a ∧ NativePhase i s k ∧
        SProductive C D k l a b ∧ Schedule D B l n b r := by
  induction h with
  | nil => exact .inl ⟨hb,hp⟩
  | trivia _ he => exact .inl ⟨hb.trivia he,hp⟩
  | ordinary h => exact .inr ⟨_,_,_,_,_,_,hb,hp,.ordinary h,.nil⟩
  | nodePlain ha hc hg hcom hf => exact .inr ⟨_,_,_,_,_,_,hb,hp,.nodePlain ha hc hg hcom hf,.nil⟩
  | literal ha hc hg he => exact .inr ⟨_,_,_,_,_,_,hb,hp,.literal ha hc hg he,.nil⟩
  | folded ha hc hg he => exact .inr ⟨_,_,_,_,_,_,hb,hp,.folded ha hc hg he,.nil⟩
  | dash hr hl hblank => exact .inr ⟨_,_,_,_,_,_,hb,hp,.dash hr hl hblank,.nil⟩
  | question hr hl hf => exact .inr ⟨_,_,_,_,_,_,hb,hp,.question hr hl hf,.nil⟩
  | explicitColon hr hl hf => exact .inr ⟨_,_,_,_,_,_,hb,hp,.explicitColon hr hl hf,.nil⟩
  | implicitPair hr hk hc hplan hl => exact .inr ⟨_,_,_,_,_,_,hb,hp,.implicitPair hr hk hc hplan hl,.nil⟩
  | emptyColon hr hl hf => exact .inr ⟨_,_,_,_,_,_,hb,hp,.emptyColon hr hl hf,.nil⟩
  | append _ ht ih1 ih2 =>
    rcases ih1 hb hp with ⟨hba,hpa⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,hrest⟩
    · exact ih2 hba hpa
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,.append hrest ht⟩
  | release _ hr ih =>
    rcases ih hb hp with ⟨hba,hpa⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,hrest⟩
    · exact .inl ⟨hba.release hr,hpa⟩
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,.release hrest hr⟩

lemma schedule_suffix {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : Schedule A B m n q r) : r.chars <:+ q.chars :=
  linear_suffix (linearize (erase h))

end L4YAML.Tests.Guards.GrammarRenewalNative
