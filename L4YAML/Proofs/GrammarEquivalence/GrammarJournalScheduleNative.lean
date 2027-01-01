module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutScheduleNative
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalSchedule
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalNative

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarLayoutSchedule (Ready TopOrigin MapOrigin ExplicitColonLink)
open L4YAML.Tests.Guards.GrammarJournalSchedule L4YAML.Tests.Guards.GrammarEntryRenewal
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
open L4YAML.Tests.Guards.GrammarRenewalNative (NativePhase)
open L4YAML.Tests.Guards.HashBoundarySource L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarLayoutScheduleNative (EntryOriginIn WindowEnv)
namespace L4YAML.Tests.Guards.GrammarJournalScheduleNative
inductive SProductive (i : String) : Warrant → Warrant → Option SurfPos → Option SurfPos → SurfPos → SurfPos → List Event → (floor : Nat := 0) → Prop where
  | ordinary {floor : Nat} {A m q r ev} : ValueOrdinary A q r ev → HashBoundary r → floor≤q.col → SProductive i A A m (some r) q r ev floor
  | nodePlain {floor : Nat} {A m o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → TopOrigin o q → floor≤q.col → SProductive i A A m (some r) q r [] floor
  | literal {floor : Nat} {A m o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → TopOrigin o q → floor≤q.col → SProductive i A A m none q r [] floor
  | folded {floor : Nat} {A m o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → TopOrigin o q → floor≤q.col → SProductive i A A m none q r [] floor
  | dash {floor : Nat} {A m q r} : EntryOriginIn i A q → Ready m q → GLit '-' q r → blankHead r.chars=true → floor≤q.col+1 →
      SProductive i A (add A (.sequence q)) m none q r [] floor
  | question {floor : Nat} {A m q r} : EntryOriginIn i A q → Ready m q → GLit '?' q r → BlockQuestionAt r → floor≤q.col →
      SProductive i A (add A (.explicitKey q)) m none q r [] floor
  | explicitColon {floor : Nat} {A m q r} : EntryOriginIn i A q → Ready m q → GLit ':' q r → colonAt q=true → NoTabAt r → ExplicitColonLink A q → floor≤q.col →
      SProductive i A (add A (.explicitValue q)) m none q r [] floor
  | implicitPair {floor : Nat} {A m key q r ev} : EntryOriginIn i A key → Ready m key → TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r → floor≤key.col →
      SProductive i A (add A (.implicitValue key q)) m none key r ev floor
  | emptyColon {floor : Nat} {A m q r} : EntryOriginIn i A q → Ready m q → GLit ':' q r → colonAt q=true → MapOrigin A q → floor≤q.col →
      SProductive i A (add A (.emptyValue q)) m none q r [] floor
lemma schedule_suffix {floor : Nat} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} {ev : List Event}
    (h : Schedule A B m n q r ev floor) : r.chars <:+ q.chars :=
  GrammarLayoutScheduleNative.schedule_suffix (erase h)


lemma next_scheduled_window {base : SurfPos} {floor : Nat} {i : String} {s : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} {ev : List Event}
    (h : Schedule A B m n q r ev floor) (hb : AtBoundary i s A q) (hp : NativePhase i s m)
    (hsrc : q.chars <:+ i.toList) (henv : WindowEnv i base A) :
    (AtBoundary i s B r ∧ NativePhase i s n ∧ WindowEnv i base B ∧ ev=[]) ∨
      ∃ C D k l a b now later, AtBoundary i s C a ∧ NativePhase i s k ∧
        ev=now++later ∧ SProductive i C D k l a b now floor ∧ a.chars <:+ i.toList ∧ WindowEnv i base C ∧ Schedule D B l n b r later floor := by
  induction h with
  | nil => exact .inl ⟨hb,hp,henv,rfl⟩
  | trivia _ he => exact .inl ⟨hb.trivia he,hp,henv,rfl⟩
  | ordinary h hbnd hfloor => exact .inr ⟨_,_,_,_,_,_,_,[],hb,hp,by simp,.ordinary h hbnd hfloor,hsrc,henv,.nil⟩
  | nodePlain ha hc hg hcom hf htop hfloor => exact .inr ⟨_,_,_,_,_,_,_,[],hb,hp,by simp,.nodePlain ha hc hg hcom hf htop hfloor,hsrc,henv,.nil⟩
  | literal ha hc hg he htop hfloor => exact .inr ⟨_,_,_,_,_,_,_,[],hb,hp,by simp,.literal ha hc hg he htop hfloor,hsrc,henv,.nil⟩
  | folded ha hc hg he htop hfloor => exact .inr ⟨_,_,_,_,_,_,_,[],hb,hp,by simp,.folded ha hc hg he htop hfloor,hsrc,henv,.nil⟩
  | dash hor hr hl hblank hfloor => exact .inr ⟨_,_,_,_,_,_,_,[],hb.trivia hor.skip,hp,by simp,.dash ⟨_,hor,hsrc,henv.source⟩ hr hl hblank hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | question hor hr hl hf hfloor => exact .inr ⟨_,_,_,_,_,_,_,[],hb.trivia hor.skip,hp,by simp,.question ⟨_,hor,hsrc,henv.source⟩ hr hl hf hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | explicitColon hor hr hl hf htab hlink hfloor => exact .inr ⟨_,_,_,_,_,_,_,[],hb.trivia hor.skip,hp,by simp,.explicitColon ⟨_,hor,hsrc,henv.source⟩ hr hl hf htab hlink hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | implicitPair hor hr hk hc hplan hl hfloor => exact .inr ⟨_,_,_,_,_,_,_,[],hb.trivia hor.skip,hp,by simp,.implicitPair ⟨_,hor,hsrc,henv.source⟩ hr hk hc hplan hl hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | emptyColon hor hr hl hf hmap hfloor => exact .inr ⟨_,_,_,_,_,_,_,[],hb.trivia hor.skip,hp,by simp,.emptyColon ⟨_,hor,hsrc,henv.source⟩ hr hl hf hmap hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | append hfirst ht ih1 ih2 =>
    rcases ih1 hb hp hsrc henv with ⟨hba,hpa,henva,rfl⟩|⟨C,D,k,l,a,b,now,later,hba,hpa,hev,hprod,haSub,haEnv,hrest⟩
    · exact ih2 hba hpa ((schedule_suffix hfirst).trans hsrc) henva
    · exact .inr ⟨C,D,k,l,a,b,now,_,hba,hpa,by rw [hev,List.append_assoc],hprod,haSub,haEnv,.append hrest ht⟩
  | release _ hr ih =>
    rcases ih hb hp hsrc henv with ⟨hba,hpa,henva,hev⟩|⟨C,D,k,l,a,b,now,later,hba,hpa,hev,hprod,haSub,haEnv,hrest⟩
    · exact .inl ⟨hba.release hr,hpa,henva.release hr,hev⟩
    · exact .inr ⟨C,D,k,l,a,b,now,later,hba,hpa,hev,hprod,haSub,haEnv,.release hrest hr⟩

lemma SProductive.source {floor : Nat} {i : String} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} {ev : List Event}
    (h : SProductive i A B m n q r ev floor) : Productive A B q r := by
  cases h with
  | ordinary h _ _ => exact .ordinary h.erase.source
  | nodePlain ha hcu h hc hf _ _ => exact .nodePlain ha hcu h hc hf
  | literal ha hcu h he _ _ => exact .literal ha hcu h he
  | folded ha hcu h he _ _ => exact .folded ha hcu h he
  | dash _ _ h hb _ => exact .dash h hb
  | question _ _ h hb _ => exact .question h hb
  | explicitColon _ _ h hb _ _ _ => exact .explicitColon h hb
  | emptyColon _ _ h hb _ _ => exact .emptyColon h hb
  | implicitPair _ _ hk hc hp hl _ => exact .implicitPair hk hc hp hl


lemma SProductive.suffix {floor : Nat} {i : String} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} {ev : List Event}
    (h : SProductive i A B m n q r ev floor) : r.chars <:+ q.chars := by
  cases h with
  | ordinary h _ _ => exact ordinary_suffix h.erase.source
  | nodePlain _ _ hg _ _ _ _ => exact snsPlainMultiLine_suffix hg
  | literal _ _ hg _ _ _ => exact sclLiteral_suffix hg
  | folded _ _ hg _ _ _ => exact sclFolded_suffix hg
  | dash _ _ hl _ _ | question _ _ hl _ _ | explicitColon _ _ hl _ _ _ _ | emptyColon _ _ hl _ _ _ => exact glit_suffix hl
  | implicitPair _ _ hk _ _ hl _ => exact (glit_suffix hl).trans (implicit_key_line hk).suffix

end L4YAML.Tests.Guards.GrammarJournalScheduleNative
