module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutSchedule
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalNative

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge L4YAML.Proofs.FlowSync
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.GrammarLayoutSchedule L4YAML.Tests.Guards.GrammarEntryRenewal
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
namespace L4YAML.Tests.Guards.GrammarLayoutScheduleNative
/-- Every selected entry now proves its indentation start belongs to the original input. -/
def EntryOriginIn (i : String) (A : Warrant) (q : SurfPos) : Prop :=
  ∃ a, EntryOrigin A a q ∧ a.chars <:+ i.toList ∧ SourceEnv i A

inductive SProductive (i : String) : Warrant → Warrant → Option SurfPos → Option SurfPos → SurfPos → SurfPos → (floor : Nat := 0) → Prop where
  | ordinary {floor : Nat} {A m q r} : ValueOrdinary A q r → HashBoundary r → floor≤q.col → SProductive i A A m (some r) q r floor
  | nodePlain {floor : Nat} {A m o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → TopOrigin o q → floor≤q.col → SProductive i A A m (some r) q r floor
  | literal {floor : Nat} {A m o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → TopOrigin o q → floor≤q.col → SProductive i A A m none q r floor
  | folded {floor : Nat} {A m o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → TopOrigin o q → floor≤q.col → SProductive i A A m none q r floor
  | dash {floor : Nat} {A m q r} : EntryOriginIn i A q → Ready m q → GLit '-' q r → blankHead r.chars=true → floor≤q.col+1 →
      SProductive i A (add A (.sequence q)) m none q r floor
  | question {floor : Nat} {A m q r} : EntryOriginIn i A q → Ready m q → GLit '?' q r → BlockQuestionAt r → floor≤q.col →
      SProductive i A (add A (.explicitKey q)) m none q r floor
  | explicitColon {floor : Nat} {A m q r} : EntryOriginIn i A q → Ready m q → GLit ':' q r → colonAt q=true → NoTabAt r → ExplicitColonLink A q → floor≤q.col →
      SProductive i A (add A (.explicitValue q)) m none q r floor
  | implicitPair {floor : Nat} {A m key q r ev} : EntryOriginIn i A key → Ready m key → TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r → floor≤key.col →
      SProductive i A (add A (.implicitValue key q)) m none key r floor
  | emptyColon {floor : Nat} {A m q r} : EntryOriginIn i A q → Ready m q → GLit ':' q r → colonAt q=true → MapOrigin A q → floor≤q.col →
      SProductive i A (add A (.emptyValue q)) m none q r floor
lemma schedule_suffix {floor : Nat} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : Schedule A B m n q r floor) : r.chars <:+ q.chars :=
  linear_suffix (linearize (erase h))


lemma next_scheduled {floor : Nat} {i : String} {s : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : Schedule A B m n q r floor) (hb : AtBoundary i s A q) (hp : NativePhase i s m)
    (hsrc : q.chars <:+ i.toList) (henv : SourceEnv i A) :
    (AtBoundary i s B r ∧ NativePhase i s n ∧ SourceEnv i B) ∨
      ∃ C D k l a b, AtBoundary i s C a ∧ NativePhase i s k ∧
        SProductive i C D k l a b floor ∧ a.chars <:+ i.toList ∧ SourceEnv i C ∧ Schedule D B l n b r floor := by
  induction h with
  | nil => exact .inl ⟨hb,hp,henv⟩
  | trivia _ he => exact .inl ⟨hb.trivia he,hp,henv⟩
  | ordinary h hbnd hfloor => exact .inr ⟨_,_,_,_,_,_,hb,hp,.ordinary h hbnd hfloor,hsrc,henv,.nil⟩
  | nodePlain ha hc hg hcom hf htop hfloor => exact .inr ⟨_,_,_,_,_,_,hb,hp,.nodePlain ha hc hg hcom hf htop hfloor,hsrc,henv,.nil⟩
  | literal ha hc hg he htop hfloor => exact .inr ⟨_,_,_,_,_,_,hb,hp,.literal ha hc hg he htop hfloor,hsrc,henv,.nil⟩
  | folded ha hc hg he htop hfloor => exact .inr ⟨_,_,_,_,_,_,hb,hp,.folded ha hc hg he htop hfloor,hsrc,henv,.nil⟩
  | dash hor hr hl hblank hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.dash ⟨_,hor,hsrc,henv⟩ hr hl hblank hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | question hor hr hl hf hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.question ⟨_,hor,hsrc,henv⟩ hr hl hf hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | explicitColon hor hr hl hf htab hlink hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.explicitColon ⟨_,hor,hsrc,henv⟩ hr hl hf htab hlink hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | implicitPair hor hr hk hc hplan hl hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.implicitPair ⟨_,hor,hsrc,henv⟩ hr hk hc hplan hl hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | emptyColon hor hr hl hf hmap hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.emptyColon ⟨_,hor,hsrc,henv⟩ hr hl hf hmap hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | append hfirst ht ih1 ih2 =>
    rcases ih1 hb hp hsrc henv with ⟨hba,hpa,henva⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,hrest⟩
    · exact ih2 hba hpa ((schedule_suffix hfirst).trans hsrc) henva
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,.append hrest ht⟩
  | release _ hr ih =>
    rcases ih hb hp hsrc henv with ⟨hba,hpa,henva⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,hrest⟩
    · exact .inl ⟨hba.release hr,hpa,henva.release hr⟩
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,.release hrest hr⟩

/-- The source provenance of an actual explicit-value producer. This
is evidence, not a claim that the native classification was correct. -/
def ExplicitValueSource (i : String) (b x : SurfPos) : Prop :=
  ∃ docEnd u v A m r, DocumentWindow i b docEnd ∧ ScanPrefix i u ∧
    scanNextToken_preprocess u=.ok (some (v,':')) ∧ ScannerSurfCorr v x ∧
    AtBoundary i u A x ∧ NativePhase i u m ∧ Ready m x ∧ GLit ':' x r ∧
    SourceEnv i A ∧ ExplicitColonLink A x ∧ colonAt x=true ∧
    (∀ key, A (.explicitKey key) → key.chars.length≤b.chars.length) ∧
    docEnd.chars.length≤x.chars.length

/-- Root and property origins are never arbitrary splits of indentation. -/
def SourceAnchor (i : String) (q : SurfPos) : Prop :=
  q.col=0 ∨ q.chars=[] ∨ ∃ pre c, i.toList=pre++c::q.chars ∧ isWhiteSpaceBool c=false

/-- Source ownership stays inside its current document window. The only
extra history needed for local explicit-key replay is the source bound of
each still-licensed explicit question. -/
structure WindowEnv (i : String) (b : SurfPos) (A : Warrant) : Prop where
  source : SourceEnv i A
  keyBound : ∀ key, A (.explicitKey key) → key.chars.length≤b.chars.length
  valueSource : ∀ x, A (.explicitValue x) → ExplicitValueSource i b x
  rootAnchor : ∀ x, A (.root x) → SourceAnchor i x

lemma WindowEnv.root {i : String} {b : SurfPos} (h : b.chars<:+i.toList) (ha : SourceAnchor i b) :
    WindowEnv i b (fun o => o=.root b) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro o ho; subst o; exact h
  · intro key he; cases he
  · intro x he; cases he
  · intro x he; cases he; exact ha

lemma WindowEnv.add_nonkey {i : String} {b : SurfPos} {A : Warrant} {o : Owner}
    (h : WindowEnv i b A) (ho : OwnerInput i o)
    (hne : ∀ key, o≠.explicitKey key) (hnv : ∀ x, o≠.explicitValue x) (hnr : ∀ x, o≠.root x) : WindowEnv i b (add A o) := by
  refine ⟨h.source.add ho,?_,?_,?_⟩
  · intro key ha
    rcases ha with ha|he
    · exact h.keyBound key ha
    · exact (hne key he.symm).elim
  · intro x ha
    rcases ha with ha|he
    · exact h.valueSource x ha
    · exact (hnv x he.symm).elim

  · intro x ha
    rcases ha with ha|he
    · exact h.rootAnchor x ha
    · exact (hnr x he.symm).elim

lemma WindowEnv.add_key {i : String} {b key : SurfPos} {A : Warrant}
    (h : WindowEnv i b A) (ho : key.chars<:+i.toList)
    (hb : key.chars.length≤b.chars.length) : WindowEnv i b (add A (.explicitKey key)) := by
  refine ⟨h.source.add ho,?_,?_,?_⟩
  · intro k ha
    rcases ha with ha|he
    · exact h.keyBound k ha
    · obtain rfl := Owner.explicitKey.inj he; exact hb
  · intro x ha
    rcases ha with ha|he
    · exact h.valueSource x ha
    · cases he

  · intro x ha
    rcases ha with ha|he
    · exact h.rootAnchor x ha
    · cases he

lemma WindowEnv.add_value {i : String} {b x : SurfPos} {A : Warrant}
    (h : WindowEnv i b A) (ho : x.chars<:+i.toList)
    (hv : ExplicitValueSource i b x) : WindowEnv i b (add A (.explicitValue x)) := by
  refine ⟨h.source.add ho,?_,?_,?_⟩
  · intro k ha
    rcases ha with ha|he
    · exact h.keyBound k ha
    · cases he
  · intro y ha
    rcases ha with ha|he
    · exact h.valueSource y ha
    · obtain rfl := Owner.explicitValue.inj he; exact hv

  · intro x ha
    rcases ha with ha|he
    · exact h.rootAnchor x ha
    · cases he

lemma WindowEnv.release {i : String} {b : SurfPos} {A B : Warrant}
    (h : WindowEnv i b A) (ha : ∀ o, B o → A o) : WindowEnv i b B :=
  ⟨h.source.release ha,fun k hk => h.keyBound k (ha _ hk),fun x hx => h.valueSource x (ha _ hx),fun x hx => h.rootAnchor x (ha _ hx)⟩

lemma next_scheduled_window {base : SurfPos} {floor : Nat} {i : String} {s : ScannerState} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : Schedule A B m n q r floor) (hb : AtBoundary i s A q) (hp : NativePhase i s m)
    (hsrc : q.chars <:+ i.toList) (henv : WindowEnv i base A) :
    (AtBoundary i s B r ∧ NativePhase i s n ∧ WindowEnv i base B) ∨
      ∃ C D k l a b, AtBoundary i s C a ∧ NativePhase i s k ∧
        SProductive i C D k l a b floor ∧ a.chars <:+ i.toList ∧ WindowEnv i base C ∧ Schedule D B l n b r floor := by
  induction h with
  | nil => exact .inl ⟨hb,hp,henv⟩
  | trivia _ he => exact .inl ⟨hb.trivia he,hp,henv⟩
  | ordinary h hbnd hfloor => exact .inr ⟨_,_,_,_,_,_,hb,hp,.ordinary h hbnd hfloor,hsrc,henv,.nil⟩
  | nodePlain ha hc hg hcom hf htop hfloor => exact .inr ⟨_,_,_,_,_,_,hb,hp,.nodePlain ha hc hg hcom hf htop hfloor,hsrc,henv,.nil⟩
  | literal ha hc hg he htop hfloor => exact .inr ⟨_,_,_,_,_,_,hb,hp,.literal ha hc hg he htop hfloor,hsrc,henv,.nil⟩
  | folded ha hc hg he htop hfloor => exact .inr ⟨_,_,_,_,_,_,hb,hp,.folded ha hc hg he htop hfloor,hsrc,henv,.nil⟩
  | dash hor hr hl hblank hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.dash ⟨_,hor,hsrc,henv.source⟩ hr hl hblank hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | question hor hr hl hf hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.question ⟨_,hor,hsrc,henv.source⟩ hr hl hf hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | explicitColon hor hr hl hf htab hlink hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.explicitColon ⟨_,hor,hsrc,henv.source⟩ hr hl hf htab hlink hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | implicitPair hor hr hk hc hplan hl hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.implicitPair ⟨_,hor,hsrc,henv.source⟩ hr hk hc hplan hl hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | emptyColon hor hr hl hf hmap hfloor => exact .inr ⟨_,_,_,_,_,_,hb.trivia hor.skip,hp,.emptyColon ⟨_,hor,hsrc,henv.source⟩ hr hl hf hmap hfloor,hor.suffix.trans hsrc,henv,.nil⟩
  | append hfirst ht ih1 ih2 =>
    rcases ih1 hb hp hsrc henv with ⟨hba,hpa,henva⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,hrest⟩
    · exact ih2 hba hpa ((schedule_suffix hfirst).trans hsrc) henva
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,.append hrest ht⟩
  | release _ hr ih =>
    rcases ih hb hp hsrc henv with ⟨hba,hpa,henva⟩|⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,hrest⟩
    · exact .inl ⟨hba.release hr,hpa,henva.release hr⟩
    · exact .inr ⟨C,D,k,l,a,b,hba,hpa,hprod,haSub,haEnv,.release hrest hr⟩

lemma SProductive.source {floor : Nat} {i : String} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : SProductive i A B m n q r floor) : Productive A B q r := by
  cases h with
  | ordinary h _ _ => exact .ordinary h.source
  | nodePlain ha hcu h hc hf _ _ => exact .nodePlain ha hcu h hc hf
  | literal ha hcu h he _ _ => exact .literal ha hcu h he
  | folded ha hcu h he _ _ => exact .folded ha hcu h he
  | dash _ _ h hb _ => exact .dash h hb
  | question _ _ h hb _ => exact .question h hb
  | explicitColon _ _ h hb _ _ _ => exact .explicitColon h hb
  | emptyColon _ _ h hb _ _ => exact .emptyColon h hb
  | implicitPair _ _ hk hc hp hl _ => exact .implicitPair hk hc hp hl


lemma SProductive.suffix {floor : Nat} {i : String} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos}
    (h : SProductive i A B m n q r floor) : r.chars <:+ q.chars := by
  cases h with
  | ordinary h _ _ => exact ordinary_suffix h.source
  | nodePlain _ _ hg _ _ _ _ => exact snsPlainMultiLine_suffix hg
  | literal _ _ hg _ _ _ => exact sclLiteral_suffix hg
  | folded _ _ hg _ _ _ => exact sclFolded_suffix hg
  | dash _ _ hl _ _ | question _ _ hl _ _ | explicitColon _ _ hl _ _ _ _ | emptyColon _ _ hl _ _ _ => exact glit_suffix hl
  | implicitPair _ _ hk _ _ hl _ => exact (glit_suffix hl).trans (implicit_key_line hk).suffix

end L4YAML.Tests.Guards.GrammarLayoutScheduleNative
