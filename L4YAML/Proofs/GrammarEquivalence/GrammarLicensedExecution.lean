module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockKeySource

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarBlockPlainReplay L4YAML.Tests.Guards.GrammarBlockPlainSource
open L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerLicense
open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarBlockCustody (Segment)
open L4YAML.Tests.Guards.GrammarBlockPlainOwnedReplay
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarBlockScalarSuccess
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarLicensedExecution

/-- One original source operation and its exact permission transition.
Releases and trivia do not run a native token step. -/
inductive Atom : Warrant → Warrant → SurfPos → SurfPos → Prop where
  | trivia {A q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Atom A A q r
  | release {A B q} : (∀ o, B o → A o) → Atom A B q q
  | ordinary {A q r} : Ordinary q r → Atom A A q r
  | keyPlain {A q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → Atom A A q r
  | nodePlain {A o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → Atom A A q r
  | literal {A o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → Atom A A q r
  | folded {A o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → Atom A A q r
  | dash {A q r} : GLit '-' q r → blankHead r.chars=true → Atom A (add A (.sequence q)) q r
  | question {A q r} : GLit '?' q r → BlockQuestionAt r → Atom A (add A (.explicitKey q)) q r
  | explicitColon {A q r} : GLit ':' q r → colonAt q=true → Atom A (add A (.explicitValue q)) q r
  | implicitPair {A key q r ev} : TImplicitKey key q ev → colonAt q=true →
      LocalPlan A key q → GLit ':' q r → Atom A (add A (.implicitValue key q)) key r
  | emptyColon {A q r} : GLit ':' q r → colonAt q=true → Atom A (add A (.emptyValue q)) q r

inductive Linear : Warrant → Warrant → SurfPos → SurfPos → Prop where
  | nil {A q} : Linear A A q q
  | cons {A B C q r f} : Atom A B q r → Linear B C r f → Linear A C q f

lemma Linear.append {A B C : Warrant} {q r f : SurfPos} (h : Linear A B q r) (h' : Linear B C r f) :
    Linear A C q f := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 (ih h')

lemma linearize {A B : Warrant} {q r : SurfPos} (h : Licensed A B q r) : Linear A B q r := by
  induction h with
  | nil => exact .nil
  | trivia h1 h2 => exact .cons (.trivia h1 h2) .nil
  | ordinary h => exact .cons (.ordinary h) .nil
  | keyPlain h hf => exact .cons (.keyPlain h hf) .nil
  | nodePlain ha hc h hs hf => exact .cons (.nodePlain ha hc h hs hf) .nil
  | literal ha hc h hstop => exact .cons (.literal ha hc h hstop) .nil
  | folded ha hc h hstop => exact .cons (.folded ha hc h hstop) .nil
  | dash h hb => exact .cons (.dash h hb) .nil
  | question h hb => exact .cons (.question h hb) .nil
  | explicitColon h hb => exact .cons (.explicitColon h hb) .nil
  | implicitPair h hb hplan hl _ => exact .cons (.implicitPair h hb hplan hl) .nil
  | emptyColon h hb => exact .cons (.emptyColon h hb) .nil
  | append _ _ ih ih' => exact ih.append ih'
  | release _ h ih => exact ih.append (.cons (.release h) .nil)

/-- Actual past producer receipts inhabit the source license environment.
A later successful native step cannot erase the historical producer. -/
def NativeEnv (i : String) (s : ScannerState) (A : Warrant) : Prop :=
  ∀ o, A o → NativeWarrant i s o

structure AtBoundary (i : String) (s : ScannerState) (A : Warrant) (q : SurfPos) : Prop where
  env : NativeEnv i s A
  aligned : skipSep q=skipSep (surf i s)
  depth : s.flowLevel=0

lemma NativeEnv.forward {i : String} {s t : ScannerState} {A : Warrant}
    (h : NativeEnv i s A) (hs : scanNextToken s=.ok (some t)) : NativeEnv i t A :=
  fun o ho => warrant_forward (h o ho) (.cons hs (.nil _))
lemma NativeEnv.release {i : String} {s : ScannerState} {A B : Warrant}
    (h : NativeEnv i s A) (hl : ∀ o, B o → A o) : NativeEnv i s B :=
  fun o ho => h o (hl o ho)
lemma NativeEnv.grant {i : String} {s : ScannerState} {A : Warrant} {o : Owner}
    (h : NativeEnv i s A) (hw : NativeWarrant i s o) : NativeEnv i s (add A o) := by
  intro k hk
  rcases hk with hk|rfl
  · exact h k hk
  · exact hw

lemma AtBoundary.trivia {i : String} {s : ScannerState} {A : Warrant} {q r : SurfPos}
    (h : AtBoundary i s A q) (he : skipSep q=skipSep r) : AtBoundary i s A r :=
  ⟨h.env,he.symm.trans h.aligned,h.depth⟩
lemma AtBoundary.release {i : String} {s : ScannerState} {A B : Warrant} {q : SurfPos}
    (h : AtBoundary i s A q) (he : ∀ o, B o → A o) : AtBoundary i s B q :=
  ⟨h.env.release he,h.aligned,h.depth⟩
lemma AtBoundary.advance {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    (h : AtBoundary i s A q) (hs : scanNextToken s=.ok (some t))
    (he : skipSep (surf i t)=skipSep r) (hz : t.flowLevel=0) : AtBoundary i t A r :=
  ⟨h.env.forward hs,he.symm,hz⟩

/-- Leading zero-token source operations may be removed without consuming
or fabricating any native input. -/
inductive Productive : Warrant → Warrant → SurfPos → SurfPos → Prop where
  | ordinary {A q r} : Ordinary q r → Productive A A q r
  | keyPlain {A q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → Productive A A q r
  | nodePlain {A o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → Productive A A q r
  | literal {A o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → Productive A A q r
  | folded {A o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → Productive A A q r
  | dash {A q r} : GLit '-' q r → blankHead r.chars=true → Productive A (add A (.sequence q)) q r
  | question {A q r} : GLit '?' q r → BlockQuestionAt r → Productive A (add A (.explicitKey q)) q r
  | explicitColon {A q r} : GLit ':' q r → colonAt q=true → Productive A (add A (.explicitValue q)) q r
  | implicitPair {A key q r ev} : TImplicitKey key q ev → colonAt q=true →
      LocalPlan A key q → GLit ':' q r → Productive A (add A (.implicitValue key q)) key r
  | emptyColon {A q r} : GLit ':' q r → colonAt q=true → Productive A (add A (.emptyValue q)) q r



/-- A whole original block plain-node atom runs at its source boundary,
using precisely the license emitted by its source producer. -/
lemma run_plain_atom {i : String} {s p t : ScannerState} {A : Warrant}
    {o : Owner} {q r e : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (ha : A o)
    (hc : Custody o q) (hg : SNsPlainMultiLine o.floor .flowOut q r)
    (hcomment : SSLComments r e) (hfollow : OwnerFollow o.floor e)
    (hcorr : ScannerSurfCorr p q) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hf : SForbiddenFree q r)
    (hd : scanPlainScalar (adOf p)=.ok t) : AtBoundary i t A r := by
  obtain ⟨he,hz⟩ := plain_endpoint_from_warrant path (h.env o ha) hc h.aligned hcorr hp hs hg hcomment hfollow hf hd
  exact h.advance hs he hz

lemma run_scalar_atom {i : String} {s p t : ScannerState} {A : Warrant}
    {o : Owner} {q r : SurfPos} {c : Char} {P : SurfPos → SurfPos → Prop}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (ha : A o)
    (hc : Custody o q) (hsrc : BlockScalarEnd P o.floor q r)
    (hcorr : ScannerSurfCorr p q) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hchar : ScalarHeader c)
    (hd : scanNextToken_dispatchContent (adOf p) c=.ok t) : AtBoundary i t A r := by
  obtain ⟨he,hz⟩ := scalar_endpoint_from_warrant path (h.env o ha) hc h.aligned hcorr hp hs hchar hsrc hd
  exact h.advance hs he hz

/-- The direct colon is governed by the effective saved key AFTER the
scanner's explicit-key clearance. A stale key from the previous explicit
node must not be mistaken for an implicit mapping's live producer. -/
lemma effective_direct_floor {s t : ScannerState}
    (hd : scanValue s=.ok t) (hf : s.inFlow=false)
    (hready : (scanValueClearKey s).simpleKey.possible=true →
      (scanValueClearKey s).simpleKey.pos.col=(scanValueClearKey s).col)
    (hfloor : s.currentIndent≤(s.col:Int)) : t.currentIndent=(s.col:Int) := by
  obtain ⟨hcol,hind,hflow,_,_,_,_⟩ := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields s
  have hcleared : (scanValueClearKey s).currentIndent=s.currentIndent :=
    L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq hind
  have hfloor' : (scanValueClearKey s).currentIndent≤((scanValueClearKey s).col:Int) := by rwa [hcleared,hcol]
  have hupper := L4YAML.Proofs.IndentStackCover.scanValuePrepare_top_le hready hfloor'
  unfold scanValue at hd
  simp only [bind,Except.bind] at hd
  split at hd
  · simp at hd
  rename_i hv
  split at hd
  · simp at hd
  split at hd
  · simp at hd
  simp only [Except.ok.injEq] at hd
  subst hd
  have hlower := L4YAML.Proofs.PreprocessIndentStable.scanValuePrepare_col_le
    (s:=scanValueClearKey s) (by rw [hflow]; exact hf) hready hv
  rw [hcol] at hupper hlower
  change (((scanValuePrepare (scanValueClearKey s)).emit .value).advance).currentIndent=(s.col:Int)
  rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq
    (by simp [L4YAML.Proofs.ScannerLoopInvariant.advance_indents,ScannerState.emit] :
      (((scanValuePrepare (scanValueClearKey s)).emit .value).advance).indents=
        (scanValuePrepare (scanValueClearKey s)).indents)]
  omega

lemma effective_direct_ready {s : ScannerState}
    (hf : s.inFlow=false)
    (hr : s.simpleKey.possible=true → s.simpleKey.pos.col=s.col ∨
      ∃ line, s.explicitKeyLine=some line ∧ s.simpleKey.pos.line=line ∧ s.line≠line) :
    (scanValueClearKey s).simpleKey.possible=true →
      (scanValueClearKey s).simpleKey.pos.col=(scanValueClearKey s).col := by
  intro hp
  obtain ⟨hcol,_,_,_,_,_,_⟩ := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields s
  rcases L4YAML.Proofs.IndentStackCover.scanValueClearKey_id_or_clear s with he|he
  · rw [he] at hp ⊢
    rcases hr hp with hfresh | ⟨line,heline,hline,hnew⟩
    · exact hfresh
    · have hc : (scanValueClearKey s).simpleKey.possible=false := by
        unfold scanValueClearKey
        rw [heline]
        simp only [hp,hline,hf,hnew,beq_self_eq_true, Bool.true_and, Bool.not_false]
        split <;> simp_all
      rw [he,hp] at hc; cases hc
  · rw [he] at hp; cases hp

lemma AtBoundary.advance_grant {i : String} {s t : ScannerState} {A : Warrant} {o : Owner}
    {q r : SurfPos} (h : AtBoundary i s A q) (hs : scanNextToken s=.ok (some t))
    (he : skipSep (surf i t)=skipSep r) (hz : t.flowLevel=0)
    (hw : NativeWarrant i t o) : AtBoundary i t (add A o) r :=
  ⟨(h.env.forward hs).grant hw,he.symm,hz⟩

lemma run_dash_atom {i : String} {s p t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hp : scanNextToken_preprocess s=.ok (some (p,'-'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hl : GLit '-' q r) (hd : scanBlockEntry (adOf p)=.ok t) :
    AtBoundary i t (add A (.sequence q)) r := by
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,h.depth]
  have hgrant := sequence_grant path hp hs hc hz hl hd
  have hc' := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hc
  have hpk : (adOf p).peek?=some '-' := by rw [adOf_peek]; exact preprocess_peek_eq s p '-' hp
  obtain ⟨rr,hl',hr⟩ := L4YAML.Proofs.StructureProduction.scanBlockEntry_prod _ _ hc' hpk _ hd
  have he := glit_det hl' hl
  subst rr
  exact h.advance_grant hs (by rw [surf_of_corr (prefix_input (.step path hs)) hr])
    (by rw [scanBlockEntry_preserves_flowLevel _ _ hd,adOf_flowLevel,hz]) hgrant

lemma run_question_atom {i : String} {s p t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hp : scanNextToken_preprocess s=.ok (some (p,'?'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hl : GLit '?' q r) (hd : scanKey (adOf p)=.ok t) :
    AtBoundary i t (add A (.explicitKey q)) r := by
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,h.depth]
  have hgrant := question_grant path hp hs hc hz hl hd
  have hc' := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hc
  have hpk : (adOf p).peek?=some '?' := by rw [adOf_peek]; exact preprocess_peek_eq s p '?' hp
  obtain ⟨rr,hl',hr⟩ := L4YAML.Proofs.StructureProduction.scanKey_prod _ _ hc' hpk _ hd
  have he := glit_det hl' hl
  subst rr
  exact h.advance_grant hs (by rw [surf_of_corr (prefix_input (.step path hs)) hr])
    (by rw [scanKey_preserves_flowLevel _ _ hd,adOf_flowLevel,hz]) hgrant

lemma run_colon_granted {i : String} {s p t : ScannerState} {A : Warrant} {o : Owner} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hl : GLit ':' q r) (hd : scanValue (adOf p)=.ok t)
    (hw : NativeWarrant i t o) : AtBoundary i t (add A o) r := by
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,h.depth]
  have hc' := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hc
  have hpk : (adOf p).peek?=some ':' := by rw [adOf_peek]; exact preprocess_peek_eq s p ':' hp
  obtain ⟨rr,hl',hr⟩ := L4YAML.Proofs.StructureProduction.scanValue_prod _ _ hc' hpk _ hd
  have he := glit_det hl' hl
  subst rr
  exact h.advance_grant hs (by rw [surf_of_corr (prefix_input (.step path hs)) hr])
    (by rw [scanValue_preserves_flowLevel _ _ hd,adOf_flowLevel,hz]) hw

lemma run_effective_direct_colon {i : String} {s p t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hl : GLit ':' q r) (hd : scanValue (adOf p)=.ok t)
    (hready : (scanValueClearKey (adOf p)).simpleKey.possible=true →
      (scanValueClearKey (adOf p)).simpleKey.pos.col=(scanValueClearKey (adOf p)).col) :
    AtBoundary i t (add A (.explicitValue q)) r ∧ AtBoundary i t (add A (.emptyValue q)) r := by
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,h.depth]
  have hf : p.inFlow=false := by simp [ScannerState.inFlow,hz]
  have hf' : (adOf p).inFlow=false := by unfold adOf; split <;> exact hf
  have htop := effective_direct_floor hd hf' hready (prepared_floor path hp hf)
  rw [adOf_preserves_col,←hc.col_eq] at htop
  have hfloor := native_floor_eq htop
  exact ⟨run_colon_granted path h hp hs hc hl hd
      (colon_grant path hp hs hc hz hl hd (.explicitValue hl) hfloor),
    run_colon_granted path h hp hs hc hl hd
      (colon_grant path hp hs hc hz hl hd (.emptyValue hl) hfloor)⟩

lemma run_original_implicit_colon {i : String} {s p t : ScannerState} {A : Warrant}
    {key q r : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hp : scanNextToken_preprocess s=.ok (some (p,':'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hl : GLit ':' q r) (hd : scanValue (adOf p)=.ok t)
    (ho : Active p key) (hkey : TImplicitKey key q ev) :
    AtBoundary i t (add A (.implicitValue key q)) r := by
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,h.depth]
  exact run_colon_granted path h hp hs hc hl hd
    (original_implicit_colon_grant path hp hs hc hz hl hd ho hkey)

lemma run_key_plain_atom {i : String} {s p t : ScannerState} {A : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (hg : SNsPlainOneLine .blockKey q r) (hf : KeyFollow r)
    (hfree : SForbiddenFree q r) (hd : scanPlainScalar (adOf p)=.ok t) :
    AtBoundary i t A r := by
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,h.depth]
  have hadz : (adOf p).flowLevel=0 := by rw [adOf_flowLevel,hz]
  have hflow : (adOf p).inFlow=false := by simp [ScannerState.inFlow,hadz]
  have hc' := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hc
  obtain ⟨land,hw,hcorr⟩ := exact_plain_endpoint hflow hc' hfree (plain_one_strict hg) hd (.key hg hf)
  exact h.advance hs (by rw [surf_of_corr (prefix_input (.step path hs)) hcorr]; exact (gstar_sswhite_skip hw).symm)
    (by rw [scanPlainScalar_preserves_flowLevel _ _ hd,hadz])

open L4YAML.CharPredicates
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)

inductive LinearDocumentPiece : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → LinearDocumentPiece q r
  | directive {q r} : SLDirective q r → LinearDocumentPiece q r
  | start {q r} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → LinearDocumentPiece q r
  | finish {q r} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → LinearDocumentPiece q r
  | body {q r ev} : TLBareDocument q r ev → DocFollow (skipSep r) →
      Linear (fun o => o=.root q) (fun o => o=.root q) q r → LinearDocumentPiece q r



lemma plain_first_sepStop {c : YamlContext} {q r : SurfPos} (h : SNsPlainFirst c q r) :
    SepStop q := by
  cases h with
  | nonIndicator ch rest col hsafe hind =>
    apply nsP_sepStop
    exact ⟨ch,rest,col,rfl,plainSafe_nsChar hsafe,fun he => by subst ch; exact hind (by decide)⟩
  | dashSafe | colonSafe | questionSafe => simp [SepStop]

lemma plain_one_sepStop {c : YamlContext} {q r : SurfPos} (h : SNsPlainOneLine c q r) :
    SepStop q := by
  cases h with | mk _ _ hf _ => exact plain_first_sepStop hf

lemma plain_multi_sepStop {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SNsPlainMultiLine n c q r) : SepStop q := by
  cases h with | mk _ _ hf _ => exact plain_one_sepStop hf

lemma lit_sepStop {c : Char} {q r : SurfPos} (h : GLit c q r)
    (hn : ¬(c=' ' ∨ c='\t') ∧ ¬(c='\n' ∨ c='\r') ∧ c≠'#') : SepStop q := by
  cases h; exact hn

lemma ordinary_sepStop {q r : SurfPos} (h : Ordinary q r) : SepStop q := by
  cases h with
  | tag ht _ => obtain ⟨_,_,rfl⟩ := tag_head ht; simp [SepStop]
  | anchor ha => cases ha; simp [SepStop]
  | alias ha _ => cases ha; simp [SepStop]
  | singleQuote h _ _ => cases h; exact lit_sepStop (by assumption : GLit '\'' _ _) (by decide)
  | doubleQuote h _ => cases h; exact lit_sepStop (by assumption : GLit '"' _ _) (by decide)
  | flowSeq h _ _ _ => cases h <;> exact lit_sepStop (by assumption : GLit '[' _ _) (by decide)
  | flowMap h _ _ _ => cases h <;> exact lit_sepStop (by assumption : GLit '{' _ _) (by decide)

lemma productive_sepStop {A B : Warrant} {q r : SurfPos} (h : Productive A B q r) : SepStop q := by
  cases h with
  | ordinary h => exact ordinary_sepStop h
  | keyPlain h _ => exact plain_one_sepStop h
  | nodePlain _ _ h _ _ => exact plain_multi_sepStop h
  | literal _ _ h _ => cases h; simp [SepStop]
  | folded _ _ h _ => cases h; simp [SepStop]
  | dash h _ => exact lit_sepStop h (by decide)
  | question h _ => exact lit_sepStop h (by decide)
  | explicitColon h _ | emptyColon h _ => exact lit_sepStop h (by decide)
  | implicitPair h _ _ _ => exact nsP_sepStop ((key_head h).mono (fun _ _ => flowP_ns))

/-- The next productive source atom is at the actual prepared native
landing. Separator skipping cannot silently select a different producer. -/
lemma productive_native_landing {i : String} {s t : ScannerState} {A B : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (ha : Productive A B q r)
    (hs : scanNextToken s=.ok (some t)) :
    ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧ ScannerSurfCorr p q ∧ q.chars.head?=some c :=
  prepared_boundary path hs h.aligned (skipSep_stop (productive_sepStop ha))

end L4YAML.Tests.Guards.GrammarLicensedExecution
