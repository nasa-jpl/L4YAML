module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedKeyExec

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedDispatch
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram L4YAML.Tests.Guards.GrammarLicensedKeyExec
open L4YAML.Tests.Guards.GrammarBlockKeySource L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarFloorInterior L4YAML.Tests.Guards.GrammarDocumentWindow
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarLicensedBodyCursor

lemma atom_suffix {A B : Warrant} {q r : SurfPos} (h : Atom A B q r) : r.chars <:+ q.chars := by
  cases h with
  | trivia hs _ => exact hs
  | release _ => exact List.suffix_refl _
  | ordinary ho => exact ordinary_suffix ho
  | keyPlain hg _ => exact snsPlainOneLine_suffix hg
  | nodePlain _ _ hg _ _ => exact snsPlainMultiLine_suffix hg
  | literal _ _ hg _ => exact sclLiteral_suffix hg
  | folded _ _ hg _ => exact sclFolded_suffix hg
  | dash hl _ | question hl _ | explicitColon hl _ | emptyColon hl _ => exact glit_suffix hl
  | implicitPair hk _ _ hl => exact (glit_suffix hl).trans (implicit_key_line hk).suffix

lemma linear_suffix {A B : Warrant} {q r : SurfPos} (h : Linear A B q r) : r.chars <:+ q.chars := by
  induction h with
  | nil => exact List.suffix_refl _
  | cons h1 _ ih => exact ih.trans (atom_suffix h1)

lemma key_suffix {q r : SurfPos} (h : KeyProgram q r) : r.chars <:+ q.chars := (key_program_line h).suffix

lemma skip_same_length (q : SurfPos) (h : (skipSep q).chars.length=q.chars.length) : skipSep q=q := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => rfl
  | cons c rest =>
    by_cases hw : c=' ' ∨ c='\t'
    · have hs := (skip_suffix false rest (col+1)).length_le
      change (skip false (c::rest) col).chars.length=(c::rest).length at h
      simp [skip,hw] at h; omega
    by_cases hb : c='\n' ∨ c='\r'
    · have hs := (skip_suffix false rest 0).length_le
      change (skip false (c::rest) col).chars.length=(c::rest).length at h
      simp [skip,hw,hb] at h; omega
    by_cases hc : c='#'
    · have hs := (skip_suffix true rest (col+1)).length_le
      change (skip false (c::rest) col).chars.length=(c::rest).length at h
      simp [skip,hw,hb,hc] at h; omega
    · simp [skipSep,skip,hw,hb,hc]

def InBody (i : String) (s : ScannerState) (b : SurfPos) : Prop :=
  skipSep (surf i s)=b ∨ (skipSep (surf i s)).chars.length<b.chars.length

lemma initial_body {i : String} {s : ScannerState} {b : SurfPos}
    (h : skipSep b=skipSep (surf i s)) : InBody i s b := by
  have hle := (skip_suffix false b.chars b.col).length_le
  change (skipSep b).chars.length≤b.chars.length at hle
  by_cases he : (skipSep b).chars.length=b.chars.length
  · exact .inl (h.symm.trans (skip_same_length b he))
  · right; rw [←h]; omega

lemma advance_body {i : String} {s t : ScannerState} {b : SurfPos}
    (path : ScanPrefix i s) (h : InBody i s b) (hs : scanNextToken s=.ok (some t)) :
    InBody i t b := by
  have hlt := (native_success_advance path hs).2
  rcases h with he|he
  · rw [he] at hlt; exact .inr hlt
  · exact .inr (by omega)

lemma body_free {i : String} {s p : ScannerState} {b e q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (hdoc : DocumentWindow i b e) (h : InBody i s b)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hq : q=skipSep (surf i s)) (hprogress : r.chars.length<q.chars.length)
    (hend : e.chars.length≤r.chars.length) : SForbiddenFree q r := by
  unfold InBody at h
  rw [←hq] at h
  rcases h with rfl|hlt
  · have hfree : SForbiddenFree q e := by obtain ⟨_,hd⟩ := hdoc.body; cases hd; assumption
    exact L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree.shorten hfree hend
  · have hip := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
    exact native_inside_free hdoc hip hc hlt hprogress hend

abbrev RootEnv (b : SurfPos) : Warrant := fun o => o=.root b

/-- The four actual body states: at a block boundary, inside a protected
    value collection, at a licensed implicit-key boundary, or inside a
    protected key collection with its original parked native origin. -/
inductive Cursor (i : String) (s : ScannerState) (b e : SurfPos) : Prop where
  | block {A q} : AtBoundary i s A q → Linear A (RootEnv b) q e → Cursor i s b e
  | flow {A r} : CollectionCut i s r → NativeEnv i s A → Linear A (RootEnv b) r e → Cursor i s b e
  | key {A key q colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → AtBoundary i s A q → KeyMode s key q →
      LineSpan key q → KeyProgram q colon → Linear (add A (.implicitValue key colon)) (RootEnv b) after e → Cursor i s b e
  | keyFlow {A key r colon after ev} : TImplicitKey key colon ev → colonAt colon=true →
      GLit ':' colon after → CollectionCut i s r → NativeEnv i s A → Parked s 0 key →
      LineSpan key r → KeyProgram r colon → Linear (add A (.implicitValue key colon)) (RootEnv b) after e → Cursor i s b e

structure BodyState (i : String) (s : ScannerState) (b e : SurfPos) : Prop where
  doc : DocumentWindow i b e
  pos : InBody i s b
  cursor : Cursor i s b e

/-- Only genuine source entry readiness and direct-colon effective-key
    readiness remain external to the executable proof, and only at the
    corresponding original productive source operations. -/
structure EntryPolicy : Prop where
  fresh : ∀ i s b e A key colon after ev, ScanPrefix i s → DocumentWindow i b e → InBody i s b →
    AtBoundary i s A key → TImplicitKey key colon ev → colonAt colon=true → GLit ':' colon after →
    Linear (add A (.implicitValue key colon)) (RootEnv b) after e → FreshAt s key
  direct : ∀ i s b e A q r p, ScanPrefix i s → DocumentWindow i b e → InBody i s b →
    AtBoundary i s A q → GLit ':' q r → colonAt q=true →
    scanNextToken_preprocess s=.ok (some (p,':')) → ScannerSurfCorr p q →
    ((Linear (add A (.explicitValue q)) (RootEnv b) r e) ∨ (Linear (add A (.emptyValue q)) (RootEnv b) r e)) →
      ((scanValueClearKey (adOf p)).simpleKey.possible=true →
        (scanValueClearKey (adOf p)).simpleKey.pos.col=(scanValueClearKey (adOf p)).col)

open L4YAML.Tests.Guards.GrammarOuterTrailing

lemma ordinary_cases {q r : SurfPos} (h : Ordinary q r) : SimpleOrdinary q r ∨ FlowOrdinary q r := by
  cases h with
  | tag h hs => exact .inl (.tag h hs)
  | anchor h => exact .inl (.anchor h)
  | alias h hs => exact .inl (.alias h hs)
  | singleQuote h hs ht => exact .inl (.singleQuote h hs ht)
  | doubleQuote h ht => exact .inl (.doubleQuote h ht)
  | flowSeq h h1 h2 h3 => exact .inr (.seq h h1 h2 h3)
  | flowMap h h1 h2 h3 => exact .inr (.map h h1 h2 h3)

lemma KeyProductive.source {q r : SurfPos} {A : Warrant} (h : KeyProductive q r) : Productive A A q r := by
  cases h with
  | ordinary ho _ _ => exact .ordinary ho
  | plain hg hf => exact .keyPlain hg hf

lemma key_start_stop {key colon : SurfPos} {ev : List Event} (h : TImplicitKey key colon ev) :
    skipSep key=key := skipSep_stop (nsP_sepStop ((key_head h).mono (fun _ _ => flowP_ns)))

lemma boundary_same_skip {i : String} {s : ScannerState} {A B : Warrant} {q r : SurfPos}
    (h : AtBoundary i s A q) (h' : AtBoundary i s B r) : skipSep q=skipSep r :=
  h.aligned.trans h'.aligned.symm


-- An inside-flow source state has strictly advanced within the document.
lemma advance_body_inside {i : String} {s t : ScannerState} {b : SurfPos}
    (path : ScanPrefix i s) (h : InBody i s b) (hs : scanNextToken s=.ok (some t)) :
    (skipSep (surf i t)).chars.length<b.chars.length := by
  have hlt := (native_success_advance path hs).2
  rcases h with he|he
  · rw [he] at hlt; exact hlt
  · omega




end L4YAML.Tests.Guards.GrammarLicensedBodyCursor
