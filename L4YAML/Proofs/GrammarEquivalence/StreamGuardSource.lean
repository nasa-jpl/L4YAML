module
public import L4YAML.Proofs.GrammarEquivalence.StreamPlainFloor
public import L4YAML.Proofs.GrammarEquivalence.StreamFusion
public import L4YAML.Proofs.GrammarEquivalence.StreamIndicators
public import L4YAML.Proofs.GrammarEquivalence.StreamTag
public import L4YAML.Proofs.Production.Acceptance.Properties
public import L4YAML.Proofs.GrammarEquivalence.GrammarStreamClosure
public import L4YAML.Proofs.GrammarEquivalence.StreamGuardWalk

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
open L4YAML.Tests.Guards.GrammarLicensedBodyCursor L4YAML.Tests.Guards.GrammarEntryMeasure
open L4YAML.Tests.Guards.GrammarBlockCustody (Segment)
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarRoute L4YAML.Tests.Guards.GrammarStreamClosure
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarFloorUntil
open L4YAML.Tests.Guards.GrammarFlowSuccessfulPart L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarRoleFlowSeek (FlowChar)
open L4YAML.Tests.Guards.GrammarBracketReplay
open L4YAML.Tests.Guards.GrammarOwnedFlowSeek (seek)
open L4YAML.Tests.Guards.GrammarSuccessPropertyUntil L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.StreamGuardWalk (Guard)
namespace L4YAML.Tests.Guards.StreamGuardSource

def BlockHead (c : Char) : Prop := c≠']' ∧ c≠'}' ∧ c≠','

lemma plain_head {n : Nat} {ctx : YamlContext} {q r : SurfPos} {c : Char}
    (h : SNsPlain n ctx q r) (he : q.chars.head?=some c) : BlockHead c ∧ ((c≠'|' ∧ c≠'>') ∧ c≠'%') := by
  obtain ⟨d,rest,hq,hf⟩ := plain_facts h
  rw [hq] at he
  have hh : d=c := Option.some.inj he
  subst d
  exact ⟨⟨hf.noFlow.2.1,hf.noFlow.2.2.2.1,hf.noFlow.2.2.2.2⟩,
    ⟨fun h => hf.noScalar (.inl h),fun h => hf.noScalar (.inr h)⟩,hf.noDirective⟩

lemma ordinary_head {q r : SurfPos} {c : Char} (ho : Ordinary q r) (he : q.chars.head?=some c) :
    BlockHead c := by
  cases ho with
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at he; subst c; simp [BlockHead]
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at he; subst c; simp [BlockHead]
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at he; subst c; simp [BlockHead]
  | singleQuote h _ _ => cases h; cases ‹GLit '\'' q _›; simp at he; subst c; simp [BlockHead]
  | doubleQuote h _ => cases h; cases ‹GLit '"' q _›; simp at he; subst c; simp [BlockHead]
  | flowSeq h _ _ _ => rw [(seq_source_head_strict h).1] at he; cases he; simp [BlockHead]
  | flowMap h _ _ _ => rw [(map_source_head_strict h).1] at he; cases he; simp [BlockHead]

lemma outside_head {i : String} {s : ScannerState} {c : Char} (h : Outside i s)
    (he : (skipSep (surf i s)).chars.head?=some c) : BlockHead c := by
  cases h with
  | done h => rw [h] at he; contradiction
  | directive ha hd had _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hd
    subst d; rw [←ha] at he; cases he; simp [BlockHead]
  | start ha hm | finish ha hm => cases hm; rw [←ha] at he; cases he; simp [BlockHead]
  | source doc pos hend hb hp _ =>
    have hh := hb.aligned
    rw [←hh,skipSep_stop (productive_sepStop hp)] at he
    cases hp with
    | ordinary ho => exact ordinary_head ho he
    | nodePlain _ _ hg _ _ => exact (plain_head (n:=_) (ctx:=.flowOut) hg he).1
    | keyPlain hg _ => exact (plain_head (n:=0) (ctx:=.blockKey) hg he).1
    | dash hl _ | question hl _ | explicitColon hl _ | emptyColon hl _ => cases hl; cases he; simp [BlockHead]
    | literal _ _ hg _ | folded _ _ hg _ => cases hg; cases he; simp [BlockHead]
    | implicitPair hk hc _ hl =>
      rcases key_next (original_key_program hk hc) hb (.refl _) with ⟨ht,_⟩ | ⟨_,_,ht,_,hp,_⟩
      · rw [←key_start_stop hk,boundary_same_skip hb ht,skipSep_stop (lit_sepStop hl (by decide))] at he
        cases hl; cases he; simp [BlockHead]
      · rw [←key_start_stop hk,boundary_same_skip hb ht,skipSep_stop (productive_sepStop (KeyProductive.source (A:=fun _ => True) hp))] at he
        cases hp with
        | ordinary ho _ _ => exact ordinary_head ho he
        | plain hg _ => exact (plain_head (n:=0) (ctx:=.blockKey) hg he).1

lemma landed {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hn : c≠'#') :
    ScannerSurfCorr p (skipSep (surf i s)) ∧ (skipSep (surf i s)).chars.head?=some c := by
  obtain ⟨a,ha⟩ := corr_of_prefix path
  obtain ⟨r,hr,he⟩ := land_skip ha hp
  rw [surf_of_corr (prefix_input path) ha,he,prep_noncomment_stop hp hr hn]
  exact ⟨hr,(peek_eq_head_of_corr hr).symm.trans (preprocess_peek_eq _ _ _ hp)⟩

open L4YAML.Proofs.Acceptance
open L4YAML.Tests.Guards.StreamGuardWalk (Lex)

lemma maximum_char {q : SurfPos} {P : Char → Prop} (h : GNot (GChar P) q) :
    ∀ c, q.chars.head?=some c → ¬P c := by
  obtain ⟨cs,col⟩ := q
  cases cs with
  | nil => simp
  | cons c cs =>
    intro d hd
    cases hd
    exact gnot_head h

def Props (q : SurfPos) (c : Char) : Prop := ∀ p, ScannerSurfCorr p q → Lex p c

open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex)
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil

lemma quote {q r : SurfPos} {c : Char} (h : QuoteLex c q r) (free : SForbiddenFree q r) : Props q c := by
  intro p hc
  cases h with
  | single hg hn => exact ⟨by simp,by simp,by simp,by simp,fun _ => StreamQuotes.single_errors hc hg hn free⟩
  | double hg => exact ⟨by simp,by simp,by simp,fun _ => StreamQuotes.double_errors hc hg free,by simp⟩

lemma other {c : Char} {q : SurfPos} (ha : c≠'&') (hb : c≠'*') (ht : c≠'!') (hq : ¬QuoteChar c) : Props q c :=
  fun _ _ => ⟨fun h => (ha h).elim,fun h => (hb h).elim,fun h => (ht h).elim,fun h => (hq (.inl h)).elim,fun h => (hq (.inr h)).elim⟩

lemma anchor {q r : SurfPos} (h : SCNsAnchorProperty q r) : Props q '&' := by
  intro p hc
  refine ⟨fun _ => ?_,by simp,by simp,by simp,by simp⟩
  cases h with
  | mk _ _ _ h1 h2 =>
    obtain ⟨t,_,ht,_⟩ := scanAnchorOrAlias_accepts p true hc (GLit.mk _ _) h1
      (maximum_char h2) (by decide) (by decide)
    exact ⟨_,ht⟩

lemma alias_ok {q r : SurfPos} (h : SCNsAliasNode q r) : Props q '*' := by
  intro p hc
  refine ⟨by simp,fun _ => ?_,by simp,by simp,by simp⟩
  cases h with
  | mk _ _ _ h1 h2 =>
    obtain ⟨t,_,ht,_⟩ := scanAnchorOrAlias_accepts p false hc (GLit.mk _ _) h1
      (maximum_char h2) (by decide) (by decide)
    exact ⟨_,ht⟩

lemma tag {q r : SurfPos} (h : SCNsTagProperty q r) (ht : TagStop r) : Props q '!' :=
  fun _ hc => ⟨by simp,by simp,fun _ => StreamTag.good hc h ht,by simp,by simp⟩

lemma plain_props {n : Nat} {ctx : YamlContext} {q r : SurfPos} {c : Char}
    (h : SNsPlain n ctx q r) (he : q.chars.head?=some c) : Props q c := by
  obtain ⟨d,rest,hq,hf⟩ := plain_facts h
  rw [hq] at he
  have hh : d=c := Option.some.inj he
  subst d
  exact other hf.noAnchor hf.noAlias hf.noTag hf.noQuote

lemma ordinary_props {q r : SurfPos} {c : Char} (ho : Ordinary q r) (he : q.chars.head?=some c) :
    (r.chars.length<q.chars.length → SForbiddenFree q r) → Props q c := by
  intro fr
  cases ho with
  | tag h ht =>
    have heq : c='!' := by obtain ⟨_,_,rfl⟩ := tag_head h; simpa using he.symm
    subst c; exact tag h ht
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at he; subst c; exact anchor h
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at he; subst c; exact alias_ok h
  | singleQuote h hn _ =>
    have hh : c='\'' := by cases h; cases ‹GLit '\'' q _›; simpa using he.symm
    subst c; apply quote (.single h hn); apply fr
    cases h with
    | mk _ _ _ hl ht hr =>
      have hh := ((glit_suffix hr).trans (snbSingleText_suffix ht)).length_le
      cases hl; simp only [List.length_cons] at *; omega
  | doubleQuote h _ =>
    have hh : c='"' := by cases h; cases ‹GLit '"' q _›; simpa using he.symm
    subst c; apply quote (.double h); apply fr
    cases h with
    | mk _ _ _ hl ht hr =>
      have hh := ((glit_suffix hr).trans (snbDoubleText_suffix ht)).length_le
      cases hl; simp only [List.length_cons] at *; omega
  | flowSeq h _ _ _ => rw [(seq_source_head_strict h).1] at he; cases he; exact other (by decide) (by decide) (by decide) (by simp [QuoteChar])
  | flowMap h _ _ _ => rw [(map_source_head_strict h).1] at he; cases he; exact other (by decide) (by decide) (by decide) (by simp [QuoteChar])

lemma outside_props {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (prep : scanNextToken_preprocess s=.ok (some (p,c)))
    (corr : ScannerSurfCorr p (skipSep (surf i s))) (h : Outside i s)
    (he : (skipSep (surf i s)).chars.head?=some c) : Props (skipSep (surf i s)) c := by
  cases h with
  | done h => rw [h] at he; contradiction
  | directive ha hd had _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hd
    subst d; rw [←ha] at he; cases he; exact other (by decide) (by decide) (by decide) (by simp [QuoteChar])
  | start ha hm | finish ha hm => cases hm; rw [←ha] at he; cases he; exact other (by decide) (by decide) (by decide) (by simp [QuoteChar])
  | source doc pos hend hb hp _ =>
    have hh := hb.aligned
    have eq := (skipSep_stop (productive_sepStop hp)).symm.trans hh
    rw [←eq] at he corr ⊢
    cases hp with
    | ordinary ho => exact ordinary_props ho he (fun lt => body_free path doc pos prep corr eq lt hend)
    | nodePlain _ _ hg _ _ => exact (plain_props (n:=_) (ctx:=.flowOut) hg he)
    | keyPlain hg _ => exact (plain_props (n:=0) (ctx:=.blockKey) hg he)
    | dash hl _ | question hl _ | explicitColon hl _ | emptyColon hl _ => cases hl; cases he; exact other (by decide) (by decide) (by decide) (by simp [QuoteChar])
    | literal _ _ hg _ | folded _ _ hg _ => cases hg; cases he; exact other (by decide) (by decide) (by decide) (by simp [QuoteChar])
    | implicitPair hk hc _ hl =>
      rcases key_next (original_key_program hk hc) hb (.refl _) with ⟨ht,_⟩ | ⟨_,_,ht,_,hp,rest⟩
      · rw [←key_start_stop hk,boundary_same_skip hb ht,skipSep_stop (lit_sepStop hl (by decide))] at he
        cases hl; cases he; exact other (by decide) (by decide) (by decide) (by simp [QuoteChar])
      · have eq2 := (skipSep_stop (productive_sepStop (KeyProductive.source (A:=fun _ => True) hp))).symm.trans ht.aligned
        have eq3 := eq.trans eq2.symm
        rw [eq3] at he corr ⊢
        have le := Nat.le_trans (Nat.le_trans hend (glit_suffix hl).length_le) (key_suffix rest).length_le
        cases hp with
        | ordinary ho _ _ => exact ordinary_props ho he (fun lt => body_free path doc pos prep corr eq2 lt le)
        | plain hg _ => exact (plain_props (n:=0) (ctx:=.blockKey) hg he)

def Matches (stack : List Bool) (c : Char) :=
  (c=']' → stack.head?=some true) ∧ (c='}' → stack.head?=some false)

lemma piece_match {c : Char} {q r : SurfPos} {a b ps rs : List Bool} {x y : GrammarRoleTape.Role}
    (h : GrammarPhaseFlowAccept.Piece c q r a b x y ps rs) : Matches a c := by
  cases h <;> simp [Matches]

lemma inner_match {i : String} {s : ScannerState} {c : Char} {m : SurfPos}
    {a ps : List Bool} {l : Bool} (ht : FloorUntil i s m a ps 1 l)
    (he : skipSep (surf i s)≠skipSep m) (hh : (skipSep (surf i s)).chars.head?=some c)
    (hf : FlowChar c) : Matches s.flowStack.toList.reverse c := by
  obtain ⟨q,u,v,ps',live,ex,ks,o,⟨hq,_⟩,_,hTape,_⟩ := ht
  rcases seek hTape hf hq hh with ⟨_,_,_,hempty,_,_⟩ | ⟨_,_,_,_,_,_,_,_,hpiece,_⟩
  · exact (he hempty.symm).elim
  · exact piece_match hpiece

def Legal (s p : ScannerState) (c : Char) :=
  Matches s.flowStack.toList.reverse c ∧ ((c≠'|' ∧ c≠'>') ∧ c≠'%') ∧ atDocumentBoundary p=false ∧ Props (skipSep (surf s.input s)) c

lemma interior_legal {i : String} {s p : ScannerState} {c : Char} {b e m : SurfPos}
    {a ps : List Bool} {l : Bool} (path : ScanPrefix i s) (hf : s.inFlow=true)
    (hn : s.flowStack.toList.reverse≠[]) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hh : (skipSep (surf i s)).chars.head?=some c) (hc : c≠'#')
    (doc : DocumentWindow i b e) (hi : (skipSep (surf i s)).chars.length<b.chars.length)
    (hend : e.chars.length≤m.chars.length) (ht : FloorUntil i s m a ps 1 l)
    (he : skipSep (surf i s)≠skipSep m) : Legal s p c := by
  obtain ⟨src⟩ := floor_source_step path ht hf he hp hc
  have hland := ScannerSurfCorr_unique (landed path hp hc).1 src.corr
  rw [hland] at hi
  have hlt := significant_flow_progress src.fragment hn
  have hfree := native_inside_free doc ((L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans
    (prefix_input path)) src.corr hi hlt (Nat.le_trans hend (floor_selected_within src))
  refine ⟨?_,?_,boundary_false src.corr (forbidden_head hfree hlt),?_⟩
  · constructor
    · intro h; exact (inner_match ht he hh (.inr (.inl h))).1 h
    · intro h; exact (inner_match ht he hh (.inr (.inr (.inr (.inl h))))).2 h
  · cases classify_flow src.fragment hn src.corr src.byte src.role with
    | indicator hi =>
      rcases hi with (rfl|rfl|rfl|rfl|rfl)|⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
    | quote h => rcases h with rfl | rfl <;> decide
    | anchor h | alias h | tag h => subst c; decide
    | plain _ _ _ _ _ hg _ => exact (plain_head hg src.byte).2

  · rw [prefix_input path,hland]
    by_cases h1 : c='&'
    · subst c; exact anchor (anchor_shape_all src.fragment src.byte).2.2.2
    by_cases h2 : c='*'
    · subst c; exact alias_ok (alias_shape_all src.fragment src.byte).2.2.2
    by_cases h3 : c='!'
    · subst c
      obtain ⟨_,_,_,hg,ht⟩ := tag_shape_all src.fragment src.byte
      exact tag hg ht
    by_cases hq : QuoteChar c
    · exact quote (quote_shape_all src.fragment src.byte hq).2.2.2 hfree
    exact other h1 h2 h3 hq

lemma inside_legal {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : c≠'#')
    (h : Inside i s) : s.flowLevel≠0 ∧ Legal s p c := by
  obtain ⟨b,e,r,doc,hi,hend,h⟩ := h
  have hz := collection_depth path h
  have hf : s.inFlow=true := by simp [ScannerState.inFlow]; omega
  have hn : s.flowStack.toList.reverse≠[] := by
    have hsync := (FlowEofLeaf.prefix_keys path).1
    have hh : s.flowStack.toList.reverse.length=s.flowLevel := by simp [hsync.1]
    intro he; rw [he] at hh; simp at hh; omega
  have hh := (landed path hp hc).2
  have hpk := preprocess_peek_eq _ _ _ hp
  refine ⟨by omega,?_⟩
  cases h with
  | @seq m _ _ hl ht | @map m _ _ hl ht =>
    by_cases he : skipSep (surf i s)=skipSep m
    · have hs := floor_equal_stack ht hn he
      rw [he,skipSep_stop (lit_sepStop hl (by decide))] at hh
      cases hl; cases hh
      exact ⟨by simp [Matches,hs],by decide,nonmarker_head hpk (by decide) (by decide),other (by decide) (by decide) (by decide) (by simp [QuoteChar])⟩
    · exact interior_legal path hf hn hp hh hc doc hi (Nat.le_trans hend (glit_suffix hl).length_le) ht he

lemma ordinary_no_block {q r : SurfPos} {c : Char} (ho : Ordinary q r) (he : q.chars.head?=some c) :
    ((c≠'|' ∧ c≠'>') ∧ c≠'%') := by
  cases ho with
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at he; subst c; simp
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at he; subst c; simp
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at he; subst c; simp
  | singleQuote h _ _ => cases h; cases ‹GLit '\'' q _›; simp at he; subst c; simp
  | doubleQuote h _ => cases h; cases ‹GLit '"' q _›; simp at he; subst c; simp
  | flowSeq h _ _ _ => rw [(seq_source_head_strict h).1] at he; cases he; simp
  | flowMap h _ _ _ => rw [(map_source_head_strict h).1] at he; cases he; simp

open L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockOwnerNative (NativeFloor)

lemma outside_block {i : String} {s p : ScannerState} {c : Char} (h : Outside i s)
    (hp0 : scanNextToken_preprocess s=.ok (some (p,c))) (corr : ScannerSurfCorr p (skipSep (surf i s)))
    (he : (skipSep (surf i s)).chars.head?=some c) : (c='%' → s.allowDirectives=true) ∧ ((c≠'|' ∧ c≠'>') ∨ StreamBlock.Safe (adOf p)) := by
  cases h with
  | done h => rw [h] at he; contradiction
  | directive ha hd had _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hd
    subst d; rw [←ha] at he; cases he; simp [had]
  | start ha hm | finish ha hm => cases hm; rw [←ha] at he; cases he; simp
  | source doc pos hend hb hp _ =>
    have hh := hb.aligned
    rw [←hh,skipSep_stop (productive_sepStop hp)] at he corr
    cases hp with
    | ordinary ho => have ha := ordinary_no_block ho he; exact ⟨fun h => (ha.2 h).elim,.inl ha.1⟩
    | nodePlain _ _ hg _ _ => have ha := (plain_head (n:=_) (ctx:=.flowOut) hg he).2; exact ⟨fun h => (ha.2 h).elim,.inl ha.1⟩
    | keyPlain hg _ => have ha := (plain_head (n:=0) (ctx:=.blockKey) hg he).2; exact ⟨fun h => (ha.2 h).elim,.inl ha.1⟩
    | dash hl _ | question hl _ | explicitColon hl _ | emptyColon hl _ => cases hl; cases he; simp
    | literal hw hc hg hs | folded hw hc hg hs =>
      have heq := (prepared_floor_at_custody (hb.env _ hw) hc hh corr hp0).1
      obtain ⟨m,hm,_⟩ := hs
      rw [←heq] at hm
      cases hg
      cases he
      refine ⟨by simp,.inr ?_⟩
      exact StreamBlock.block (ad_corr corr) (by decide) ‹SCBBlockHeader _ _› hm
    | implicitPair hk hc _ hl =>
      rcases key_next (original_key_program hk hc) hb (.refl _) with ⟨ht,_⟩ | ⟨_,_,ht,_,hp,_⟩
      · rw [←key_start_stop hk,boundary_same_skip hb ht,skipSep_stop (lit_sepStop hl (by decide))] at he
        cases hl; cases he; simp
      · rw [←key_start_stop hk,boundary_same_skip hb ht,skipSep_stop (productive_sepStop (KeyProductive.source (A:=fun _ => True) hp))] at he
        cases hp with
        | ordinary ho _ _ => have ha := ordinary_no_block ho he; exact ⟨fun h => (ha.2 h).elim,.inl ha.1⟩
        | plain hg _ => have ha := (plain_head (n:=0) (ctx:=.blockKey) hg he).2; exact ⟨fun h => (ha.2 h).elim,.inl ha.1⟩


lemma block_guard {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hb : c='|' ∨ c='>') : StreamBlock.Safe (adOf p) := by
  have hn : c≠'#' := by rcases hb with rfl|rfl <;> decide
  obtain ⟨hc,hh⟩ := landed path hp hn
  suffices (c≠'|' ∧ c≠'>') ∨ StreamBlock.Safe (adOf p) by
    rcases this with ⟨h1,h2⟩|h
    · exact (hb.elim h1 h2).elim
    · exact h
  rcases classify_prefix hm path with hi|⟨_,ho⟩
  · exact .inl (inside_legal path hp hn hi).2.2.1.1
  · exact (outside_block ho hp hc hh).2

lemma allow_guard {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (h : c='%') : p.allowDirectives=true := by
  subst c
  obtain ⟨hc,hh⟩ := landed path hp (by decide)
  rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hp]
  rcases classify_prefix hm path with hi|⟨_,ho⟩
  · exact ((inside_legal path hp (by decide) hi).2.2.1.2 rfl).elim
  · exact (outside_block ho hp hc hh).1 rfl

lemma guard {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) : Guard p c := by
  have hpk := preprocess_peek_eq _ _ _ hp
  by_cases hc : c='#'
  · subst c
    exact ⟨by simp,by simp,by simp,by simp,fun _ _ => by
      simpa [atDocumentBoundary] using nonmarker_head hpk (by decide) (by decide)⟩
  have hz := preprocess_preserves_flowLevel _ _ _ hp
  rcases classify_prefix hm path with h|⟨hzero,h⟩
  · obtain ⟨hne,ht,hsc,hb,_⟩ := inside_legal path hp hc h
    have hh : p.flowStack.back?=s.flowStack.toList.reverse.head? := by
      rw [L4YAML.Proofs.ScannerFlowStack.preprocess_preserves_flowStack _ _ _ hp]
      simp
    exact ⟨fun _ => hz ▸ hne,fun h => hh.trans (ht.1 h),fun h => hh.trans (ht.2 h),
      fun _ => hsc.1,fun _ _ => by simpa [atDocumentBoundary] using hb⟩
  · obtain ⟨ha,hb,hc'⟩ := outside_head h (landed path hp hc).2
    have hf := native_outside hzero hp
    exact ⟨by simp [ha,hb,hc'],by simp [ha],by simp [hb],by simp [hf],by simp [hf]⟩

lemma lex {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    Lex (adOf p) c := by
  by_cases hc : c='#'
  · subst c; exact ⟨by simp,by simp,by simp,by simp,by simp⟩
  obtain ⟨hr,hh⟩ := landed path hp hc
  rcases classify_prefix hm path with hi|⟨_,ho⟩
  · have h := (inside_legal path hp hc hi).2.2.2.2
    rw [prefix_input path] at h
    exact h _ (ad_corr hr)
  · exact outside_props path hp hr ho hh _ (ad_corr hr)

open StreamGuardWalk GrammarBlockPlainSource GrammarPlainAcceptance
open L4YAML.Proofs.FlowAdjacency
lemma block_first_dispatch {s : ScannerState} {q m : SurfPos} {c : Char}
    (hf : s.inFlow=false) (hc : ScannerSurfCorr s q) (hpk : s.peek?=some c)
    (hg : PlainFirstOk false q m) :
    canStartPlainScalarBool c (s.peekAt? 1) s.inFlow=true := by
  cases hg with
  | nonIndicator ch rest col hSafe hInd =>
    have hp := (peek_of_corr hc).1
    have he := Option.some.inj (hp.symm.trans hpk)
    subst c
    obtain ⟨hnw,hnb,hfi,hpr,hbom⟩ := isPlainSafe_facts hSafe
    have hnd : ¬(ch='-' ∨ ch='?' ∨ ch=':') := by rintro (rfl|rfl|rfl) <;> contradiction
    simp [canStartPlainScalarBool,hnd,hInd,hnw,hnb,hpr,bne,hbom]
  | indicator ch next rest col hInd hSafe =>
    have hp := (peek_of_corr hc).1
    have he := Option.some.inj (hp.symm.trans hpk)
    subst c
    obtain ⟨hnw,hnb,hfi,hpr,hbom⟩ := isPlainSafe_facts hSafe
    have hpk' : s.peekAt? 1 = some next := by rw [peekAt_of_corr hc]; rfl
    simp [hf,canStartPlainScalarBool,hInd,hpk',hnw,hnb,hpr,bne,hbom]

lemma plain_known {p : ScannerState} {q r : SurfPos} {n : Nat} {ctx : YamlContext} {c : Char}
    (hf : p.inFlow=false) (hc : ScannerSurfCorr p q) (he : q.chars.head?=some c)
    (hg : SNsPlain n ctx q r) (hctx : GrammarBlockPlainSource.BlockCtx ctx) : Known p c := by
  obtain ⟨_,hg,_⟩ := plain_steps hg
  have h := block_first_dispatch hf hc ((peek_eq_head_of_corr hc).trans he) (block_first_ok hctx hg)
  simp [Known,h]

lemma ordinary_known {p : ScannerState} {q r : SurfPos} {c : Char}
    (ho : Ordinary q r) (he : q.chars.head?=some c)
    (hfl : scanNextToken_dispatchFlowIndicators p c=.ok none) : Known p c := by
  have hd := peel_flowAdj hfl
  cases ho with
  | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; simp at he; subst c; simp [Known]
  | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; simp at he; subst c; simp [Known]
  | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; simp at he; subst c; simp [Known]
  | singleQuote h _ _ => cases h; cases ‹GLit '\'' q _›; simp at he; subst c; simp [Known]
  | doubleQuote h _ => cases h; cases ‹GLit '"' q _›; simp at he; subst c; simp [Known]
  | flowSeq h _ _ _ => rw [(seq_source_head_strict h).1] at he; cases he; simp [pure,Except.pure] at hd
  | flowMap h _ _ _ => rw [(map_source_head_strict h).1] at he; cases he; simp [pure,Except.pure] at hd


lemma no_block_none {p : ScannerState} {q : SurfPos} {c : Char} {rest : List Char}
    (hf : p.inFlow=false) (hc : ScannerSurfCorr p q) (he : q.chars=c::rest) (hb : blankHead rest=true)
    (hd : c='-' ∨ c='?' ∨ c=':') (h : scanNextToken_dispatchBlockIndicators p c=.ok none) : False := by
  obtain ⟨h1,h2,h3⟩ := block_candidate hc he hf
  rcases hd with rfl|rfl|rfl
  all_goals simp [scanNextToken_dispatchBlockIndicators,flowKeyPredecessorOk,flowKeyFollowerOk,hf,h1,h2,h3,hb,bind,Except.bind,pure,Except.pure] at h
  all_goals split at h <;> simp_all

lemma known {i : String} {s p : ScannerState} {c : Char} {e : ScanError}
    (hm : Member i) (path : ScanPrefix i s) (herr : scanNextToken s=.error e)
    (hp0 : scanNextToken_preprocess s=.ok (some (p,c))) (hst : scanNextToken_dispatchStructural p c=.ok none)
    (hfl : scanNextToken_dispatchFlowIndicators (adOf p) c=.ok none)
    (hbl : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none) : Known (adOf p) c := by
  rcases StreamIndicators.clear hm path herr hp0 hst with hf|h|h|⟨_,_,hk⟩
  case inr.inl => exact (flow_close_no_none (.inl h) hfl).elim
  case inr.inr.inl => exact (flow_close_no_none (.inr h) hfl).elim
  case inr.inr.inr => exact hk
  obtain ⟨corr,he⟩ := landed path hp0 (StreamHash.no_hash_all hm path hp0)
  rcases classify_prefix hm path with ⟨_,_,_,_,_,_,hcut⟩ | ⟨hz,h⟩
  · have hz := collection_depth path hcut
    simp [ScannerState.inFlow,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp0] at hf
    omega
  cases h with
  | done h => rw [h] at he; contradiction
  | directive ha hd _ hcol =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hd
    subst d; rw [←ha] at he corr; cases he
    have hmark : atDocumentStart p=false ∧ atDocumentEnd p=false := by
      have hpk := preprocess_peek_eq _ _ _ hp0
      have h0 : p.peekAt? 0=p.peek? := rfl
      simp [atDocumentStart,atDocumentEnd,h0,hpk]
    have hpc := corr.col_eq.symm.trans hcol
    simp [scanNextToken_dispatchStructural,native_outside hz hp0,hpc,hmark.1,hmark.2,bind,Except.bind,pure,Except.pure] at hst
    split at hst <;> simp_all
  | start ha hm | finish ha hm =>
    cases hm; rw [←ha] at he corr; cases he
    all_goals simp [Known,skipSep,skip,canStartPlainScalarBool,peekAt_of_corr (ad_corr corr),hf] <;> decide
  | source doc pos hend hb hp _ =>
    have hh := hb.aligned
    rw [←hh,skipSep_stop (productive_sepStop hp)] at he corr
    cases hp with
    | ordinary ho => exact ordinary_known ho he hfl
    | nodePlain _ _ hg _ _ => exact plain_known (ctx:=.flowOut) hf (ad_corr corr) he hg rfl
    | keyPlain hg _ => exact plain_known (n:=0) (ctx:=.blockKey) hf (ad_corr corr) he hg rfl
    | dash hl hb => cases hl; cases he; exact (no_block_none hf (ad_corr corr) rfl hb (.inl rfl) hbl).elim
    | question hl hb => cases hl; cases he; exact (no_block_none hf (ad_corr corr) rfl (blankBool_head hb.2) (.inr (.inl rfl)) hbl).elim
    | explicitColon hl hc | emptyColon hl hc =>
      have ht := colon_literal_blank hl hc
      cases hl; cases he; exact (no_block_none hf (ad_corr corr) rfl ht (.inr (.inr rfl)) hbl).elim
    | literal _ _ hg _ | folded _ _ hg _ => cases hg; cases he; simp [Known]
    | implicitPair hk hc _ hl =>
      rcases key_next (original_key_program hk hc) hb (.refl _) with ⟨ht,_⟩ | ⟨_,_,ht,_,hp,_⟩
      · rw [←key_start_stop hk,boundary_same_skip hb ht,skipSep_stop (lit_sepStop hl (by decide))] at he corr
        have ht := colon_literal_blank hl hc
        cases hl; cases he; exact (no_block_none hf (ad_corr corr) rfl ht (.inr (.inr rfl)) hbl).elim
      · rw [←key_start_stop hk,boundary_same_skip hb ht,skipSep_stop (productive_sepStop (KeyProductive.source (A:=fun _ => True) hp))] at he corr
        cases hp with
        | ordinary ho _ _ => exact ordinary_known ho he hfl
        | plain hg _ => exact plain_known (n:=0) (ctx:=.blockKey) hf (ad_corr corr) he hg rfl

lemma productive_suffix {A B : Warrant} {q r : SurfPos} (h : Productive A B q r) : r.chars <:+ q.chars := by
  cases h with
  | ordinary ho => exact ordinary_suffix ho
  | keyPlain hg _ => exact snsPlainOneLine_suffix hg
  | nodePlain _ _ hg _ _ => exact snsPlainMultiLine_suffix hg
  | literal _ _ hg _ => exact sclLiteral_suffix hg
  | folded _ _ hg _ => exact sclFolded_suffix hg
  | dash hl _ | question hl _ | explicitColon hl _ | emptyColon hl _ => exact glit_suffix hl
  | implicitPair hk _ _ hl => exact (glit_suffix hl).trans (implicit_key_line hk).suffix

lemma marker {i : String} {s p : ScannerState} {c : Char}
    (hm : Member i) (path : ScanPrefix i s)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (_hs : scanNextToken_dispatchStructural p c=.ok none)
    (hf : (adOf p).inFlow=false) (hcolon : c=':') : Colon (adOf p) := by
  subst c
  obtain ⟨corr,he⟩ := landed path hp (by decide)
  rcases classify_prefix hm path with ⟨_,_,_,_,_,_,hcut⟩ | ⟨hz,h⟩
  · have hz := collection_depth path hcut
    simp [ScannerState.inFlow,adOf_flowLevel,preprocess_preserves_flowLevel _ _ _ hp] at hf
    omega
  cases h with
  | done h => rw [h] at he; cases he
  | directive ha hd _ _ =>
    obtain ⟨d,cs,col,rfl,hd⟩ := directive_head hd
    subst d; rw [←ha] at he; cases he
  | start ha hm | finish ha hm => cases hm; rw [←ha] at he; cases he
  | @source A B q r b e doc pos hend hb hprod place =>
    have hq := (skipSep_stop (productive_sepStop hprod)).symm.trans hb.aligned
    rw [←hq] at he corr
    have heq := skipSep_stop (productive_sepStop hprod)
    rcases place with ⟨hw,hkey,hbefore⟩|ho|⟨⟨n,hg⟩,hbefore⟩|hne
    · refine ⟨fun _ => ?_,hbefore p hp (by rwa [heq])⟩
      have hh := StreamMarker.off path doc hp corr hq hw (Nat.le_trans hend (productive_suffix hprod).length_le)
      have hk := hkey p hp corr
      unfold adOf; split <;> exact ⟨hh,hk⟩
    · cases ho with
      | tag h _ => obtain ⟨_,_,rfl⟩ := tag_head h; cases he
      | anchor h => obtain ⟨_,_,rfl⟩ := anchor_head h; cases he
      | alias h _ => obtain ⟨_,_,rfl⟩ := alias_head h; cases he
      | singleQuote h _ _ => cases h; cases ‹GLit '\'' q _›; cases he
      | doubleQuote h _ => cases h; cases ‹GLit '"' q _›; cases he
      | flowSeq h _ _ _ => rw [(seq_source_head_strict h).1] at he; cases he
      | flowMap h _ _ _ => rw [(map_source_head_strict h).1] at he; cases he


    · refine ⟨fun hv => ?_,hbefore p hp (by rwa [heq])⟩
      have hk := plain_known (ctx:=.flowOut) hf (ad_corr corr) he hg rfl
      cases hnext : (adOf p).peekAt? 1 <;> simp [Known,canStartPlainScalarBool,isValueCandidate,hnext,hf,isBlankBool] at hk hv
      simp_all
    · exact (hne he).elim

def Pending (s : ScannerState) : Prop :=
  ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧
    scanNextToken_checkDanglingNode s p=.ok () ∧ p.simpleKeyAllowed=true ∧
    (underIndentedFlowValuePos? s).isSome=true

def AtIndicator (s : ScannerState) (e : ScanError) : Prop :=
  ∃ p c, Reach s p c ∧ scanNextToken_dispatchBlockIndicators (adOf p) c=.error e

lemma indicator_step {s : ScannerState} {e : ScanError} (h : AtIndicator s e) :
    scanNextToken s=.error e := by
  obtain ⟨p,c,⟨hp,hd,hv,hs,hn,hb,hf⟩,hi⟩ := h
  unfold adOf at hi
  simp only [scanNextToken,hp,bind,Except.bind,hd,hv,hs,hn,hb,hf,hi]

lemma step_split {i : String} {s : ScannerState} {e : ScanError}
    (hm : Member i) (path : ScanPrefix i s) (he : scanNextToken s=.error e) :
    e.ctorIdx ∉ [1, 2, 3, 4, 5, 6, 7, 12, 14, 16, 17, 18, 20, 21, 23, 24, 32, 34, 35, 38, 40, 44, 45, 46] ∧ (e.ctorIdx=22 → Pending s) ∧
    (IndicatorError e → AtIndicator s e) := by
  by_cases hat : IndicatorError e ∧ AtIndicator s e
  · have hh := hat.1
    unfold IndicatorError at hh
    refine ⟨?_,fun h => by omega,fun _ => hat.2⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  have cut : ∀ p c, Reach s p c → ∀ f, scanNextToken_dispatchBlockIndicators (adOf p) c=.error f →
      IndicatorError f → Scope.strict=Scope.indicator := by
    intro p c h f hf hi
    have ha : AtIndicator s f := ⟨p,c,h,hf⟩
    have eq := Except.error.inj (he.symm.trans (indicator_step ha))
    subst f
    exact (hat ⟨hi,ha⟩).elim
  by_cases bad : Pending s
  · obtain ⟨p,c,hp,hd,ha,hv⟩ := bad
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hv
    have h := he
    simp only [scanNextToken,hp,bind,Except.bind,hd,scanNextToken_checkFlowValueIndent,ha,hv,ite_true] at h
    cases h
    exact ⟨by simp [ScanError.ctorIdx],fun _ => ⟨p,c,hp,hd,ha,by rw [hv]; rfl⟩,by simp [IndicatorError,ScanError.ctorIdx]⟩
  have pend : ∀ p c, scanNextToken_preprocess s=.ok (some (p,c)) →
      scanNextToken_checkDanglingNode s p=.ok () → scanNextToken_checkFlowValueIndent s p=.ok () := by
    intro p c hp hd
    unfold scanNextToken_checkFlowValueIndent
    split
    · rename_i ha
      cases hv : underIndentedFlowValuePos? s with
      | none => rfl
      | some v => exact (bad ⟨p,c,hp,hd,ha,by rw [hv]; rfl⟩).elim
    · rfl
  have h := (scanNextToken_ok (tc:=.strict) s (FlowEofLeaf.prefix_keys path).2
    (fun _ _ => (StreamFusion.joint hm path).floor) pend
    (fun _ _ => marker hm path)
    (fun _ _ => known hm path he)
    (fun _ _ => StreamIndicators.clear hm path he)
    (fun _ _ => guard hm path) (fun _ _ => allow_guard hm path) (fun _ _ hp h => by subst_vars; exact fun _ => DirectiveLine.line_38 hm.1 path hp)
    (fun _ _ => block_guard hm path) (fun _ _ => lex hm path)
    (fun _ _ hp hba => ⟨(StreamQuoteFloor.quotes hm path hp).1,(StreamQuoteFloor.quotes hm path hp).2,
      fun hf => StreamPlainFloor.flow_plain hm path hp hf hba⟩) cut (fun _ _ _ _ _ => inferInstance)).ok e he
  cases e <;> first | exact h.elim | simp [IndicatorError,ScanError.ctorIdx]
  all_goals cases h

lemma step {i : String} {s : ScannerState} {e : ScanError}
    (hm : Member i) (path : ScanPrefix i s) (he : scanNextToken s=.error e) :
    e.ctorIdx ∉ [1, 2, 3, 4, 5, 6, 7, 12, 14, 16, 17, 18, 20, 21, 23, 24, 32, 34, 35, 38, 40, 44, 45, 46] := by
  exact (step_split hm path he).1

open L4YAML.Tests.Guards.IffGapCensus
lemma end_support {i : String} {s : ScannerState} {e : ScanError}
    (hm : Member i) (path : ScanPrefix i s) (hz : s.flowLevel=0)
    (hn : scanNextToken s=.ok none) (he : EndError s e) :
    e.ctorIdx=22 ∨ e.ctorIdx=36 := by
  have h13 := scansAt_13 i e (site_implies_refusal ⟨s,path,.inr ⟨hn,he⟩⟩)
  rcases he with ⟨hf,_⟩ | ⟨_,_,rfl⟩ | ⟨_,_,hd⟩ | ⟨_,_,_,hv⟩
  · omega
  · exact (h13 rfl hm).elim
  · unfold scanLoop_checkDanglingNode at hd
    split at hd
    · cases hd; exact .inr rfl
    · cases hd
  · unfold scanLoop_checkFlowValueIndent at hv
    split at hv
    · cases hv; exact .inl rfl
    · cases hv
lemma paid (k : Nat) (hk : k ∈ [1, 2, 3, 4, 5, 6, 7, 12, 14, 16, 17, 18, 20, 21, 23, 24, 32, 34, 35, 38, 40, 44, 45, 46]) : ScansAt k := by
  intro i e hr he hm
  obtain ⟨s,path,hx⟩ := refusal_local hr
  rcases hx with hx|⟨hn,hx⟩
  · exact step hm path hx (by rwa [he])
  · have h := end_support hm path (stream_eof hm path hn) hn hx
    rcases h with h|h <;> rw [←he,h] at hk <;> revert hk <;> decide

lemma scansAt1 : ScansAt 1 := paid 1 (by decide)
lemma scansAt2 : ScansAt 2 := paid 2 (by decide)
lemma scansAt3 : ScansAt 3 := paid 3 (by decide)
lemma scansAt4 : ScansAt 4 := paid 4 (by decide)
lemma scansAt5 : ScansAt 5 := paid 5 (by decide)
lemma scansAt6 : ScansAt 6 := paid 6 (by decide)
lemma scansAt7 : ScansAt 7 := paid 7 (by decide)
lemma scansAt24 : ScansAt 24 := paid 24 (by decide)
lemma scansAt32 : ScansAt 32 := paid 32 (by decide)
lemma scansAt34 : ScansAt 34 := paid 34 (by decide)
lemma scansAt35 : ScansAt 35 := paid 35 (by decide)
lemma scansAt38 : ScansAt 38 := paid 38 (by decide)
lemma scansAt40 : ScansAt 40 := paid 40 (by decide)
lemma scansAt12 : ScansAt 12 := paid 12 (by decide)
lemma scansAt14 : ScansAt 14 := paid 14 (by decide)
lemma scansAt16 : ScansAt 16 := paid 16 (by decide)
lemma scansAt17 : ScansAt 17 := paid 17 (by decide)
lemma scansAt18 : ScansAt 18 := paid 18 (by decide)
lemma scansAt20 : ScansAt 20 := paid 20 (by decide)
lemma scansAt21 : ScansAt 21 := paid 21 (by decide)
lemma scansAt23 : ScansAt 23 := paid 23 (by decide)
lemma scansAt44 : ScansAt 44 := paid 44 (by decide)
lemma scansAt45 : ScansAt 45 := paid 45 (by decide)
lemma scansAt46 : ScansAt 46 := paid 46 (by decide)
end L4YAML.Tests.Guards.StreamGuardSource
