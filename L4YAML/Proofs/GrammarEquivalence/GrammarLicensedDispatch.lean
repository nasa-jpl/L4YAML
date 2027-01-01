module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedExecution
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeSuccessAdvance
public import L4YAML.Proofs.GrammarEquivalence.GrammarSuccessPlainNoFloor
public import L4YAML.Proofs.GrammarEquivalence.GrammarSuccessPropertyUntil
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentEndCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarLicensedExecution

open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe
open L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarSuccessAnchorUntil
open L4YAML.Tests.Guards.GrammarSuccessPropertyUntil
open L4YAML.Tests.Guards.GrammarSuccessQuoteUntil
open L4YAML.Tests.Guards.GrammarTrackedQuoteSeek (QuoteChar QuoteLex)
open L4YAML.Tests.Guards.GrammarBlockPlainReplay
open L4YAML.Tests.Guards.GrammarBlockScalarSuccess
open L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal

open L4YAML.Tests.Guards.GrammarOuterTrailing
namespace L4YAML.Tests.Guards.GrammarLicensedDispatch

lemma ad_noflow {p : ScannerState} (h : p.inFlow=false) : (adOf p).inFlow=false := by
  unfold adOf; split <;> exact h

lemma native_outside {s p : ScannerState} {c : Char}
    (hz : s.flowLevel=0) (hp : scanNextToken_preprocess s=.ok (some (p,c))) :
    p.inFlow=false := by
  unfold ScannerState.inFlow
  rw [preprocess_preserves_flowLevel _ _ _ hp,hz]; rfl

lemma nonmarker_head {p : ScannerState} {c : Char} (hp : p.peek?=some c)
    (hd : c≠'-') (he : c≠'.') : atDocumentBoundary p=false := by
  have h0 : p.peekAt? 0=p.peek? := rfl
  simp [atDocumentBoundary,atDocumentStart,atDocumentEnd,h0,hp,hd,he]

lemma block_structural_none {p : ScannerState} {c : Char} (hf : p.inFlow=false)
    (hm : atDocumentBoundary p=false) (hc : c≠'%') :
    scanNextToken_dispatchStructural p c=.ok none := by
  have h : atDocumentStart p=false ∧ atDocumentEnd p=false := by
    simpa [atDocumentBoundary,Bool.or_eq_false_iff] using hm
  simp [scanNextToken_dispatchStructural,hf,h.1,h.2,hc,pure,Except.pure,bind,Except.bind]

lemma block_flow_none {p : ScannerState} {c : Char}
    (hf : p.inFlow=false) (h : c≠'[' ∧ c≠']' ∧ c≠'{' ∧ c≠'}' ∧ c≠',') :
    scanNextToken_dispatchFlowIndicators (adOf p) c=.ok none := by
  simp [scanNextToken_dispatchFlowIndicators,scanNextToken_checkFlowAdjacency,ad_noflow hf,
    h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,bind,Except.bind,pure,Except.pure]

lemma actual_content {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hstr : scanNextToken_dispatchStructural p c=.ok none)
    (hfl : scanNextToken_dispatchFlowIndicators (adOf p) c=.ok none)
    (hbl : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none) :
    scanNextToken_dispatchContent (adOf p) c=.ok t := by
  cases recipe_of_success hs with
  | structural hpre _ hr => rw [hp] at hpre; cases hpre; rw [hstr] at hr; cases hr
  | flow hpre _ _ _ hr => rw [hp] at hpre; cases hpre; rw [hfl] at hr; cases hr
  | indicator hpre _ _ _ _ hr => rw [hp] at hpre; cases hpre; rw [hbl] at hr; cases hr
  | content hpre _ _ _ _ _ _ hr => rw [hp] at hpre; cases hpre; exact hr

/-- When an actual source landing selects a block marker, the successful
scanner recipe must have used that exact native producer. -/
lemma actual_block {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t))
    (hstr : scanNextToken_dispatchStructural p c=.ok none)
    (hfl : scanNextToken_dispatchFlowIndicators (adOf p) c=.ok none)
    {act : ScannerState → Except ScanError ScannerState}
    (hbl : scanNextToken_dispatchBlockIndicators (adOf p) c =
      (match act (adOf p) with | .ok u => .ok (some u) | .error e => .error e)) :
    act (adOf p)=.ok t := by
  cases recipe_of_success hs with
  | structural hpre _ hr => rw [hp] at hpre; cases hpre; rw [hstr] at hr; cases hr
  | flow hpre _ _ _ hr => rw [hp] at hpre; cases hpre; rw [hfl] at hr; cases hr
  | indicator hpre _ _ _ _ hr =>
    rw [hp] at hpre; cases hpre; rw [hbl] at hr
    cases ha : act (adOf p) with
    | error e => rw [ha] at hr; cases hr
    | ok u => rw [ha] at hr; cases hr; rfl
  | content hpre _ _ _ _ hb _ hr =>
    rw [hp] at hpre; cases hpre; rw [hbl] at hb
    cases ha : act (adOf p) <;> rw [ha] at hb <;> cases hb

/-- For one of the two flow openers at depth zero, the exact native opener
and all real prerequisite branches are recovered from successful dispatch. -/
lemma actual_outer_open {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hs : scanNextToken s=.ok (some t))
    (hz : s.flowLevel=0) (hc : c='[' ∨ c='{') :
    LandingGuards s p ∧ scanNextToken_dispatchStructural p c=.ok none ∧ ContentGuards p ∧
    (c='[' ∧ t=scanFlowSequenceStart (adOf p) ∨ c='{' ∧ t=scanFlowMappingStart (adOf p)) := by
  have hf := native_outside hz hp
  have hpk := preprocess_peek_eq s p c hp
  have hm := nonmarker_head hpk (by rcases hc with rfl|rfl <;> decide) (by rcases hc with rfl|rfl <;> decide)
  have hstr := block_structural_none (c:=c) hf hm (by rcases hc with rfl|rfl <;> decide)
  have hdispatch : scanNextToken_dispatchFlowIndicators (adOf p) c =
      .ok (some (if c='[' then scanFlowSequenceStart (adOf p) else scanFlowMappingStart (adOf p))) := by
    rcases hc with rfl|rfl <;> simp [scanNextToken_dispatchFlowIndicators,scanNextToken_checkFlowAdjacency,
      ad_noflow hf,pure,Except.pure,bind,Except.bind]
  cases recipe_of_success hs with
  | structural hpre _ hsr => rw [hp] at hpre; cases hpre; rw [hstr] at hsr; cases hsr
  | flow hpre hg hsr hcg hfr =>
    rw [hp] at hpre; cases hpre; rw [hdispatch] at hfr; cases hfr
    exact ⟨hg,hstr,hcg,by rcases hc with rfl|rfl <;> simp⟩
  | indicator hpre _ _ _ hfr _ => rw [hp] at hpre; cases hpre; rw [hdispatch] at hfr; cases hfr
  | content hpre _ _ _ hfr _ _ _ => rw [hp] at hpre; cases hpre; rw [hdispatch] at hfr; cases hfr

lemma block_blank_eq (r : List Char) : blankHead r=r.head?.all isBlankBool := by
  cases r with
  | nil => rfl
  | cons c r =>
    simp [blankHead,isBlankBool,isWhiteSpaceBool,isLineBreakBool,isSpaceBool,isTabBool,isLineFeedBool,isCarriageReturnBool,
      Bool.or_assoc,Bool.or_comm,Bool.or_left_comm]

lemma block_candidate {p : ScannerState} {q : SurfPos} {d : Char} {rest : List Char}
    (hc : ScannerSurfCorr p q) (hq : q.chars=d::rest) (hf : p.inFlow=false) :
    isBlockEntryCandidate p=blankHead rest ∧ isKeyCandidate p=blankHead rest ∧ isValueCandidate p=blankHead rest := by
  have he : p.peekAt? 1=rest.head? := by rw [peekAt_of_corr hc,hq]; cases rest <;> rfl
  rw [block_blank_eq]
  cases rest <;> simp [isBlockEntryCandidate,isKeyCandidate,isValueCandidate,hf,he]

lemma ad_corr {p : ScannerState} {q : SurfPos} (hc : ScannerSurfCorr p q) : ScannerSurfCorr (adOf p) q :=
  L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hc

lemma marker_not_at_indicator {p : ScannerState} {q : SurfPos} {d : Char} {r : List Char}
    (hc : ScannerSurfCorr p q) (hq : q.chars=d::r) (hd : d='-' ∨ d='?' ∨ d=':')
    (hb : blankHead r=true) : atDocumentBoundary p=false := by
  have hpk : p.peek?=some d := by rw [peek_eq_head_of_corr hc,hq]; rfl
  rcases hd with rfl|rfl|rfl
  · have h0 : p.peekAt? 0=p.peek? := rfl
    have h1 : p.peekAt? 1=r.head? := by rw [peekAt_of_corr hc,hq]; cases r <;> rfl
    have hnot : r.head?≠some '-' := by
      intro he
      rw [block_blank_eq,he] at hb
      cases hb
    simp [atDocumentBoundary,atDocumentStart,atDocumentEnd,h0,hpk,h1,hnot]
  · exact nonmarker_head hpk (by decide) (by decide)
  · exact nonmarker_head hpk (by decide) (by decide)

lemma dispatch_dash {s p t : ScannerState} {q : SurfPos} {r : List Char}
    (hz : s.flowLevel=0) (hp : scanNextToken_preprocess s=.ok (some (p,'-')))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hq : q.chars='-'::r) (hb : blankHead r=true) : scanBlockEntry (adOf p)=.ok t := by
  have hf := native_outside hz hp
  have hstr := block_structural_none (c:='-') hf (marker_not_at_indicator hc hq (.inl rfl) hb) (by decide)
  have hfl := block_flow_none hf (by decide : '-'≠'[' ∧ '-'≠']' ∧ '-'≠'{' ∧ '-'≠'}' ∧ '-'≠',')
  have hcand := (block_candidate (ad_corr hc) hq (ad_noflow hf)).1
  apply actual_block hp hs hstr hfl (act:=scanBlockEntry)
  simp [scanNextToken_dispatchBlockIndicators,ad_noflow hf,hcand,hb,bind,Except.bind,pure,Except.pure]
  cases scanBlockEntry (adOf p) <;> rfl

lemma dispatch_question {s p t : ScannerState} {q : SurfPos} {r : List Char}
    (hz : s.flowLevel=0) (hp : scanNextToken_preprocess s=.ok (some (p,'?')))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hq : q.chars='?'::r) (hb : blankHead r=true) : scanKey (adOf p)=.ok t := by
  have hf := native_outside hz hp
  have hstr := block_structural_none (c:='?') hf (marker_not_at_indicator hc hq (.inr (.inl rfl)) hb) (by decide)
  have hfl := block_flow_none hf (by decide : '?'≠'[' ∧ '?'≠']' ∧ '?'≠'{' ∧ '?'≠'}' ∧ '?'≠',')
  have hcand := (block_candidate (ad_corr hc) hq (ad_noflow hf)).2.1
  apply actual_block hp hs hstr hfl (act:=scanKey)
  simp [scanNextToken_dispatchBlockIndicators,flowKeyPredecessorOk,flowKeyFollowerOk,ad_noflow hf,hcand,hb,
    bind,Except.bind,pure,Except.pure]
  cases scanKey (adOf p) <;> rfl

lemma dispatch_colon {s p t : ScannerState} {q : SurfPos} {r : List Char}
    (hz : s.flowLevel=0) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hq : q.chars=':'::r) (hb : blankHead r=true) : scanValue (adOf p)=.ok t := by
  have hf := native_outside hz hp
  have hstr := block_structural_none (c:=':') hf (marker_not_at_indicator hc hq (.inr (.inr rfl)) hb) (by decide)
  have hfl := block_flow_none hf (by decide : ':'≠'[' ∧ ':'≠']' ∧ ':'≠'{' ∧ ':'≠'}' ∧ ':'≠',')
  have hcand := (block_candidate (ad_corr hc) hq (ad_noflow hf)).2.2
  apply actual_block hp hs hstr hfl (act:=scanValue)
  simp [scanNextToken_dispatchBlockIndicators,ad_noflow hf,hcand,hb,bind,Except.bind,pure,Except.pure]
  cases scanValue (adOf p) <;> rfl

lemma scalar_dispatch {s p t : ScannerState} {c : Char}
    (hz : s.flowLevel=0) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hc : ScalarHeader c) :
    scanNextToken_dispatchContent (adOf p) c=.ok t := by
  have hf := native_outside hz hp
  have hpk := preprocess_peek_eq s p c hp
  rcases hc with rfl|rfl
  all_goals
    apply actual_content hp hs
    · exact block_structural_none hf (nonmarker_head hpk (by decide) (by decide)) (by decide)
    · exact block_flow_none hf (by decide)
    · simp [scanNextToken_dispatchBlockIndicators,ad_noflow hf,pure,Except.pure]

/-- Source payload equality gives the actual zero-depth successor without
    reconstructing cursor or token positions. -/
lemma run_content_boundary {i : String} {s p t : ScannerState} {A : Warrant} {q r : SurfPos} {c : Char}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hs : scanNextToken s=.ok (some t))
    (hd : scanNextToken_dispatchContent (adOf p) c=.ok t) (hr : ScannerSurfCorr t r) :
    AtBoundary i t A r := by
  have hz : p.flowLevel=0 := by rw [preprocess_preserves_flowLevel _ _ _ hp,h.depth]
  exact h.advance hs (by rw [surf_of_corr (prefix_input (.step path hs)) hr])
    (by rw [dispatchContent_preserves_flowLevel _ _ _ hd,adOf_flowLevel,hz])

inductive SimpleOrdinary : SurfPos → SurfPos → Prop where
  | tag {q r} : SCNsTagProperty q r → TagStop r → SimpleOrdinary q r
  | anchor {q r} : SCNsAnchorProperty q r → SimpleOrdinary q r
  | alias {q r} : SCNsAliasNode q r → TrailingEnd r → SimpleOrdinary q r
  | singleQuote {n c q r} : SCSingleQuoted n c q r → NotQuote r → TrailingEnd r → SimpleOrdinary q r
  | doubleQuote {n c q r} : SCDoubleQuoted n c q r → TrailingEnd r → SimpleOrdinary q r

lemma SimpleOrdinary.source {q r : SurfPos} (h : SimpleOrdinary q r) : Ordinary q r := by
  cases h with
  | tag h hs => exact .tag h hs
  | anchor h => exact .anchor h
  | alias h hs => exact .alias h hs
  | singleQuote h hs ht => exact .singleQuote h hs ht
  | doubleQuote h ht => exact .doubleQuote h ht




lemma colon_literal_blank {q r : SurfPos} (hl : GLit ':' q r) (hb : colonAt q=true) :
    blankHead r.chars=true := by
  cases hl with
  | mk rest col => cases rest <;> simpa [colonAt,blankHead] using hb

lemma actual_colon_receipt {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q)
    (hl : GLit ':' q r) (hb : colonAt q=true) (hs : scanNextToken s=.ok (some t)) :
    ∃ p, scanNextToken_preprocess s=.ok (some (p,':')) ∧ ScannerSurfCorr p q ∧
      scanValue (adOf p)=.ok t := by
  obtain ⟨p,c,hp,hc,hh⟩ := productive_native_landing path h (.explicitColon hl hb) hs
  have hq : q.chars=':'::r.chars := by cases hl; rfl
  have he : c=':' := by rw [hq] at hh; exact Option.some.inj hh.symm
  subst c
  exact ⟨p,hp,hc,dispatch_colon h.depth hp hs hc hq (colon_literal_blank hl hb)⟩



/-- A source plain first character is neither a dedicated content/flow
    opener nor a separated block indicator. -/
structure PlainFirstFacts (c : Char) (rest : List Char) : Prop where
  noFlow : c≠'[' ∧ c≠']' ∧ c≠'{' ∧ c≠'}' ∧ c≠','
  noDirective : c≠'%'
  noQuote : ¬ QuoteChar c
  noAnchor : c≠'&'
  noAlias : c≠'*'
  noTag : c≠'!'
  noScalar : ¬ ScalarHeader c
  attached : (c='-' ∨ c='?' ∨ c=':') → blankHead rest=false

lemma PlainFirstFacts.of_nonindicator {c : Char} {r : List Char}
    (hi : ¬isIndicatorProp c) : PlainFirstFacts c r := by
  have hn : ∀ d : Char, isIndicatorProp d → c≠d := fun d hd he => hi (he.symm ▸ hd)
  exact ⟨⟨hn '[' (by decide),hn ']' (by decide),hn '{' (by decide),hn '}' (by decide),hn ',' (by decide)⟩,
    hn '%' (by decide),fun h => h.elim (hn '"' (by decide)) (hn '\'' (by decide)),
    hn '&' (by decide),hn '*' (by decide),hn '!' (by decide),
    fun h => h.elim (hn '|' (by decide)) (hn '>' (by decide)),
    fun h => (h.elim (hn '-' (by decide)) (fun h => h.elim (hn '?' (by decide)) (hn ':' (by decide)))).elim⟩

lemma PlainFirstFacts.of_attached {c : Char} {r : List Char}
    (hc : c='-' ∨ c='?' ∨ c=':') (hb : blankHead r=false) : PlainFirstFacts c r := by
  rcases hc with rfl|rfl|rfl <;> exact ⟨by decide,by decide,by simp [QuoteChar],by decide,by decide,by decide,by simp [ScalarHeader],fun _ => hb⟩

lemma plain_first_facts {ctx : YamlContext} {q r : SurfPos} (h : SNsPlainFirst ctx q r) :
    ∃ c rest, q.chars=c::rest ∧ PlainFirstFacts c rest := by
  cases h with
  | nonIndicator c rest _ _ hi => exact ⟨c,rest,rfl,.of_nonindicator hi⟩
  | dashSafe next rest _ hg => exact ⟨'-',next::rest,rfl,.of_attached (.inl rfl) (blankHead_safe hg)⟩
  | colonSafe next rest _ hg => exact ⟨':',next::rest,rfl,.of_attached (.inr (.inr rfl)) (blankHead_safe hg)⟩
  | questionSafe next rest _ hg => exact ⟨'?',next::rest,rfl,.of_attached (.inr (.inl rfl)) (blankHead_safe hg)⟩

lemma plain_facts {n : Nat} {ctx : YamlContext} {q r : SurfPos} (h : SNsPlain n ctx q r) :
    ∃ c rest, q.chars=c::rest ∧ PlainFirstFacts c rest := by
  obtain ⟨_,hf,_⟩ := plain_steps h
  exact plain_first_facts hf

lemma plain_block_none {p : ScannerState} {q : SurfPos} {c : Char} {rest : List Char}
    (hc : ScannerSurfCorr p q) (hf : p.inFlow=false) (hq : q.chars=c::rest)
    (h : PlainFirstFacts c rest) : scanNextToken_dispatchBlockIndicators (adOf p) c=.ok none := by
  obtain ⟨hd,hk,hv⟩ := block_candidate (ad_corr hc) hq (ad_noflow hf)
  by_cases hc1 : c='-'
  · subst c
    simp [scanNextToken_dispatchBlockIndicators,ad_noflow hf,hd,h.attached (.inl rfl),pure,Except.pure]
  by_cases hc2 : c='?'
  · subst c
    simp [scanNextToken_dispatchBlockIndicators,ad_noflow hf,hk,h.attached (.inr (.inl rfl)),pure,Except.pure]
  by_cases hc3 : c=':'
  · subst c
    simp [scanNextToken_dispatchBlockIndicators,ad_noflow hf,hv,h.attached (.inr (.inr rfl)),pure,Except.pure]
  · simp [scanNextToken_dispatchBlockIndicators,hc1,hc2,hc3,pure,Except.pure]

/-- Original plain first-character evidence and the enclosing document's
    forbidden-marker certificate determine the actual plain scanner arm. -/
lemma actual_plain_scan {s p t : ScannerState} {q r : SurfPos} {c : Char} {n : Nat} {ctx : YamlContext}
    (hz : s.flowLevel=0) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hg : SNsPlain n ctx q r) (hfree : SForbiddenFree q r) :
    scanPlainScalar (adOf p)=.ok t := by
  obtain ⟨d,rest,hq,hf⟩ := plain_facts hg
  have hh : q.chars.head?=some c := (peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq s p c hp)
  rw [hq] at hh
  have he : d=c := Option.some.inj hh
  subst d
  have hnf := native_outside hz hp
  have hm := boundary_false hc (forbidden_head hfree (plain_strict_any hg))
  have hstr := block_structural_none hnf hm hf.noDirective
  have hfl := block_flow_none hnf hf.noFlow
  have hbl := plain_block_none hc hnf hq hf
  have hd := actual_content hp hs hstr hfl hbl
  exact (native_block_plain hf.noQuote hf.noAnchor hf.noAlias hf.noTag hf.noScalar hd).2


lemma run_actual_node_plain {i : String} {s t : ScannerState} {A : Warrant} {o : Owner} {q r e : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (ha : A o) (hc : Custody o q)
    (hg : SNsPlainMultiLine o.floor .flowOut q r) (hcomment : SSLComments r e)
    (hfollow : OwnerFollow o.floor e) (hfree : SForbiddenFree q r) (hs : scanNextToken s=.ok (some t)) :
    AtBoundary i t A r := by
  obtain ⟨p,c,hp,hcorr,hh⟩ := productive_native_landing path h (.nodePlain ha hc hg hcomment hfollow) hs
  exact run_plain_atom path h ha hc hg hcomment hfollow hcorr hp hs hfree
    (actual_plain_scan h.depth hp hs hcorr (ctx:=.flowOut) hg hfree)

open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar (SafeEnd)
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarBlockSuccessfulPart

lemma seq_source_head_strict {n : Nat} {ctx : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TFlowSequence n ctx q r ev) : q.chars.head?=some '[' ∧ r.chars.length<q.chars.length := by
  exact match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 => by
    have h1' := (gopt_suffix (fun _ _ => sSeparate_suffix) h1).length_le
    have h2' := (glit_suffix h2).length_le
    cases h0; constructor; rfl; simp_all; omega
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 => by
    have h1' := (gopt_suffix (fun _ _ => sSeparate_suffix) h1).length_le
    have h2' := (tFlowSeqEntries_suffix h2).length_le
    have h3' := (glit_suffix h3).length_le
    cases h0; constructor; rfl; simp_all; omega

lemma map_source_head_strict {n : Nat} {ctx : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TFlowMapping n ctx q r ev) : q.chars.head?=some '{' ∧ r.chars.length<q.chars.length := by
  exact match h with
  | .empty _ _ _ _ _ _ h0 h1 h2 => by
    have h1' := (gopt_suffix (fun _ _ => sSeparate_suffix) h1).length_le
    have h2' := (glit_suffix h2).length_le
    cases h0; constructor; rfl; simp_all; omega
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3 => by
    have h1' := (gopt_suffix (fun _ _ => sSeparate_suffix) h1).length_le
    have h2' := (tFlowMapEntries_suffix h2).length_le
    have h3' := (glit_suffix h3).length_le
    cases h0; constructor; rfl; simp_all; omega

inductive FlowOrdinary : SurfPos → SurfPos → Prop where
  | seq {n ctx q r ev} : TFlowSequence n ctx q r ev → inside ctx=false → SafeEnd r → TrailingEnd r → FlowOrdinary q r
  | map {n ctx q r ev} : TFlowMapping n ctx q r ev → inside ctx=false → SafeEnd r → TrailingEnd r → FlowOrdinary q r

lemma FlowOrdinary.source {q r : SurfPos} (h : FlowOrdinary q r) : Ordinary q r := by
  cases h with
  | seq h h1 h2 h3 => exact .flowSeq h h1 h2 h3
  | map h h1 h2 h3 => exact .flowMap h h1 h2 h3

lemma FlowOrdinary.head_strict {q r : SurfPos} (h : FlowOrdinary q r) :
    (q.chars.head?=some '[' ∨ q.chars.head?=some '{') ∧ r.chars.length<q.chars.length := by
  cases h with
  | seq h _ _ _ => exact ⟨.inl (seq_source_head_strict h).1,(seq_source_head_strict h).2⟩
  | map h _ _ _ => exact ⟨.inr (map_source_head_strict h).1,(map_source_head_strict h).2⟩


lemma simple_ordinary_receipt {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    (path : ScanPrefix i s) (h : AtBoundary i s A q) (ho : SimpleOrdinary q r)
    (hs : scanNextToken s=.ok (some t)) :
    ∃ p c, scanNextToken_preprocess s=.ok (some (p,c)) ∧ ScannerSurfCorr p q ∧
      scanNextToken_dispatchContent (adOf p) c=.ok t ∧ ScannerSurfCorr t r ∧ c≠'|' ∧ c≠'>' := by
  obtain ⟨p,c,hp,hc,hhead⟩ := productive_native_landing path h (.ordinary ho.source) hs
  cases ho with
  | tag hg hstop =>
    have he : c='!' := by obtain ⟨_,_,rfl⟩ := tag_head hg; simpa using hhead.symm
    subst c
    have hd := L4YAML.Tests.Guards.GrammarTapeTag.native_tag_dispatch hp hs
    have hpk : (adOf p).peek?=some '!' := by rw [adOf_peek]; exact preprocess_peek_eq s p '!' hp
    exact ⟨p,_,hp,hc,hd,(native_tag_span (ad_corr hc) hpk hg hstop hd).1,by decide,by decide⟩
  | anchor hg =>
    have he : c='&' := by obtain ⟨_,_,rfl⟩ := anchor_head hg; simpa using hhead.symm
    subst c
    have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
    have hpk : (adOf p).peek?=some '&' := by rw [adOf_peek]; exact preprocess_peek_eq s p '&' hp
    exact ⟨p,_,hp,hc,hd,(native_anchor_span (ad_corr hc) hpk hg hd).1,by decide,by decide⟩
  | alias hg _ =>
    have he : c='*' := by obtain ⟨_,_,rfl⟩ := alias_head hg; simpa using hhead.symm
    subst c
    have hd := L4YAML.Tests.Guards.GrammarTapeAlias.native_alias_dispatch hp hs
    have hpk : (adOf p).peek?=some '*' := by rw [adOf_peek]; exact preprocess_peek_eq s p '*' hp
    exact ⟨p,_,hp,hc,hd,(native_alias_span (ad_corr hc) hpk hg hd).1,by decide,by decide⟩
  | singleQuote hg hstop _ =>
    have hq : q.chars.head?=some '\'' := by cases hg; cases ‹GLit '\'' q _›; rfl
    have he := Option.some.inj (hhead.symm.trans hq); subst c
    have hd := successful_quote_dispatch hp (.inr rfl) hs
    have hpk : (adOf p).peek?=some '\'' := by rw [adOf_peek]; exact preprocess_peek_eq s p '\'' hp
    exact ⟨p,_,hp,hc,hd,(dispatch_quote_span (ad_corr hc) hpk (.single hg hstop) hd).1,by decide,by decide⟩
  | doubleQuote hg _ =>
    have hq : q.chars.head?=some '"' := by cases hg; cases ‹GLit '"' q _›; rfl
    have he := Option.some.inj (hhead.symm.trans hq); subst c
    have hd := successful_quote_dispatch hp (.inl rfl) hs
    have hpk : (adOf p).peek?=some '"' := by rw [adOf_peek]; exact preprocess_peek_eq s p '"' hp
    exact ⟨p,_,hp,hc,hd,(dispatch_quote_span (ad_corr hc) hpk (.double hg) hd).1,by decide,by decide⟩

lemma actual_plain_receipt {s p t : ScannerState} {q r : SurfPos} {c : Char} {n : Nat} {ctx : YamlContext}
    (hz : s.flowLevel=0) (hp : scanNextToken_preprocess s=.ok (some (p,c)))
    (hs : scanNextToken s=.ok (some t)) (hc : ScannerSurfCorr p q)
    (hg : SNsPlain n ctx q r) (hfree : SForbiddenFree q r) :
    ∃ d, d=c ∧ scanNextToken_dispatchContent (adOf p) d=.ok t ∧ scanPlainScalar (adOf p)=.ok t ∧ d≠'|' ∧ d≠'>' := by
  obtain ⟨d,rest,hq,hf⟩ := plain_facts hg
  have hh : q.chars.head?=some c := (peek_eq_head_of_corr hc).symm.trans (preprocess_peek_eq s p c hp)
  rw [hq] at hh
  have he : d=c := Option.some.inj hh
  subst d
  have hnf := native_outside hz hp
  have hm := boundary_false hc (forbidden_head hfree (plain_strict_any hg))
  have hstr := block_structural_none hnf hm hf.noDirective
  have hfl := block_flow_none hnf hf.noFlow
  have hbl := plain_block_none hc hnf hq hf
  have hd := actual_content hp hs hstr hfl hbl
  exact ⟨c,rfl,hd,(native_block_plain hf.noQuote hf.noAnchor hf.noAlias hf.noTag hf.noScalar hd).2,
    fun he => hf.noScalar (.inl he),fun he => hf.noScalar (.inr he)⟩

end L4YAML.Tests.Guards.GrammarLicensedDispatch
