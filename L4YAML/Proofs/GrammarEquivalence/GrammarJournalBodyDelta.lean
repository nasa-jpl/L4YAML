module
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalLayoutEntry
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalKeyProgram
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalScheduleNative

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.AnchorReplay
open L4YAML.Tests.Guards.GrammarAnchorJournal
open L4YAML.Tests.Guards.GrammarJournalNativeFlow
open L4YAML.Tests.Guards.GrammarJournalFlow L4YAML.Tests.Guards.GrammarJournalFlowNext
open L4YAML.Tests.Guards.GrammarBlockKeySource (tag_strict anchor_strict alias_strict)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Action Need After)
open L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Tests.Guards.GrammarLicensedDispatch L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarOuterTrailing L4YAML.Tests.Guards.GrammarDocumentEndCut
open L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
namespace L4YAML.Tests.Guards.GrammarJournalBodyDelta

lemma quiet_head {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hs : scanNextToken s=.ok (some t))
    (ha : c≠'&') (hd : c≠'-') (he : c≠'.') : JournalDelta s t [] :=
  quiet_delta (quiet_register hp hs ha (nonmarker_head (preprocess_peek_eq _ _ _ hp) hd he))

lemma anchor_delta {s p t : ScannerState} {q r : SurfPos}
    (hp : scanNextToken_preprocess s=.ok (some (p,'&'))) (hs : scanNextToken s=.ok (some t))
    (hc : ScannerSurfCorr p q) (h : SCNsAnchorProperty q r) :
    JournalDelta s t (anchorEvents (span q r)) := by
  have hd := L4YAML.Tests.Guards.GrammarTapeAnchor.native_anchor_dispatch hp hs
  intro env ha
  rw [(name_anchor_event (ad_corr hc) h).1]
  exact covered_push ha ((dispatch_amp_exact (adOf p) t hd).trans
    (congrArg (fun arr => arr.push (nativeName (adOf p))) (prepared_anchors hp)))

inductive SimpleEvents : SurfPos → SurfPos → List Event → Prop where
  | tag {q r} : SCNsTagProperty q r → TagStop r → SimpleEvents q r (tagEvents (span q r))
  | anchor {q r} : SCNsAnchorProperty q r → SimpleEvents q r (anchorEvents (span q r))
  | alias {q r} : SCNsAliasNode q r → TrailingEnd r → SimpleEvents q r (aliasEvents (span q r))
  | single {n c q r} : SCSingleQuoted n c q r → NotQuote r → TrailingEnd r → SimpleEvents q r []
  | double {n c q r} : SCDoubleQuoted n c q r → TrailingEnd r → SimpleEvents q r []

lemma SimpleEvents.source {q r : SurfPos} {ev : List Event} (h : SimpleEvents q r ev) : SimpleOrdinary q r := by
  cases h with
  | tag h hs => exact .tag h hs
  | anchor h => exact .anchor h
  | alias h ht => exact .alias h ht
  | single h hn ht => exact .singleQuote h hn ht
  | double h ht => exact .doubleQuote h ht

lemma simple_delta {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (h : SimpleEvents q r ev)
    (hs : scanNextToken s=.ok (some t)) : JournalDelta s t ev := by
  obtain ⟨p,c,hp,hc,hbyte⟩ := productive_native_landing path hb (.ordinary h.source.source) hs
  cases h with
  | tag h _ =>
    have he : c='!' := by obtain ⟨_,_,rfl⟩ := tag_head h; simpa using hbyte.symm
    subst c
    exact tag_delta (quiet_register hp hs (by decide) (nonmarker_head (preprocess_peek_eq _ _ _ hp) (by decide) (by decide)))
  | anchor h =>
    have he : c='&' := by obtain ⟨_,_,rfl⟩ := anchor_head h; simpa using hbyte.symm
    subst c
    exact anchor_delta hp hs hc h
  | alias h _ =>
    have he : c='*' := by obtain ⟨_,_,rfl⟩ := alias_head h; simpa using hbyte.symm
    subst c
    exact alias_delta (quiet_register hp hs (by decide) (nonmarker_head (preprocess_peek_eq _ _ _ hp) (by decide) (by decide)))
  | single h _ _ =>
    have he : c='\'' := by cases h; cases ‹GLit '\'' q _›; simpa using hbyte.symm
    subst c
    exact quiet_head hp hs (by decide) (by decide) (by decide)
  | double h _ =>
    have he : c='"' := by cases h; cases ‹GLit '"' q _›; simpa using hbyte.symm
    subst c
    exact quiet_head hp hs (by decide) (by decide) (by decide)

lemma seq_open_delta {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    {n : Nat} {c : YamlContext} {ev : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (h : TFlowSequence n c q r ev)
    (he : L4YAML.Tests.Guards.GrammarOwnedColonGrammar.SafeEnd r) (ht : TrailingEnd r)
    (hctx : GrammarContextTape.inside c=false) (hs : scanNextToken s=.ok (some t)) : JournalDelta s t [] := by
  obtain ⟨p,ch,hp,hc,hh⟩ := productive_native_landing path hb (.ordinary (.flowSeq h hctx he ht)) hs
  have hch : q.chars.head?=some '[' := by cases h <;> cases ‹GLit '[' q _› <;> rfl
  have e : ch='[' := Option.some.inj (hh.symm.trans hch)
  subst ch
  exact quiet_head hp hs (by decide) (by decide) (by decide)

lemma map_open_delta {i : String} {s t : ScannerState} {A : Warrant} {q r : SurfPos}
    {n : Nat} {c : YamlContext} {ev : List Event}
    (path : ScanPrefix i s) (hb : AtBoundary i s A q) (h : TFlowMapping n c q r ev)
    (he : L4YAML.Tests.Guards.GrammarOwnedColonGrammar.SafeEnd r) (ht : TrailingEnd r)
    (hctx : GrammarContextTape.inside c=false) (hs : scanNextToken s=.ok (some t)) : JournalDelta s t [] := by
  obtain ⟨p,ch,hp,hc,hh⟩ := productive_native_landing path hb (.ordinary (.flowMap h hctx he ht)) hs
  have hch : q.chars.head?=some '{' := by cases h <;> cases ‹GLit '{' q _› <;> rfl
  have e : ch='{' := Option.some.inj (hh.symm.trans hch)
  subst ch
  exact quiet_head hp hs (by decide) (by decide) (by decide)

lemma plain_delta {s p t : ScannerState} {c : Char}
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hd : scanPlainScalar (adOf p)=.ok t) :
    JournalDelta s t [] := quiet_delta ((scanPlainScalar_da _ _ hd).trans (prepared_anchors hp))

lemma significant_strict {n : Nat} {q r : SurfPos} {a k : List Bool} {u v : Role} {ev : List Event}
    (h : Significant n q r a k u v ev) : r.chars.length<q.chars.length := by
  cases h with
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h; simp
  | neutral h _ hn =>
    cases h with
    | sep _ => exact (hn rfl).elim
    | plain h _ _ => exact plain_strict_any h
    | quotedSingle h _ _ =>
      cases h with
      | mk _ _ _ ho ht hc =>
        have h₁ := (snbSingleText_suffix ht).length_le
        have h₂ := (glit_suffix hc).length_le
        cases ho <;> simp_all <;> omega
    | quotedDouble h _ =>
      cases h with
      | mk _ _ _ ho ht hc =>
        have h₁ := (snbDoubleText_suffix ht).length_le
        have h₂ := (glit_suffix hc).length_le
        cases ho <;> simp_all <;> omega
    | tag h _ => exact tag_strict h
    | anchor h => exact anchor_strict h
    | alias h _ => exact alias_strict h
    | question h _ | colon h _ | gluedColon h | comma h => cases h; simp

lemma layout_empty_at_end {i : String} {s : ScannerState} {f : SurfPos} {ev : List Event}
    (h : JournalLayout i s f ev) (he : skipSep (surf i s)=skipSep f) : ev=[] := by
  obtain ⟨n,q,u,v,hi,hq,hsub,hw,hr,hreal,ht⟩ := h
  have hskip := (gstar_sswhite_skip hw).trans he
  rcases next ht hq with ⟨_,_,_,hev⟩|⟨r,k,x,now,later,_,_,hfrag,hrest⟩
  · exact hev
  · have hlt := significant_strict hfrag
    have htail := (GrammarFlowLayout.path_suffix (tape_path hrest)).length_le
    have hs := (skip_suffix false f.chars f.col).length_le
    change (skipSep f).chars.length≤f.chars.length at hs
    rw [←hskip] at hs
    omega

end L4YAML.Tests.Guards.GrammarJournalBodyDelta
