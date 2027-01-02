module
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalBodyRun
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutStreamPlan

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarLicensedExecution L4YAML.Tests.Guards.GrammarLicensedBodyCursor
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerLicense
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockCustody
open L4YAML.Tests.Guards.GrammarAtomicPlan L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarJournalSchedule
namespace L4YAML.Tests.Guards.GrammarJournalStreamPlan

/-- The stream retains the original document readiness flag. A body can
    start only at the fresh native root; after a completed body a real
    document separator must reset that root before another bare body. -/
inductive RStreamPlan : Bool → Bool → SurfPos → SurfPos → List Event → Prop where
  | nil {ready q} : RStreamPlan ready false q q []
  | trivia {ready pending q r f ev} : r.chars <:+ q.chars → skipSep q=skipSep r → AtLine r →
      RStreamPlan ready pending r f ev → RStreamPlan ready pending q f ev
  | begin {ready q f ev} : RStreamPlan ready true q f ev → RStreamPlan ready false q f (.beginDocument::ev)
  | directive {ready q r f ev ev2} : TLDirective q r ev → q.col=0 →
      RStreamPlan false true r f ev2 → RStreamPlan ready true q f (ev++ev2)
  | start {ready q r f ev} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true →
      RStreamPlan true false r f ev → RStreamPlan ready false q f (.beginDocument::ev)
  | startSilent {ready q r f ev} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true →
      RStreamPlan true false r f ev → RStreamPlan ready true q f ev
  | finish {ready q r f ev} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true →
      RStreamPlan true false r f ev → RStreamPlan ready false q f (.endDocument::ev)
  | body {q r f ev ev2} : TLBareDocument q r ev → Completed (RootEnv q) none q r ev →
      RStreamPlan false false r f ev2 → RStreamPlan true false q f (ev++ev2)
  | forget {pending q f ev} : RStreamPlan false pending q f ev → RStreamPlan true pending q f ev

lemma weaken_ready {ready pending : Bool} {q f : SurfPos} {ev : List Event}
    (h : RStreamPlan false pending q f ev) : RStreamPlan ready pending q f ev := by
  cases ready
  · exact h
  · exact .forget h

lemma directive_end {q r : SurfPos} (h : SLDirective q r) : AtLine r := by
  cases h <;> exact sslcomments_atLine (by assumption)

lemma directive_col {q r : SurfPos} (h : SLDirective q r) (ha : AtLine q) : q.col=0 := by
  rcases ha with hq|hq
  · exact hq
  · cases h <;> simp at hq

lemma directives_tail_end {q r : SurfPos} {ev : List Event}
    (h : TStar TLOtherDirective q r ev) (ha : AtLine q) : AtLine r := by
  induction h with
  | nil => exact ha
  | cons _ _ _ _ _ hd _ ih => exact ih (directive_end hd.1.1)

lemma add_directives_tail {ready : Bool} {q r f : SurfPos} {ev ev2 : List Event}
    (h : TStar TLOtherDirective q r ev) (ha : AtLine q) (ht : RStreamPlan false true r f ev2) : RStreamPlan ready true q f (ev++ev2) := by
  induction h generalizing ready with
  | nil => exact weaken_ready ht
  | cons _ _ _ ev1 evTail hd _ ih => simpa [List.append_assoc] using RStreamPlan.directive (ev:=ev1) (ev2:=evTail++ev2) hd.1 (directive_col hd.1.1 ha) (ih (ready:=false) (directive_end hd.1.1) ht)

lemma add_directives {ready : Bool} {q r f : SurfPos} {ev ev2 : List Event}
    (h : TLDirectiveRun q r ev) (ha : AtLine q) (ht : RStreamPlan false true r f ev2) : RStreamPlan ready true q f (ev++ev2) := by
  cases h with
  | plain _ _ _ hp =>
    cases hp with | mk _ _ _ ev1 evTail hd hr => simpa [List.append_assoc] using RStreamPlan.directive (ready:=ready) (ev:=ev1) (ev2:=evTail++ev2) hd.1 (directive_col hd.1.1 ha) (add_directives_tail (ready:=false) hr (directive_end hd.1.1) ht)
  | yaml _ _ _ _ ev1 evMid evTail h1 h2 h3 =>
    simpa [List.append_assoc] using add_directives_tail (ready:=ready) (ev2:=evMid++(evTail++ev2)) h1 ha (RStreamPlan.directive (ready:=false) (ev:=evMid) (ev2:=evTail++ev2) h2.1 (directive_col h2.1.1 (directives_tail_end h1 ha)) (add_directives_tail (ready:=false) h3 (directive_end h2.1.1) ht))

lemma add_explicit_body {q r f : SurfPos} {ev ev2 : List Event} (h : TLExplicitBody q r ev)
    (hf : DocFollow (skipSep r)) (ht : RStreamPlan false false r f ev2) : RStreamPlan true false q f (ev++ev2) := by
  cases h with
  | left _ _ _ hb => exact .body hb (original_document_schedule hb hf) ht
  | right _ _ _ he =>
    cases he with
    | mk _ _ _ _ _ h1 hc =>
      have hpos := hc.1
      have hs := h1.1
      cases hs
      simp only [h1.2,hc.2,List.nil_append]
      exact .trivia (sslComments_suffix hpos) (sslComments_skip hpos) (sslcomments_atLine hpos) (.forget ht)

lemma add_explicit_doc {ready : Bool} {q r f : SurfPos} {ev ev2 : List Event}
    (h : TLExplicitDocument q r ev) (hf : DocFollow (skipSep r))
    (ht : RStreamPlan false false r f ev2) : RStreamPlan ready false q f (ev++ev2) := by
  cases h with
  | withContent _ m _ _ hm hb =>
    have hcol : m.col≠0 := by cases hm; simp
    exact .start hm (explicit_blank hb hcol) (add_explicit_body hb hf ht)

lemma add_any_doc {q r f : SurfPos} {ev ev2 : List Event} (h : TLAnyDocument q r ev) (ha : AtLine q)
    (hf : DocFollow (skipSep r)) (ht : RStreamPlan false false r f ev2) : RStreamPlan true false q f (ev++ev2) := by
  cases h with
  | bare _ _ _ hb => exact .body hb (original_document_schedule hb hf) ht
  | explicit _ _ _ he => exact add_explicit_doc he hf ht
  | directive _ _ _ hd =>
    cases hd with
    | mk _ _ s₂ _ _ _ hr hm hb =>
      have hcol : s₂.col≠0 := by cases hm; simp
      exact .begin (by simpa [List.append_assoc] using add_directives (ready:=true) hr ha (.startSilent hm (explicit_blank hb hcol) (add_explicit_body hb hf ht)))

lemma add_suffix {ready : Bool} {q r f : SurfPos} {ev ev2 : List Event}
    (h : TLDocumentSuffix q r ev) (ht : RStreamPlan true false r f ev2) : RStreamPlan ready false q f (ev++ev2) := by
  cases h with
  | mk _ m _ hm hc =>
    have hcol : m.col≠0 := by cases hm; simp
    exact .finish hm (comments_blank hc hcol) (.trivia (sslComments_suffix hc) (sslComments_skip hc) (sslcomments_atLine hc) ht)

lemma explicit_body_end {q r : SurfPos} {ev : List Event} (h : TLExplicitBody q r ev) : AtLine r := by
  rcases body_cases h with hb|⟨hc,_⟩
  · cases hb; exact end_node (by assumption)
  · exact sslcomments_atLine hc
lemma explicit_end {q r : SurfPos} {ev : List Event} (h : TLExplicitDocument q r ev) : AtLine r := by
  cases h; exact explicit_body_end (by assumption)
lemma any_end {q r : SurfPos} {ev : List Event} (h : TLAnyDocument q r ev) : AtLine r := by
  cases h with
  | bare _ _ _ hb => cases hb; exact end_node (by assumption)
  | explicit _ _ _ he => exact explicit_end he
  | directive _ _ _ hd => cases hd; exact explicit_body_end (by assumption)

lemma chain_stream {ready : Bool} {q r : SurfPos} {ev : List Event} (h : Chain ready q r ev)
    (hf : r.chars=[]) (ha : AtLine q) : RStreamPlan ready false q r ev := by
  induction h with
  | nil => exact .nil
  | skip _ _ _ _ _ hc _ ih => exact .trivia (slComment_suffix hc) (slComment_skip hc) (slcomment_atLine hc) (ih hf (slcomment_atLine hc))
  | suffix _ _ m _ _ _ hs _ ih =>
    have he : AtLine m := by cases hs; exact sslcomments_atLine (by assumption)
    exact add_suffix hs (ih hf he)
  | explicit _ _ _ _ _ _ hx ht ih => exact add_explicit_doc hx (chain_follow ht rfl hf) (ih hf (explicit_end hx))
  | doc _ _ _ _ _ hd ht ih => exact add_any_doc hd ha (chain_follow ht rfl hf) (ih hf (any_end hd))

lemma prepend_comments {ready : Bool} {q r f : SurfPos} {ev : List Event} (h : GStar SLComment q r)
    (ht : RStreamPlan ready false r f ev) : RStreamPlan ready false q f ev := by
  induction h with
  | nil => exact ht
  | cons _ _ _ hc _ ih => exact .trivia (slComment_suffix hc) (slComment_skip hc) (slcomment_atLine hc) (ih ht)

lemma original_scheduled_stream {i : String} {ev : List Event} (h : TraceOf i ev) :
    ∃ col, RStreamPlan true false (behindMark i.toList) ⟨[],col⟩ ev := by
  obtain ⟨col,ht⟩ := h
  obtain ⟨s₀,hpre,k⟩ := stream_chain ht
  have hch := k (.nil false _)
  have hm := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  -- Chain begins with its real first document readiness.
  exact ⟨col,prepend_comments hm (chain_stream (by simpa using hch) rfl (line_comments_atLine hm (.inl (by unfold behindMark; split <;> rfl))))⟩

end L4YAML.Tests.Guards.GrammarJournalStreamPlan
