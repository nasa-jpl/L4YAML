module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPropertySchedule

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
open L4YAML.Tests.Guards.GrammarBlockPropertySchedule
namespace L4YAML.Tests.Guards.GrammarBlockPropertyStreamPlan

/-- The stream retains the original document readiness flag. A body can
    start only at the fresh native root; after a completed body a real
    document separator must reset that root before another bare body. -/
inductive RStreamPlan : Bool → SurfPos → SurfPos → Prop where
  | nil {ready q} : RStreamPlan ready q q
  | trivia {ready q r f} : r.chars <:+ q.chars → skipSep q=skipSep r → AtLine r → RStreamPlan ready r f → RStreamPlan ready q f
  | directive {ready q r f} : SLDirective q r → q.col=0 → RStreamPlan false r f → RStreamPlan ready q f
  | start {ready q r f} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → RStreamPlan true r f → RStreamPlan ready q f
  | finish {ready q r f} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → RStreamPlan true r f → RStreamPlan ready q f
  | body {q r f ev} : TLBareDocument q r ev → Completed (RootEnv q) none q r → DocFollow (skipSep r) → RStreamPlan false r f → RStreamPlan true q f
  | forget {q f} : RStreamPlan false q f → RStreamPlan true q f

lemma weaken_ready {ready : Bool} {q f : SurfPos} (h : RStreamPlan false q f) :
    RStreamPlan ready q f := by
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

lemma add_directives_tail {ready : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TStar TLOtherDirective q r ev) (ha : AtLine q) (ht : RStreamPlan false r f) : RStreamPlan ready q f := by
  induction h generalizing ready with
  | nil => exact weaken_ready ht
  | cons _ _ _ _ _ hd _ ih => exact .directive hd.1.1 (directive_col hd.1.1 ha) (ih (directive_end hd.1.1) ht)

lemma add_directives {ready : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TLDirectiveRun q r ev) (ha : AtLine q) (ht : RStreamPlan false r f) : RStreamPlan ready q f := by
  cases h with
  | plain _ _ _ hp =>
    cases hp with | mk _ _ _ _ _ hd hr => exact .directive hd.1.1 (directive_col hd.1.1 ha) (add_directives_tail hr (directive_end hd.1.1) ht)
  | yaml _ _ _ _ _ _ _ h1 h2 h3 =>
    exact add_directives_tail h1 ha (.directive h2.1.1 (directive_col h2.1.1 (directives_tail_end h1 ha)) (add_directives_tail h3 (directive_end h2.1.1) ht))

lemma add_explicit_body {q r f : SurfPos} {ev : List Event} (h : TLExplicitBody q r ev)
    (hf : DocFollow (skipSep r)) (ht : RStreamPlan false r f) : RStreamPlan true q f := by
  rcases body_cases h with hb|⟨hc,_⟩
  · exact .body hb (original_document_schedule hb hf) hf ht
  · exact .trivia (sslComments_suffix hc) (sslComments_skip hc) (sslcomments_atLine hc) (.forget ht)

lemma add_explicit_doc {ready : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TLExplicitDocument q r ev) (hf : DocFollow (skipSep r))
    (ht : RStreamPlan false r f) : RStreamPlan ready q f := by
  cases h with
  | withContent _ m _ _ hm hb =>
    have hcol : m.col≠0 := by cases hm; simp
    exact .start hm (explicit_blank hb hcol) (add_explicit_body hb hf ht)

lemma add_any_doc {q r f : SurfPos} {ev : List Event} (h : TLAnyDocument q r ev) (ha : AtLine q)
    (hf : DocFollow (skipSep r)) (ht : RStreamPlan false r f) : RStreamPlan true q f := by
  cases h with
  | bare _ _ _ hb => exact .body hb (original_document_schedule hb hf) hf ht
  | explicit _ _ _ he => exact add_explicit_doc he hf ht
  | directive _ _ _ hd =>
    cases hd with
    | mk _ _ s₂ _ _ _ hr hm hb =>
      have hcol : s₂.col≠0 := by cases hm; simp
      exact add_directives hr ha (.start hm (explicit_blank hb hcol) (add_explicit_body hb hf ht))

lemma add_suffix {ready : Bool} {q r f : SurfPos} {ev : List Event}
    (h : TLDocumentSuffix q r ev) (ht : RStreamPlan true r f) : RStreamPlan ready q f := by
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
    (hf : r.chars=[]) (ha : AtLine q) : RStreamPlan ready q r := by
  induction h with
  | nil => exact .nil
  | skip _ _ _ _ _ hc _ ih => exact .trivia (slComment_suffix hc) (slComment_skip hc) (slcomment_atLine hc) (ih hf (slcomment_atLine hc))
  | suffix _ _ m _ _ _ hs _ ih =>
    have he : AtLine m := by cases hs; exact sslcomments_atLine (by assumption)
    exact add_suffix hs (ih hf he)
  | explicit _ _ _ _ _ _ hx ht ih => exact add_explicit_doc hx (chain_follow ht rfl hf) (ih hf (explicit_end hx))
  | doc _ _ _ _ _ hd ht ih => exact add_any_doc hd ha (chain_follow ht rfl hf) (ih hf (any_end hd))

lemma prepend_comments {ready : Bool} {q r f : SurfPos} (h : GStar SLComment q r)
    (ht : RStreamPlan ready r f) : RStreamPlan ready q f := by
  induction h with
  | nil => exact ht
  | cons _ _ _ hc _ ih => exact .trivia (slComment_suffix hc) (slComment_skip hc) (slcomment_atLine hc) (ih ht)

lemma original_scheduled_stream {i : String} {ev : List Event} (h : TraceOf i ev) :
    ∃ col, RStreamPlan true (behindMark i.toList) ⟨[],col⟩ := by
  obtain ⟨col,ht⟩ := h
  obtain ⟨s₀,hpre,k⟩ := stream_chain ht
  have hch := k (.nil false _)
  have hm := L4YAML.Tests.Guards.OwedSeedClosure.seed_mark _ _ _ _ hpre hch rfl
  -- Chain begins with its real first document readiness.
  exact ⟨col,prepend_comments hm (chain_stream hch rfl (line_comments_atLine hm (.inl (by unfold behindMark; split <;> rfl))))⟩

end L4YAML.Tests.Guards.GrammarBlockPropertyStreamPlan
