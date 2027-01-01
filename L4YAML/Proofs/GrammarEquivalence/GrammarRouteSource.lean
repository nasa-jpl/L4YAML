module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRouteAtoms

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant add)
namespace L4YAML.Tests.Guards.GrammarRoute

lemma sep {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} (h : SSeparate n c q r) : LocalPlan A q r :=
  Run.trivia (sSeparate_suffix h) (sep_skip h) (sep_shape h)
lemma comments {A : Warrant} {q r : SurfPos} (h : SSLComments q r) : LocalPlan A q r :=
  Run.trivia (sslComments_suffix h) (sslComments_skip h) (sslComments_shape h)
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram
lemma startSep {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SSeparate n c q r) : Run A A q r .start .start :=
  ⟨sSeparate_suffix h,fun route _ pos hb gate _ _ hm _ =>
    ⟨_,route,pos,hb.trivia (sep_skip h),gate.step (sep_shape h),GrammarEntryMeasure.Ready.suffix hm.1 (sSeparate_suffix h),
      StreamAdjacent.before_trivia hm.2 (sep_skip h)⟩⟩

lemma finish_properties {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (he : SafeEnd r) : Run A A q r .ready .start := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => exact Run.property (.tag ht.1 (safeTag ht.1 he)) (tag_property ht.1)
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ha =>
        have htag := Run.ordinary (A:=A) (.tag ht.1 (safeTag ht.1 (safeSep hs.1)))
        have hank := Run.property (A:=A) (.anchor ha.1) (anchor_property ha.1)
        exact join htag (join (sep hs.1) hank)
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact Run.property (.anchor ha.1) (anchor_property ha.1)
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ht =>
        have hank := Run.ordinary (A:=A) (.anchor ha.1)
        have htag := Run.property (A:=A) (.tag ht.1 (safeTag ht.1 he)) (tag_property ht.1)
        exact join hank (join (sep hs.1) htag)

lemma plan_properties {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (he : SafeEnd r) : LocalPlan A q r := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => exact Run.ordinary (.tag ht.1 (safeTag ht.1 he))
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ha =>
        have htag := Run.ordinary (A:=A) (.tag ht.1 (safeTag ht.1 (safeSep hs.1)))
        have hank := Run.ordinary (A:=A) (.anchor ha.1)
        exact join htag (join (sep hs.1) hank)
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact Run.ordinary (A:=A) (.anchor ha.1)
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ht =>
        have hank := Run.ordinary (A:=A) (.anchor ha.1)
        have htag := Run.ordinary (A:=A) (.tag ht.1 (safeTag ht.1 he))
        exact join hank (join (sep hs.1) htag)

lemma plan_sepProps {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) q r ev) (he : SafeEnd r) : LocalPlan A q r := by
  cases h with
  | none => exact Run.nil
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hs hp => exact join (sep hs.1) (plan_properties hp he)
lemma plan_propsSep {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) q r ev) : LocalPlan A q r := by
  cases h with
  | none => exact Run.nil
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hp hs => exact join (plan_properties hp (safeSep hs.1)) (sep hs.1)

lemma content_value {A : Warrant} {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowContent o.floor .flowOut q r ev) (hcu : Custody o q) (ha : A o) (hc : SSLComments r e) (hf : OwnerFollow o.floor e) : StartPlan A q r := by
  cases h with
  | plain _ _ _ _ h => exact Run.nodePlain ha hcu h hc hf
  | flowSeq _ _ _ _ _ h => exact start_run <| Run.ordinary (.flowSeq h rfl (safeComments hc) (sslcomments_trailing hc))
  | flowMap _ _ _ _ _ h => exact start_run <| Run.ordinary (.flowMap h rfl (safeComments hc) (sslcomments_trailing hc))
  | singleQ _ _ _ _ h => exact start_run <| Run.ordinary (.singleQuote h (safeSingle h (safeComments hc)) (sslcomments_trailing hc))
  | doubleQ _ _ _ _ h => exact start_run <| Run.ordinary (.doubleQuote h (sslcomments_trailing hc))

lemma flow_value {A : Warrant} {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowNode o.floor .flowOut q r ev) (hcu : Custody o q) (ha : A o) (hc : SSLComments r e) (hf : OwnerFollow o.floor e) : StartPlan A q r := by
  cases h with
  | alias _ _ _ _ _ h => exact start_run <| Run.ordinary (.alias h.1 (sslcomments_trailing hc))
  | content _ _ _ _ _ h => exact content_value h hcu ha hc hf
  | propsContent _ _ _ _ _ _ _ _ hp hs _ h =>
    exact start_run <| join (finish_properties hp (safeSep hs)) (join (startSep hs) (content_value h (custody_step hcu (.propertiesSep hp hs)) ha hc hf))
  | propsEmpty _ _ _ _ _ hp => exact start_run <| plan_properties hp (safeComments hc)

lemma enterQuestion {A : Warrant} {q r : SurfPos} (hl : GLit '?' q r) (hq : BlockQuestionAt r) :
    Run A (add A (.explicitKey q)) q r .entry .armed := by
  exact Run.question hl hq

mutual
lemma plan_node {A : Warrant} {n c q r ev} :
    TBlockNode n c q r ev → ∀ o : Owner, o.floor=n → OwnerStart o q → A o → OwnerFollow n r → StartPlan A q r
  | .blockLiteral _ _ _ _ _ _ _ hs hp _ hl he, o, ho, hstart, hperm, hf =>
    start_run <| join (sep hs) (join (plan_propsSep hp) (Run.literal hperm (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp) (by rw [ho]; exact hl) (by rw [ho]; exact he)))
  | .blockFolded _ _ _ _ _ _ _ hs hp _ hl he, o, ho, hstart, hperm, hf =>
    start_run <| join (sep hs) (join (plan_propsSep hp) (Run.folded hperm (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp) (by rw [ho]; exact hl) (by rw [ho]; exact he)))
  | .blockSeq _ _ m _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hf =>
    start_run <| join (plan_sepProps hp (safeComments hc)) (join (comments hc)
      (plan_seq he (sslcomments_atLine hc) (follow_mono hf (floor_seq_le n m c))))
  | .blockMap _ _ m _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hf =>
    start_run <| join (plan_sepProps hp (safeComments hc)) (join (comments hc)
      (plan_map he (sslcomments_atLine hc) (follow_mono hf (by omega))))
  | .flowInBlock _ _ _ _ _ _ _ hs _ hn hc, o, ho, hstart, hperm, hf =>
    join (startSep hs) (join (flow_value (o:=o) (by rw [ho]; exact hn) (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm hc (by rw [ho]; exact hf)) (comments hc))
  | .emptyNode _ _ _ _ hc, o, ho, hstart, hperm, hf => start_run (comments hc)

lemma plan_indented {A : Warrant} {n c q r ev} :
    TBlockIndented n c q r ev → ∀ o : Owner, o.floor=n+1 → OwnerStart o q → A o → q.col=n+1 → OwnerFollow (n+1) r → Run A A q r .armed .ready
  | .compactSeq _ _ m _ _ _ _ hi he, o, ho, hstart, hperm, hq, hf =>
    join (compactIndent hi) (plan_compactSeq he (by rw [sindent_col hi,hq])
      (follow_mono hf (by omega)))
  | .compactMap _ _ m _ _ _ _ hi he, o, ho, hstart, hperm, hq, hf =>
    join (compactIndent hi) (plan_compactMap he (by rw [sindent_col hi,hq])
      (follow_mono hf (by omega)))
  | .node _ _ _ _ _ hn, o, ho, hstart, hperm, hq, hf => armStart (plan_node hn o ho hstart hperm hf)
  | .empty _ _ _ _ hc, o, ho, hstart, hperm, hq, hf => armed (comments hc)

lemma plan_seq {A : Warrant} {n q r ev} :
    TBlockSeqEntries n q r ev → AtLine q → OwnerFollow (n+1) r → LocalPlan A q r
  | .single _ _ s₁ s₂ _ _ _ hi hl hn he, hq, hf => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact join (lineIndent hi hq) (use_producer (.dash hl (dash_blank hl hn he))
      (plan_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.inr rfl) hs₂ hf))
  | .cons _ _ s₁ s₂ m _ _ _ hi hl hn he ht, hq, hf => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    have hm := end_indented he
    exact join (lineIndent hi hq) (join (use_producer (.dash hl (dash_blank hl hn he))
      (plan_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.inr rfl) hs₂ (seq_next_follow ht hm)))
        (plan_seq ht hm hf))

lemma plan_mapEntry {A : Warrant} {n q r ev} :
    TBlockMapEntry n q r ev → q.col=n → OwnerFollow (n+1) r → Run A A q r .entry .ready
  | .explicit _ _ s₁ s₂ s₃ s₄ _ _ _ hl hq hk hi hc hb hv, hcol, hf => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    have hs₂ := end_indented hk
    have hs₃ : s₃.col=n := actual_indent_col hi hs₂ (by cases hc; simp)
    have hs₄ : s₄.col=n+1 := by cases hc; simp_all
    have hstop := next_colon hi hc hs₂
    have hvcol := colonAt_iff.mpr (colon_ind_blank hc hb)
    exact join (use_producer (enterQuestion hl hq)
      (plan_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.inr rfl) hs₁ hstop))
        (join (lineIndent hi hs₂) (use_producer (direct hc hvcol).1
          (plan_indented hv (.explicitValue s₃) (by simp [Owner.floor,hs₃]) (.explicitValue hc) (.inr rfl) hs₄ hf)))
  | .explicitEmpty _ _ s₁ _ _ hl hq hk, hcol, hf => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact use_producer (enterQuestion hl hq)
      (plan_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.inr rfl) hs₁ hf)
  | .implicitKeyNode _ _ s₁ s₂ _ _ _ hk hl hn, hcol, hf => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact use_producer (Run.implicitPair hk hc hl)
        (armStart (plan_node hn (.implicitValue q s₁) (by simp [Owner.floor,hcol]) (.implicitValue hl (key_cle hk)) (.inr rfl) hf))
  | .implicitKeyEmpty _ _ s₁ s₂ _ _ hk hl hc, hcol, hf => by
    have hcol' := colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))
    exact use_producer (Run.implicitPair hk hcol' hl) (armed (comments hc))
  | .emptyKeyNode _ _ s₁ _ _ hl hn, hcol, hf => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact use_producer (direct hl hc).2
      (armStart (plan_node hn (.emptyValue q) (by simp [Owner.floor,hcol]) (.emptyValue hl) (.inr rfl) hf))
  | .emptyKeyEmpty _ _ s₁ _ hl hc, hcol, hf =>
    use_producer (direct hl (colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc)) )).2 (armed (comments hc))

lemma plan_map {A : Warrant} {n q r ev} :
    TBlockMapEntries n q r ev → AtLine q → OwnerFollow (n+1) r → LocalPlan A q r
  | .single _ _ _ _ _ hi he, hq, hf =>
    join (lineIndent hi hq) (plan_mapEntry he (entry_col hi he hq) hf)
  | .cons _ _ _ _ _ _ _ hi he _ ht, hq, hf =>
    join (lineIndent hi hq) (join
      (plan_mapEntry he (entry_col hi he hq) (map_next_follow ht (end_mapEntry he)))
      (plan_map ht (end_mapEntry he) hf))

lemma plan_compactSeq {A : Warrant} {n q r ev} :
    TCompactSeq n q r ev → q.col=n → OwnerFollow (n+1) r → Run A A q r .entry .ready
  | .mk _ _ s₁ m _ _ _ hl hn he ht, hq, hf => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact join (use_producer (.dash hl (dash_blank hl hn he))
      (plan_indented he (.sequence q) (by simp [Owner.floor,hq]) (.sequence hl) (.inr rfl) hs₁
        (compactSeqTail_follow ht (end_indented he) hf)))
        (plan_compactSeqTail ht (end_indented he) hf)
lemma plan_compactSeqTail {A : Warrant} {n q r ev} :
    TCompactSeqTail n q r ev → AtLine q → OwnerFollow (n+1) r → LocalPlan A q r
  | .nil _ _, hq, hf => Run.nil
  | .cons _ _ s₁ s₂ m _ _ _ hi hl hn he ht, hq, hf => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact join (lineIndent hi hq) (join (use_producer (.dash hl (dash_blank hl hn he))
      (plan_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.inr rfl) hs₂
        (compactSeqTail_follow ht (end_indented he) hf)))
        (plan_compactSeqTail ht (end_indented he) hf))
lemma plan_compactMap {A : Warrant} {n q r ev} :
    TCompactMap n q r ev → q.col=n → OwnerFollow (n+1) r → Run A A q r .entry .ready
  | .mk _ _ _ _ _ _ he ht, hq, hf =>
    join (plan_mapEntry he hq (compactMapTail_follow ht (end_mapEntry he) hf))
      (plan_compactMapTail ht (end_mapEntry he) hf)
lemma plan_compactMapTail {A : Warrant} {n q r ev} :
    TCompactMapTail n q r ev → AtLine q → OwnerFollow (n+1) r → LocalPlan A q r
  | .nil _ _, hq, hf => Run.nil
  | .cons _ _ _ _ _ _ _ hi _ he ht, hq, hf =>
    join (lineIndent hi hq) (join
      (plan_mapEntry he (entry_col hi he hq) (compactMapTail_follow ht (end_mapEntry he) hf))
      (plan_compactMapTail ht (end_mapEntry he) hf))
end


lemma bare_document_run {q r : SurfPos} {ev : List Event}
    (h : TLBareDocument q r ev) (hf : DocFollow (skipSep r)) :
    StartPlan (fun o => o=.root q) q r := by
  cases h with
  | mk _ _ _ hn _ => exact plan_node hn (.root q) rfl (.root _) rfl (.inl hf)


end L4YAML.Tests.Guards.GrammarRoute
