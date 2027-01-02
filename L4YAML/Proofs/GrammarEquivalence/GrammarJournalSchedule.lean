module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutSchedule
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalNativeFlow
public import L4YAML.Proofs.GrammarEquivalence.HashBoundarySource
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryOrigin

@[expose] public section
open L4YAML.Tests.Guards.GrammarLicensedDispatch (SimpleOrdinary)
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.TraceOf.ContentBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.HashBoundarySource L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.GrammarBlockPlainOwnerStop (white_line_prefix)
open L4YAML.Tests.Guards.GrammarLayoutSchedule (Ready ready_seed ready_suffix ready_comments MapOrigin first_map_custody compact_map_custody TopOrigin top_origin_direct top_origin_props top_origin_scalar ExplicitColonLink)
namespace L4YAML.Tests.Guards.GrammarJournalSchedule

/-- Each flow value carries the actual owner whose native state grants
its floor. A simple token does not create an active collection. -/
inductive ValueOrdinary (A : Warrant) : SurfPos → SurfPos → List Event → Prop where
  | tag {o q r} : A o → Custody o q → SCNsTagProperty q r → TagStop r → ValueOrdinary A q r (tagEvents (span q r))
  | anchor {o q r} : A o → Custody o q → SCNsAnchorProperty q r → ValueOrdinary A q r (anchorEvents (span q r))
  | alias {o q r} : A o → Custody o q → SCNsAliasNode q r → TrailingEnd r → ValueOrdinary A q r (aliasEvents (span q r))
  | single {o q r} : A o → Custody o q → SCSingleQuoted o.floor .flowOut q r →
      NotQuote r → TrailingEnd r → ValueOrdinary A q r []
  | double {o q r} : A o → Custody o q → SCDoubleQuoted o.floor .flowOut q r →
      TrailingEnd r → ValueOrdinary A q r []
  | seq {o q r ev} : A o → Custody o q → TFlowSequence o.floor .flowOut q r ev →
      SafeEnd r → TrailingEnd r → ValueOrdinary A q r ev
  | map {o q r ev} : A o → Custody o q → TFlowMapping o.floor .flowOut q r ev →
      SafeEnd r → TrailingEnd r → ValueOrdinary A q r ev

lemma ValueOrdinary.erase {A : Warrant} {q r : SurfPos} {ev : List Event} (h : ValueOrdinary A q r ev) : GrammarLayoutSchedule.ValueOrdinary A q r := by
  cases h with
  | tag ha hc h hs => exact .tag ha hc h hs
  | anchor ha hc h => exact .anchor ha hc h
  | alias ha hc h ht => exact .alias ha hc h ht
  | single ha hc h hn ht => exact .single ha hc h hn ht
  | double ha hc h ht => exact .double ha hc h ht
  | seq ha hc h hs ht => exact .seq ha hc h hs ht
  | map ha hc h hs ht => exact .map ha hc h hs ht


/-- The original owner-licensed source program augmented with one exact
    entry-renewal phase. This phase is not an independent guess about the
    scanner: every entry is required to follow a producer or a break. -/
inductive Schedule : Warrant → Warrant → Option SurfPos → Option SurfPos → SurfPos → SurfPos → List Event → (floor : Nat := 0) → Prop where
  | nil {floor : Nat} {A m q} : Schedule A A m m q q [] floor
  | trivia {floor : Nat} {A m q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Schedule A A m m q r [] floor
  | ordinary {floor : Nat} {A m q r ev} : ValueOrdinary A q r ev → HashBoundary r → floor≤q.col → Schedule A A m (some r) q r ev floor
  | nodePlain {floor : Nat} {A m o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → TopOrigin o q → floor≤q.col → Schedule A A m (some r) q r [] floor
  | literal {floor : Nat} {A m o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → TopOrigin o q → floor≤q.col → Schedule A A m none q r [] floor
  | folded {floor : Nat} {A m o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → TopOrigin o q → floor≤q.col → Schedule A A m none q r [] floor
  | dash {floor : Nat} {A m a q r} : EntryOrigin A a q → Ready m q → GLit '-' q r → blankHead r.chars=true → floor≤q.col+1 →
      Schedule A (add A (.sequence q)) m none a r [] floor
  | question {floor : Nat} {A m a q r} : EntryOrigin A a q → Ready m q → GLit '?' q r → BlockQuestionAt r → floor≤q.col →
      Schedule A (add A (.explicitKey q)) m none a r [] floor
  | explicitColon {floor : Nat} {A m a q r} : EntryOrigin A a q → Ready m q → GLit ':' q r → colonAt q=true → NoTabAt r → ExplicitColonLink A q → floor≤q.col →
      Schedule A (add A (.explicitValue q)) m none a r [] floor
  | implicitPair {floor : Nat} {A m a key q r ev} : EntryOrigin A a key → Ready m key → TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r → floor≤key.col →
      Schedule A (add A (.implicitValue key q)) m none a r ev floor
  | emptyColon {floor : Nat} {A m a q r} : EntryOrigin A a q → Ready m q → GLit ':' q r → colonAt q=true → MapOrigin A q → floor≤q.col →
      Schedule A (add A (.emptyValue q)) m none a r [] floor
  | append {floor : Nat} {A B C m n k q r f ev ev2} : Schedule A B m n q r ev floor → Schedule B C n k r f ev2 floor → Schedule A C m k q f (ev++ev2) floor
  | release {floor : Nat} {A B C m n q r ev} : Schedule A B m n q r ev floor → (∀ o, C o → B o) → Schedule A C m n q r ev floor

abbrev Local (A : Warrant) (m n : Option SurfPos) (q r : SurfPos) (ev : List Event) (floor : Nat := 0) := Schedule A A m n q r ev floor
abbrev Completed (A : Warrant) (m : Option SurfPos) (q r : SurfPos) (ev : List Event) (floor : Nat := 0) :=
  ∃ n, Local A m n q r ev floor ∧ Ready n r
lemma erase {floor : Nat} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} {ev : List Event}
    (h : Schedule A B m n q r ev floor) : GrammarLayoutSchedule.Schedule A B m n q r floor := by
  induction h with
  | nil => exact .nil
  | trivia hs he => exact .trivia hs he
  | ordinary h hb hf => exact .ordinary h.erase hb hf
  | nodePlain ha hc hp hcom hfollow ht hf => exact .nodePlain ha hc hp hcom hfollow ht hf
  | literal ha hc hl he ht hf => exact .literal ha hc hl he ht hf
  | folded ha hc hl he ht hf => exact .folded ha hc hl he ht hf
  | dash hor hr hl hb hf => exact .dash hor hr hl hb hf
  | question hor hr hl hb hf => exact .question hor hr hl hb hf
  | explicitColon hor hr hl hb ht hlink hf => exact .explicitColon hor hr hl hb ht hlink hf
  | implicitPair hor hr hk hc hplan hl hf => exact .implicitPair hor hr hk hc hplan hl hf
  | emptyColon hor hr hl hb hm hf => exact .emptyColon hor hr hl hb hm hf
  | append _ _ ih1 ih2 => exact .append ih1 ih2
  | release _ hr ih => exact .release ih hr

lemma append_quiet {floor : Nat} {A B C : Warrant} {m n k : Option SurfPos} {q r f : SurfPos} {ev : List Event}
    (h : Schedule A B m n q r ev floor) (ht : Schedule B C n k r f [] floor) :
    Schedule A C m k q f ev floor := by
  simpa using Schedule.append h ht

lemma use {floor : Nat} {A : Warrant} {o : Owner} {m n : Option SurfPos} {q r f : SurfPos} {ev ev2 : List Event}
    (h : Schedule A (add A o) m none q r ev floor) (ht : Local (add A o) none n r f ev2 floor) :
    Local A m n q f (ev++ev2) floor := .release (.append h ht) (fun _ ho => .inl ho)

lemma sep' {floor : Nat} {A : Warrant} {m : Option SurfPos} {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SSeparate n c q r) : Local A m m q r [] floor := .trivia (sSeparate_suffix h) (sep_skip h)
lemma comments' {floor : Nat} {A : Warrant} {m : Option SurfPos} {q r : SurfPos}
    (h : SSLComments q r) : Local A m m q r [] floor := .trivia (sslComments_suffix h) (sslComments_skip h)

lemma properties' {floor : Nat} {A : Warrant} {m : Option SurfPos} {o : Owner} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (ho : o.floor=n) (hcu : Custody o q) (hperm : A o) (hfloor : floor≤o.floor) (he : SafeEnd r) (hb : HashBoundary r) : Local A m (some r) q r ev floor ∧ 0<r.col := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none =>
      simp only [ht.2,List.append_nil]; exact ⟨.ordinary (.tag hperm hcu ht.1 (safeTag ht.1 he)) hb (Nat.le_trans hfloor (custody_ge hcu)),by have := L4YAML.Proofs.StreamAccum.tagProperty_col_lt ht.1; omega⟩
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ha =>
        simp only [ht.2,hs.2,ha.2,List.nil_append]; exact ⟨.append (.ordinary (.tag hperm hcu ht.1 (safeTag ht.1 (safeSep hs.1))) (hash_sep hs.1) (Nat.le_trans hfloor (custody_ge hcu)))
          (.append (sep' hs.1) (.ordinary (.anchor hperm (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.tagFirst (c:=c) _ _ _ _ _ ht (.none _)) hs.1)) ha.1) hb (Nat.le_trans hfloor (custody_ge (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.tagFirst (c:=c) _ _ _ _ _ ht (.none _)) hs.1)))))),
          by have := L4YAML.Proofs.StreamAccum.anchorProperty_col_lt ha.1; omega⟩
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => simp only [ha.2,List.append_nil]; exact ⟨.ordinary (.anchor hperm hcu ha.1) hb (Nat.le_trans hfloor (custody_ge hcu)),by have := L4YAML.Proofs.StreamAccum.anchorProperty_col_lt ha.1; omega⟩
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ht =>
        simp only [ha.2,hs.2,ht.2,List.nil_append]; exact ⟨.append (.ordinary (.anchor hperm hcu ha.1) (hash_sep hs.1) (Nat.le_trans hfloor (custody_ge hcu))) (.append (sep' hs.1)
          (.ordinary (.tag hperm (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.anchorFirst (c:=c) _ _ _ _ _ ha (.none _)) hs.1)) ht.1 (safeTag ht.1 he)) hb (Nat.le_trans hfloor (custody_ge (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.anchorFirst (c:=c) _ _ _ _ _ ha (.none _)) hs.1)))))),
          by have := L4YAML.Proofs.StreamAccum.tagProperty_col_lt ht.1; omega⟩

lemma sepProps_comments' {floor : Nat} {A : Warrant} {m : Option SurfPos} {o : Owner} {n : Nat} {c : YamlContext} {q r f : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) q r ev)
    (hc : SSLComments r f) (ho : o.floor=n) (hcu : Custody o q) (hperm : A o) (hfloor : floor≤o.floor) (hr : Ready m q) : Completed A m q f ev floor := by
  cases h with
  | none => exact ⟨m,comments' hc,ready_suffix hr (sslComments_suffix hc)⟩
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hs hp =>
      obtain ⟨hprop,hcol⟩ := properties' (A:=A) (m:=m) hp ho (custody_step hcu (by rw [ho]; exact .sep hs.1)) hperm hfloor (safeComments hc) (hash_comments hc)
      exact ⟨_,by simpa [hs.2] using Schedule.append (sep' hs.1) (.append hprop (comments' hc)),ready_comments hc hcol⟩

lemma propsSep' {floor : Nat} {A : Warrant} {m : Option SurfPos} {o : Owner} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) q r ev) (ho : o.floor=n) (hcu : Custody o q) (hperm : A o) (hfloor : floor≤o.floor) :
    ∃ k, Local A m k q r ev floor := by
  cases h with
  | none => exact ⟨m,.nil⟩
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hp hs =>
      exact ⟨_,by simpa [hs.2] using Schedule.append (properties' hp ho hcu hperm hfloor (safeSep hs.1) (hash_sep hs.1)).1 (sep' hs.1)⟩

lemma content' {floor : Nat} {A : Warrant} {m : Option SurfPos} {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowContent o.floor .flowOut q r ev) (hcu : Custody o q) (ha : A o)
    (hc : SSLComments r e) (hf : OwnerFollow o.floor e) (htop : TopOrigin o q) (hfloor : floor≤o.floor) : Local A m (some r) q r ev floor ∧ 0<r.col := by
  cases h with
  | plain _ _ _ _ h => exact ⟨.nodePlain ha hcu h hc hf htop (Nat.le_trans hfloor (custody_ge hcu)),L4YAML.Proofs.StreamAccum.plainMultiLine_col_pos h⟩
  | flowSeq =>
    rename_i h
    refine ⟨.ordinary (.seq ha hcu h (safeComments hc) (sslcomments_trailing hc)) (hash_comments hc) (Nat.le_trans hfloor (custody_ge hcu)),?_⟩
    cases h <;> (have hh := glit_col (show GLit ']' _ r from by assumption); omega)
  | flowMap =>
    rename_i h
    refine ⟨.ordinary (.map ha hcu h (safeComments hc) (sslcomments_trailing hc)) (hash_comments hc) (Nat.le_trans hfloor (custody_ge hcu)),?_⟩
    cases h <;> (have hh := glit_col (show GLit '}' _ r from by assumption); omega)
  | singleQ _ _ _ _ h =>
    refine ⟨.ordinary (.single ha hcu h (safeSingle h (safeComments hc)) (sslcomments_trailing hc)) (hash_comments hc) (Nat.le_trans hfloor (custody_ge hcu)),?_⟩
    cases h; rename_i hclose; cases hclose; simp
  | doubleQ _ _ _ _ h =>
    refine ⟨.ordinary (.double ha hcu h (sslcomments_trailing hc)) (hash_comments hc) (Nat.le_trans hfloor (custody_ge hcu)),?_⟩
    cases h; rename_i hclose; cases hclose; simp

lemma value' {floor : Nat} {A : Warrant} {m : Option SurfPos} {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowNode o.floor .flowOut q r ev) (hcu : Custody o q) (ha : A o)
    (hc : SSLComments r e) (hf : OwnerFollow o.floor e) (htop : TopOrigin o q) (hfloor : floor≤o.floor) : Local A m (some r) q r ev floor ∧ 0<r.col := by
  cases h with
  | alias _ _ _ _ _ h => rw [h.2]; exact ⟨.ordinary (.alias ha hcu h.1 (sslcomments_trailing hc)) (hash_comments hc) (Nat.le_trans hfloor (custody_ge hcu)),L4YAML.Proofs.StreamAccum.aliasNode_col_pos h.1⟩
  | content _ _ _ _ _ h => exact content' h hcu ha hc hf htop hfloor
  | propsContent _ _ _ _ _ _ _ _ hp hs htab h =>
    obtain ⟨hv,hcol⟩ := content' (A:=A) (m:=some _) h (custody_step hcu (.propertiesSep hp hs)) ha hc hf (top_origin_props hcu hp hs (htab rfl)) hfloor
    exact ⟨.append (properties' hp rfl hcu ha hfloor (safeSep hs) (hash_sep hs)).1 (.append (sep' hs) hv),hcol⟩
  | propsEmpty _ _ _ _ _ hp => exact properties' hp rfl hcu ha hfloor (safeComments hc) (hash_comments hc)


lemma append_done {floor : Nat} {A : Warrant} {m n : Option SurfPos} {q r f : SurfPos} {ev ev2 : List Event}
    (h : Local A m n q r ev floor) (ht : Completed A n r f ev2 floor) : Completed A m q f (ev++ev2) floor := by
  obtain ⟨k,hp,hr⟩ := ht
  exact ⟨k,.append h hp,hr⟩

lemma use_done {floor : Nat} {A : Warrant} {o : Owner} {m : Option SurfPos} {q r f : SurfPos} {ev ev2 : List Event}
    (h : Schedule A (add A o) m none q r ev floor) (ht : Completed (add A o) none r f ev2 floor) :
    Completed A m q f (ev++ev2) floor := by
  obtain ⟨k,hp,hr⟩ := ht
  exact ⟨k,use h hp,hr⟩

lemma sequence_done {floor : Nat} {A : Warrant} {m : Option SurfPos} {q r f : SurfPos} {ev ev2 : List Event}
    (h : Completed A m q r ev floor) (ht : ∀ n, Ready n r → Completed A n r f ev2 floor) :
    Completed A m q f (ev++ev2) floor := by
  obtain ⟨k,hp,hr⟩ := h
  exact append_done hp (ht k hr)

mutual
lemma scheduled_node {floor : Nat} {A : Warrant} {n c q r ev} :
    TBlockNode n c q r ev → ∀ o : Owner, o.floor=n → OwnerStart o q → A o → floor≤n →
      OwnerFollow n r → ∀ m, Ready m q → Completed A m q r ev floor
  | .blockLiteral _ _ _ _ _ _ _ hs hp htab hl he, o, ho, hstart, hperm, hfloor, hf, m, hr => by
    obtain ⟨k,hprops⟩ := propsSep' (A:=A) (m:=m) hp ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm (by rwa [ho])
    exact ⟨none,.append (sep' hs) (append_quiet hprops (.literal hperm
      (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp)
      (by rw [ho]; exact hl) (by rw [ho]; exact he) (top_origin_scalar ho hstart hs hp htab) (Nat.le_trans (show floor≤o.floor by rwa [ho]) (custody_ge (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp))))),ready_seed _⟩
  | .blockFolded _ _ _ _ _ _ _ hs hp htab hl he, o, ho, hstart, hperm, hfloor, hf, m, hr => by
    obtain ⟨k,hprops⟩ := propsSep' (A:=A) (m:=m) hp ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm (by rwa [ho])
    exact ⟨none,.append (sep' hs) (append_quiet hprops (.folded hperm
      (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp)
      (by rw [ho]; exact hl) (by rw [ho]; exact he) (top_origin_scalar ho hstart hs hp htab) (Nat.le_trans (show floor≤o.floor by rwa [ho]) (custody_ge (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp))))),ready_seed _⟩
  | .blockSeq _ _ n' _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hfloor, hf, m, hr =>
    sequence_done (sepProps_comments' hp hc ho (custody_start hstart) hperm (by rwa [ho]) hr) (fun k hready =>
      scheduled_seq he (sslcomments_atLine hc) (by have := floor_seq_le n n' c; omega) (follow_mono hf (floor_seq_le n n' c)) k hready)
  | .blockMap _ _ n' _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hfloor, hf, m, hr =>
    sequence_done (sepProps_comments' hp hc ho (custody_start hstart) hperm (by rwa [ho]) hr) (fun k hready =>
      scheduled_map he (sslcomments_atLine hc) (fun _ hi => .first hperm (first_map_custody ho hstart hp hc hi (by omega))) (by omega) (follow_mono hf (by omega)) k hready)
  | .flowInBlock _ _ _ _ _ _ _ hs htab hn hc, o, ho, hstart, hperm, hfloor, hf, m, hr => by
    obtain ⟨hval,hcol⟩ := value' (A:=A) (m:=m) (o:=o) (by rw [ho]; exact hn)
      (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm hc (by rw [ho]; exact hf) (top_origin_direct hstart (by rwa [ho]) (by rwa [ho])) (by rwa [ho])
    exact ⟨_,.append (sep' hs) (append_quiet hval (comments' hc)),ready_comments hc hcol⟩
  | .emptyNode _ _ _ _ hc, o, ho, hstart, hperm, hfloor, hf, m, hr =>
    ⟨m,comments' hc,ready_suffix hr (sslComments_suffix hc)⟩

lemma scheduled_indented {floor : Nat} {A : Warrant} {n c q r ev} :
    TBlockIndented n c q r ev → ∀ o : Owner, o.floor=n+1 → OwnerStart o q → CompactOwner o → A o → floor≤n+1 →
      q.col=n+1 → OwnerFollow (n+1) r → ∀ m, Ready m q → Completed A m q r ev floor
  | .compactSeq _ _ n' _ _ _ _ hi he, o, ho, hstart, hcompact, hperm, hfloor, hq, hf, m, hr =>
    scheduled_compactSeq he (.compact hperm hstart hcompact hi) (by rw [sindent_col hi,hq]) (by omega)
      (follow_mono hf (by omega)) m (ready_suffix hr (sIndent_suffix hi))
  | .compactMap _ _ n' _ _ _ _ hi he, o, ho, hstart, hcompact, hperm, hfloor, hq, hf, m, hr =>
    scheduled_compactMap he (.compact hperm hstart hcompact hi) (.first hperm (compact_map_custody hstart hi)) (by rw [sindent_col hi,hq]) (by omega)
      (follow_mono hf (by omega)) m (ready_suffix hr (sIndent_suffix hi))
  | .node _ _ _ _ _ hn, o, ho, hstart, hcompact, hperm, hfloor, hq, hf, m, hr =>
    scheduled_node hn o ho hstart hperm hfloor hf m hr
  | .empty _ _ _ _ hc, o, ho, hstart, hcompact, hperm, hfloor, hq, hf, m, hr =>
    ⟨m,comments' hc,ready_suffix hr (sslComments_suffix hc)⟩

lemma scheduled_seq {floor : Nat} {A : Warrant} {n q r ev} :
    TBlockSeqEntries n q r ev → AtLine q → floor≤n+1 → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r ev floor
  | .single _ _ s₁ s₂ _ _ _ hi hl hn he, hq, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact use_done (.dash (.line hq hi) (ready_suffix hr (sIndent_suffix hi)) hl (dash_blank hl hn he) (by rwa [hs₁]))
      (scheduled_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.sequence _) (.inr rfl) (by omega) hs₂ hf none (ready_seed _))
  | .cons _ _ s₁ s₂ mid _ _ _ hi hl hn he ht, hq, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    have hm := end_indented he
    exact sequence_done
      (use_done (.dash (.line hq hi) (ready_suffix hr (sIndent_suffix hi)) hl (dash_blank hl hn he) (by rwa [hs₁]))
        (scheduled_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.sequence _) (.inr rfl) (by omega) hs₂ (seq_next_follow ht hm) none (ready_seed _)))
      (fun k hready => scheduled_seq ht hm hfloor hf k hready)

lemma scheduled_mapEntry {floor : Nat} {A : Warrant} {n a q r ev} :
    TBlockMapEntry n q r ev → EntryOrigin A a q → MapOrigin A q → q.col=n → floor≤n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m a r ev floor
  | .explicit _ _ s₁ s₂ s₃ s₄ _ ev1 ev2 hl hq hk hi hc hb hv, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    have hs₂ := end_indented hk
    have hs₃ : s₃.col=n := actual_indent_col hi hs₂ (by cases hc; simp)
    have hs₄ : s₄.col=n+1 := by cases hc; simp_all
    have hstop := next_colon hi hc hs₂
    have hvcol := colonAt_iff.mpr (colon_ind_blank hc hb)
    exact use_done (floor:=floor) (A:=A) (ev:=[]) (ev2:=ev1++ev2) (.question hor hr hl hq (by rwa [hcol]))
      (sequence_done (ev:=ev1) (ev2:=ev2) (scheduled_indented (floor:=floor) (A:=add A (.explicitKey q)) hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.explicitKey _) (.inr rfl) (by omega) hs₁ hstop none (ready_seed _))
        (fun k hready => use_done (floor:=floor) (A:=add A (.explicitKey q)) (ev:=[]) (ev2:=ev2) (.explicitColon (.line hs₂ hi) (ready_suffix hready (sIndent_suffix hi)) hc hvcol hb.1
          ⟨q,s₁,s₂,_,.inr rfl,hl,hq,by rwa [hcol],by rwa [hcol],hcol.trans hs₃.symm⟩ (by rwa [hs₃]))
          (scheduled_indented hv (.explicitValue s₃) (by simp [Owner.floor,hs₃]) (.explicitValue hc) (.explicitValue _) (.inr rfl) (by omega) hs₄ hf none (ready_seed _))))
  | .explicitEmpty _ _ s₁ _ _ hl hq hk, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact use_done (.question hor hr hl hq (by rwa [hcol]))
      (scheduled_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.explicitKey _) (.inr rfl) (by omega) hs₁ hf none (ready_seed _))
  | .implicitKeyNode _ _ s₁ s₂ _ _ _ hk hl hn, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact use_done (.implicitPair hor hr hk hc (implicit_key hk hc) hl (by rwa [hcol]))
      (scheduled_node hn (.implicitValue q s₁) (by simp [Owner.floor,hcol]) (.implicitValue hl (key_cle hk)) (.inr rfl) (by omega) hf none (ready_seed _))
  | .implicitKeyEmpty _ _ s₁ s₂ _ _ hk hl hc, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hcol' := colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))
    have hx := use_done (floor:=floor) (A:=A) (ev2:=[]) (.implicitPair hor hr hk hcol' (implicit_key hk hcol') hl (by rwa [hcol]))
      ⟨none,comments' hc,ready_seed _⟩
    simpa using hx
  | .emptyKeyNode _ _ s₁ _ _ hl hn, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact use_done (.emptyColon hor hr hl hc hmap (by rwa [hcol]))
      (scheduled_node hn (.emptyValue q) (by simp [Owner.floor,hcol]) (.emptyValue hl) (.inr rfl) (by omega) hf none (ready_seed _))
  | .emptyKeyEmpty _ _ s₁ _ hl hc, hor, hmap, hcol, hfloor, hf, m, hr =>
    use_done (.emptyColon hor hr hl (colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))) hmap (by rwa [hcol]))
      ⟨none,comments' hc,ready_seed _⟩

lemma scheduled_map {floor : Nat} {A : Warrant} {n q r ev} :
    TBlockMapEntries n q r ev → AtLine q → (∀ a, SIndent n q a → MapOrigin A a) → floor≤n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r ev floor
  | .single _ _ s₁ _ _ hi he, hq, hmap, hfloor, hf, m, hr =>
    scheduled_mapEntry he (.line hq hi) (hmap _ hi) (entry_col hi he hq) hfloor hf m
      (ready_suffix hr (sIndent_suffix hi))
  | .cons _ _ s₁ mid _ _ _ hi he hlater ht, hq, hmap, hfloor, hf, m, hr =>
    sequence_done
      (scheduled_mapEntry he (.line hq hi) (hmap _ hi) (entry_col hi he hq) hfloor (map_next_follow ht (end_mapEntry he)) m (ready_suffix hr (sIndent_suffix hi)))
      (fun k hready => scheduled_map ht (end_mapEntry he) (fun a hi => .later (hlater a hi)) hfloor hf k hready)

lemma scheduled_compactSeq {floor : Nat} {A : Warrant} {n a q r ev} :
    TCompactSeq n q r ev → EntryOrigin A a q → q.col=n → floor≤n+1 → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m a r ev floor
  | .mk _ _ s₁ mid _ _ _ hl hn he ht, hor, hq, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact sequence_done (use_done (.dash hor hr hl (dash_blank hl hn he) (by rwa [hq]))
      (scheduled_indented he (.sequence q) (by simp [Owner.floor,hq]) (.sequence hl) (.sequence _) (.inr rfl) (by omega) hs₁
        (compactSeqTail_follow ht (end_indented he) hf) none (ready_seed _)))
      (fun k hready => scheduled_compactSeqTail ht (end_indented he) hfloor hf k hready)

lemma scheduled_compactSeqTail {floor : Nat} {A : Warrant} {n q r ev} :
    TCompactSeqTail n q r ev → AtLine q → floor≤n+1 → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r ev floor
  | .nil _ _, hq, hfloor, hf, m, hr => ⟨m,.nil,hr⟩
  | .cons _ _ s₁ s₂ mid _ _ _ hi hl hn he ht, hq, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact sequence_done
      (use_done (.dash (.line hq hi) (ready_suffix hr (sIndent_suffix hi)) hl (dash_blank hl hn he) (by rwa [hs₁]))
        (scheduled_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.sequence _) (.inr rfl) (by omega) hs₂
          (compactSeqTail_follow ht (end_indented he) hf) none (ready_seed _)))
      (fun k hready => scheduled_compactSeqTail ht (end_indented he) hfloor hf k hready)

lemma scheduled_compactMap {floor : Nat} {A : Warrant} {n a q r ev} :
    TCompactMap n q r ev → EntryOrigin A a q → MapOrigin A q → q.col=n → floor≤n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m a r ev floor
  | .mk _ _ mid _ _ _ he ht, hor, hmap, hq, hfloor, hf, m, hr =>
    sequence_done (scheduled_mapEntry he hor hmap hq hfloor (compactMapTail_follow ht (end_mapEntry he) hf) m hr)
      (fun k hready => scheduled_compactMapTail ht (end_mapEntry he) hfloor hf k hready)

lemma scheduled_compactMapTail {floor : Nat} {A : Warrant} {n q r ev} :
    TCompactMapTail n q r ev → AtLine q → floor≤n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r ev floor
  | .nil _ _, hq, hfloor, hf, m, hr => ⟨m,.nil,hr⟩
  | .cons _ _ s₁ mid _ _ _ hi hlater he ht, hq, hfloor, hf, m, hr =>
    sequence_done
      (scheduled_mapEntry he (.line hq hi) (.later hlater) (entry_col hi he hq) hfloor (compactMapTail_follow ht (end_mapEntry he) hf) m (ready_suffix hr (sIndent_suffix hi)))
      (fun k hready => scheduled_compactMapTail ht (end_mapEntry he) hfloor hf k hready)
end

lemma original_document_schedule {q r : SurfPos} {ev : List Event}
    (h : TLBareDocument q r ev) (hf : DocFollow (skipSep r)) :
    Completed (fun o => o=.root q) none q r ev := by
  cases h with
  | mk _ _ _ hn _ =>
    exact scheduled_node (A:=fun o => o=.root q) hn (.root q) rfl (.root _) rfl (Nat.zero_le _) (.inl hf) none (ready_seed _)

end L4YAML.Tests.Guards.GrammarJournalSchedule
