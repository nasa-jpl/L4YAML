module
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeNext

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarContextTape (inside inside_inFlowCtx)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After Read OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin KeyHead)
open L4YAML.Tests.Guards.GrammarEntryPhaseTape (Effect Rel Domain comp)
open L4YAML.Tests.Guards.GrammarFlowFollowTape (FlowGuard)
open L4YAML.Tests.Guards.GrammarOuterTrailing
namespace L4YAML.Tests.Guards.GrammarOwnedColonGrammar

lemma question_separation {n : Nat} {c : YamlContext} {s a b : SurfPos}
    (h : GLit '?' s a) (hs : SSeparate n c a b) : blankHead a.chars = true := by
  have hcol : 1 ≤ a.col := by cases h; simp
  rcases sep_shape' hs with ⟨_,hz⟩ | hsep
  · omega
  · exact sepHead_blank hsep hcol

/-- Only positive-column boundaries can be the end of a tag or quoted node.
At such a boundary the original derivation must have excluded a longer lexical
token. The tape records that evidence instead of re-guessing maximality. -/
def SafeEnd (p : SurfPos) : Prop := 0 < p.col → TagStop p ∧ NotQuote p

lemma safeSepHead {s : SurfPos} (h : SepHead s) : SafeEnd s := by
  intro hc
  refine ⟨sepHead_tagStop h,?_⟩
  intro r col he
  cases he
  simp [SepHead] at h

lemma safeEndShape {s : SurfPos} (h : EndShape s) : SafeEnd s := by
  intro hc
  rcases h with hz | hn
  · omega
  · obtain ⟨cs,k⟩ := s
    cases cs with
    | nil => exact ⟨by simp [TagStop],by intro r col h; cases h⟩
    | cons x r =>
      have hbad : x ≠ '!' ∧ x ≠ '<' ∧ x ≠ '\'' := by
        refine ⟨?_,?_,?_⟩ <;> intro hx <;> subst x <;> exact hn _ (GChar.mk _ _ _ (by decide))
      exact ⟨⟨hbad.1,hbad.2.1⟩,by intro r' k' he; cases he; exact hbad.2.2 rfl⟩

lemma safeSep {n c s m} (h : SSeparate n c s m) : SafeEnd s :=
  fun hc => safeSepHead (sep_sepHead h hc) hc

lemma safeComments {s m} (h : SSLComments s m) : SafeEnd s :=
  fun hc => by
    rcases sslComments_shape' h with ⟨_, hz⟩ | he
    · omega
    · exact safeSepHead he hc

lemma safeInline {s m} (h : SSeparateInLine s m) : SafeEnd s :=
  safeSep (n:=0) (c:=.blockKey) h

lemma safeIndent {n s m} (h : SIndent n s m) (hs : SafeEnd m) : SafeEnd s := by
  cases h with
  | zero => exact hs
  | succ => exact safeSepHead (by simp [SepHead])

lemma safeOptSep {n c s m} (h : GOpt (SSeparate n c) s m) (hm : SafeEnd m) : SafeEnd s := by
  cases h with
  | none => exact hm
  | some _ h => exact safeSep h

lemma safeOptInline {s m} (h : GOpt SSeparateInLine s m) (hm : SafeEnd m) : SafeEnd s := by
  cases h with
  | none => exact hm
  | some _ h => exact safeInline h

lemma safeLiteral {ch : Char} {s m} (h : GLit ch s m)
    (hc : ch ≠ '!' ∧ ch ≠ '<' ∧ ch ≠ '\'') : SafeEnd s := by
  cases h
  intro _
  refine ⟨⟨hc.1,hc.2.1⟩,?_⟩
  intro r col he
  cases he
  exact hc.2.2 rfl

lemma safeDash {s m} (h : GLit '-' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeQuestion {s m} (h : GLit '?' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeColon {s m} (h : GLit ':' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeComma {s m} (h : GLit ',' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeSeqClose {s m} (h : GLit ']' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeMapClose {s m} (h : GLit '}' s m) : SafeEnd s := safeLiteral h (by decide)
lemma safeBlockLiteral' {n s m} (h : SCLLiteral n s m) : SafeEnd s := by
  cases h
  intro _
  exact ⟨by simp [TagStop], by intro r k he; cases he⟩

lemma safeBlockFolded {n s m} (h : SCLFolded n s m) : SafeEnd s := by
  cases h
  intro _
  exact ⟨by simp [TagStop], by intro r k he; cases he⟩

lemma safeBlockNode {n c s m e} (h : TBlockNode n c s m e) : SafeEnd m := safeEndShape (endNode h)
lemma safeBlockIndented {n c s m e} (h : TBlockIndented n c s m e) : SafeEnd m := safeEndShape (endIndented h)
lemma safeBlockMapEntry {n s m e} (h : TBlockMapEntry n s m e) : SafeEnd m := safeEndShape (endMapEntry h)
lemma safeBlockSeqEntries {n s m e} (h : TBlockSeqEntries n s m e) : SafeEnd m := safeEndShape (endSeqEntries h)
lemma safeBlockMapEntries {n s m e} (h : TBlockMapEntries n s m e) : SafeEnd m := safeEndShape (endMapEntries h)
lemma safeCompactSeq {n s m e} (h : TCompactSeq n s m e) : SafeEnd m := safeEndShape (endCompactSeq h)
lemma safeCompactMap {n s m e} (h : TCompactMap n s m e) : SafeEnd m := safeEndShape (endCompactMap h)

lemma safeTag {s m : SurfPos} (h : SCNsTagProperty s m) (hm : SafeEnd m) : TagStop m :=
  (hm (by have := tag_col h; omega)).1

lemma safeSingle {n c s m} (h : SCSingleQuoted n c s m) (hm : SafeEnd m) : NotQuote m :=
  (hm (by cases h; cases ‹GLit '\'' _ m›; simp)).2

macro "safe_boundary" : tactic => `(tactic|
  first
    | assumption
    | exact safeSep (by assumption)
    | exact safeComments (by assumption)
    | exact safeInline (by assumption)
    | exact safeDash (by assumption)
    | exact safeQuestion (by assumption)
    | exact safeColon (by assumption)
    | exact safeComma (by assumption)
    | exact safeSeqClose (by assumption)
    | exact safeMapClose (by assumption)
    | exact safeBlockLiteral' (by assumption)
    | exact safeBlockFolded (by assumption)
    | exact safeBlockNode (by assumption)
    | exact safeBlockIndented (by assumption)
    | exact safeBlockMapEntry (by assumption)
    | exact safeBlockSeqEntries (by assumption)
    | exact safeBlockMapEntries (by assumption)
    | exact safeCompactSeq (by assumption)
    | exact safeCompactMap (by assumption)
    | solve_by_elim (maxDepth := 4) [safeOptSep,safeOptInline,safeIndent,safeDash,safeQuestion,safeColon,safeComma,safeSeqClose,safeMapClose,safeComments,safeSep,safeBlockLiteral',safeBlockFolded,safeBlockNode,safeBlockIndented,safeBlockMapEntry,safeBlockSeqEntries,safeBlockMapEntries,safeCompactSeq,safeCompactMap])


lemma props {n c s m ev} (h : TCNsProperties n c s m ev) (hm : SafeEnd m) :
    Balanced (inside c) .quiet .starter .mid s m none := by
  cases h with
  | tagFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact oneProp (.tag h1.1 (safeTag h1.1 hm))
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ha =>
        exact seq (oneProp (.tag h1.1 (safeTag h1.1 (safeSep hs.1))))
          (seq (oneSep (P:=.mid) (.sep hs.1))
            (weaken (R:=.mid) (S:=.mid) (oneProp (.anchor ha.1))))
  | anchorFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact oneProp (.anchor h1.1)
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ht =>
        exact seq (oneProp (.anchor h1.1))
          (seq (oneSep (P:=.mid) (.sep hs.1))
            (weaken (R:=.mid) (S:=.mid) (oneProp (.tag ht.1 (safeTag ht.1 hm)))))

lemma sepProps {n c s m ev} (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s m ev)
    (hm : SafeEnd m) : Balanced false .quiet .any .any s m none := by
  cases h with
  | none => exact empty
  | some _ _ _ hu => cases hu with
    | mk _ _ _ _ _ hs hp =>
      -- Block grammar properties can carry a context parameter not describing
      -- the enclosing flow stack. Both property shapes are also legal outside.
      cases hp with
      | tagFirst _ _ _ _ _ h1 h2 =>
        cases h2 with
        | none => exact seq (oneSep (P:=.any) (.sep hs.1)) (bcast (oneProp (.tag h1.1 (safeTag h1.1 hm))))
        | some _ _ _ hu =>
          cases hu with
          | mk _ _ _ _ _ hs2 ha => exact seq (oneSep (P:=.any) (.sep hs.1)) (seq (bcast (oneProp (.tag h1.1 (safeTag h1.1 (safeSep hs2.1)))))
                (seq (oneSep (P:=.any) (.sep hs2.1)) (bcast (oneProp (.anchor ha.1)))))
      | anchorFirst _ _ _ _ _ h1 h2 =>
        cases h2 with
        | none => exact seq (oneSep (P:=.any) (.sep hs.1)) (bcast (oneProp (.anchor h1.1)))
        | some _ _ _ hu =>
          cases hu with
          | mk _ _ _ _ _ hs2 ht => exact seq (oneSep (P:=.any) (.sep hs.1)) (seq (bcast (oneProp (.anchor h1.1)))
                (seq (oneSep (P:=.any) (.sep hs2.1)) (bcast (oneProp (.tag ht.1 (safeTag ht.1 hm))))))

lemma propsSep {n c s m ev} (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s m ev) :
    Balanced false .quiet .any .any s m none := by
  cases h with
  | none => exact empty
  | some _ _ _ hu => cases hu with
    | mk _ _ _ _ _ hp hs =>
      cases hp with
      | tagFirst _ _ _ _ _ h1 h2 =>
        cases h2 with
        | none => exact seq (bcast (oneProp (.tag h1.1 (safeTag h1.1 (safeSep hs.1))))) (oneSep (P:=.any) (.sep hs.1))
        | some _ _ _ hu => cases hu with
          | mk _ _ _ _ _ hs2 ha => exact seq (seq (bcast (oneProp (.tag h1.1 (safeTag h1.1 (safeSep hs2.1)))))
                (seq (oneSep (P:=.any) (.sep hs2.1)) (bcast (oneProp (.anchor ha.1))))) (oneSep (P:=.any) (.sep hs.1))
      | anchorFirst _ _ _ _ _ h1 h2 =>
        cases h2 with
        | none => exact seq (bcast (oneProp (.anchor h1.1))) (oneSep (P:=.any) (.sep hs.1))
        | some _ _ _ hu => cases hu with
          | mk _ _ _ _ _ hs2 ht => exact seq (seq (bcast (oneProp (.anchor h1.1)))
                (seq (oneSep (P:=.any) (.sep hs2.1)) (bcast (oneProp (.tag ht.1 (safeTag ht.1 (safeSep hs.1))))))) (oneSep (P:=.any) (.sep hs.1))
lemma colon_follow_at {n : Nat} {c : YamlContext} {s m f : SurfPos} {ev : List Event}
    (h : GLit ':' s m) (ht : Tail n c m f ev) (hf : EFollow n c f) :
    OrdinaryColonFollow m.chars := by
  have hcf : ColonFollow m.chars := by
    obtain ⟨rest,k,_,hm,hcf⟩ := colon_follow h ht hf
    rw [hm]; exact hcf
  refine ⟨hcf,?_,?_⟩
  all_goals
    cases h with
    | mk rest col =>
      rcases tail_follow ht hf (by simp) with hh | he
      · cases rest with
        | nil => simp
        | cons d ds =>
          simp [SepHead] at hh
          rcases hh with rfl | rfl | rfl | rfl | ⟨rfl,_⟩ <;> simp
      · cases rest with
        | nil => simp
        | cons d ds =>
          simp [EStop] at he
          rcases he with rfl | rfl | rfl <;> simp


/-- A real flow node begins on its first significant source character,
not on a separator belonging to a neighbouring entry. -/
lemma props_start {n c s m ev} (h : TCNsProperties n c s m ev) : skipSep s = s := by
  cases h with
  | tagFirst _ _ _ _ _ ht _ =>
    obtain ⟨_,_,rfl⟩ := tag_head ht.1
    simp [skipSep,skip]
  | anchorFirst _ _ _ _ _ ha _ =>
    obtain ⟨_,_,rfl⟩ := anchor_head ha.1
    simp [skipSep,skip]

lemma flow_content_start {n c s m ev} (h : TFlowContent n c s m ev) : skipSep s = s := by
  cases h with
  | plain _ _ _ _ hp => exact (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (plain_contentHead hp)).1
  | singleQ _ _ _ _ hp => exact (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (sq_contentHead hp)).1
  | doubleQ _ _ _ _ hp => exact (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (dq_contentHead hp)).1
  | flowSeq _ _ _ _ _ hp => cases hp <;> cases ‹GLit '[' _ _› <;> simp [skipSep,skip]
  | flowMap _ _ _ _ _ hp => cases hp <;> cases ‹GLit '{' _ _› <;> simp [skipSep,skip]

lemma flow_node_start {n c s m ev} (h : TFlowNode n c s m ev) : skipSep s = s := by
  cases h with
  | alias _ _ _ _ _ ha => obtain ⟨_,_,rfl⟩ := alias_head ha.1; simp [skipSep,skip]
  | content _ _ _ _ _ hc => exact flow_content_start hc
  | propsContent _ _ _ _ _ _ _ _ hp _ _ _ => exact props_start hp
  | propsEmpty _ _ _ _ _ hp => exact props_start hp

lemma json_content_start {n c s m ev} (h : TCFlowJsonContent n c s m ev) : skipSep s = s := by
  cases h with
  | singleQ _ _ _ _ hp => exact (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (sq_contentHead hp)).1
  | doubleQ _ _ _ _ hp => exact (L4YAML.Tests.Guards.GrammarTapeNext.content_starts (dq_contentHead hp)).1
  | flowSeq _ _ _ _ _ hp => cases hp <;> cases ‹GLit '[' _ _› <;> simp [skipSep,skip]
  | flowMap _ _ _ _ _ hp => cases hp <;> cases ‹GLit '{' _ _› <;> simp [skipSep,skip]

lemma json_node_start {n c s m ev} (h : TCFlowJsonNode n c s m ev) : skipSep s = s := by
  cases h with
  | content _ _ _ _ _ hc => exact json_content_start hc
  | propsContent _ _ _ _ _ _ _ _ hp _ _ => exact props_start hp

lemma props_key_head {n c s m ev} (h : TCNsProperties n c s m ev) : KeyHead s := by
  cases h with
  | tagFirst _ _ _ _ _ ht _ =>
    obtain ⟨_,_,rfl⟩ := tag_head ht.1
    exact .inr (.inr (.inl rfl))
  | anchorFirst _ _ _ _ _ ha _ =>
    obtain ⟨_,_,rfl⟩ := anchor_head ha.1
    exact .inr (.inl rfl)

lemma flow_node_key_head {n c s m ev} (hctx : inside c = true) (h : TFlowNode n c s m ev) : KeyHead s := by
  cases h with
  | alias _ _ _ _ _ ha => obtain ⟨_,_,rfl⟩ := alias_head ha.1; exact .inl rfl
  | content _ _ _ _ _ hc =>
    exact .inr (.inr (.inr ⟨c,by cases c <;> simp_all [inside,FlowCtx],content_head hc⟩))
  | propsContent _ _ _ _ _ _ _ _ hp _ _ _ => exact props_key_head hp
  | propsEmpty _ _ _ _ _ hp => exact props_key_head hp

lemma json_node_key_head {n c s m ev} (hctx : inside c = true) (h : TCFlowJsonNode n c s m ev) : KeyHead s := by
  cases h with
  | content _ _ _ _ _ hc =>
    exact .inr (.inr (.inr ⟨c,by cases c <;> simp_all [inside,FlowCtx],jsonContent_head hc⟩))
  | propsContent _ _ _ _ _ _ _ _ hp _ _ => exact props_key_head hp

mutual
lemma tBlockNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TBlockNode n c s m ev → SafeEnd m → Balanced false .quiet .any .any s m none
  | .blockLiteral _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => seq (oneSep (P:=.any) (.sep h0)) (seq (propsSep h1) (bcast (oneOutside (.literal h3 h4))))
  | .blockFolded _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => seq (oneSep (P:=.any) (.sep h0)) (seq (propsSep h1) (bcast (oneOutside (.folded h3 h4))))
  | .blockSeq _ _ _ _ _ _ _ _ _ h0 h1 h2, hm => seq (sepProps h0 (by safe_boundary)) (seq (oneSep (P:=.any) (.comments h1)) (tBlockSeqEntriesTape h2 (by safe_boundary)))
  | .blockMap _ _ _ _ _ _ _ _ _ h0 h1 h2, hm => seq (sepProps h0 (by safe_boundary)) (seq (oneSep (P:=.any) (.comments h1)) (tBlockMapEntriesTape h2 (by safe_boundary)))
  | .flowInBlock _ _ _ _ _ _ _ h0 _ h2 h3, hm => seq (oneSep (P:=.any) (.sep h0)) (seq (bcast (tFlowNodeTape h2 (by safe_boundary) (by simp [inside]) (fun _ => sslcomments_trailing h3))) (oneSep (P:=.any) (.comments h3)))
  | .emptyNode _ _ _ _ h0, hm => oneSep (P:=.any) (.comments h0)

lemma tBlockIndentedTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TBlockIndented n c s m ev → SafeEnd m → Balanced false .quiet .any .any s m none
  | .compactSeq _ _ _ _ _ _ _ h0 h1, hm => seq (oneSep (P:=.any) (.indent h0)) (tCompactSeqTape h1 (by safe_boundary))
  | .compactMap _ _ _ _ _ _ _ h0 h1, hm => seq (oneSep (P:=.any) (.indent h0)) (tCompactMapTape h1 (by safe_boundary))
  | .node _ _ _ _ _ h0, hm => tBlockNodeTape h0 (by safe_boundary)
  | .empty _ _ _ _ h0, hm => oneSep (P:=.any) (.comments h0)

lemma tBlockSeqEntriesTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockSeqEntries n s m ev → SafeEnd m → Balanced false .quiet .any .any s m none
  | .single _ _ _ _ _ _ _ h0 h1 _ h3, hm => seq (oneSep (P:=.any) (.indent h0)) (seq (bcast (oneDash (.dash h1))) (tBlockIndentedTape h3 (by safe_boundary)))
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => seq (oneSep (P:=.any) (.indent h0)) (seq (bcast (oneDash (.dash h1))) (seq (tBlockIndentedTape h3 (by safe_boundary)) (tBlockSeqEntriesTape h4 (by safe_boundary))))

lemma tBlockMapEntryTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockMapEntry n s m ev → SafeEnd m → Balanced false .quiet .any .any s m none
  | .explicit _ _ _ _ _ _ _ _ _ h0 _ h2 h3 h4 _ h6, hm => seq (bcast (oneQuestionBlock (.question h0 (Or.inl rfl)))) (seq (tBlockIndentedTape h2 (by safe_boundary)) (seq (oneSep (P:=.any) (.indent h3)) (seq (bcast (blockColon (.colon h4 (Or.inl rfl)))) (tBlockIndentedTape h6 (by safe_boundary)))))
  | .explicitEmpty _ _ _ _ _ h0 _ h2, hm => seq (bcast (oneQuestionBlock (.question h0 (Or.inl rfl)))) (tBlockIndentedTape h2 (by safe_boundary))
  | .implicitKeyNode _ _ _ _ _ _ _ h0 h1 h2, hm => seq (tImplicitKeyTape h0 (by safe_boundary) (colon_trailing h1)) (seq (bcast (blockColon (.colon h1 (Or.inl rfl)))) (tBlockNodeTape h2 (by safe_boundary)))
  | .implicitKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm => seq (tImplicitKeyTape h0 (by safe_boundary) (colon_trailing h1)) (seq (bcast (blockColon (.colon h1 (Or.inl rfl)))) (oneSep (P:=.any) (.comments h2)))
  | .emptyKeyNode _ _ _ _ _ h0 h1, hm => seq (bcast (blockColon (.colon h0 (Or.inl rfl)))) (tBlockNodeTape h1 (by safe_boundary))
  | .emptyKeyEmpty _ _ _ _ h0 h1, hm => seq (bcast (blockColon (.colon h0 (Or.inl rfl)))) (oneSep (P:=.any) (.comments h1))

lemma tBlockMapEntriesTape {n : Nat} {s m : SurfPos} {ev : List Event} : TBlockMapEntries n s m ev → SafeEnd m → Balanced false .quiet .any .any s m none
  | .single _ _ _ _ _ h0 h1, hm => seq (oneSep (P:=.any) (.indent h0)) (tBlockMapEntryTape h1 (by safe_boundary))
  | .cons _ _ _ _ _ _ _ h0 h1 _ h3, hm => seq (oneSep (P:=.any) (.indent h0)) (seq (tBlockMapEntryTape h1 (by safe_boundary)) (tBlockMapEntriesTape h3 (by safe_boundary)))

lemma tCompactSeqTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactSeq n s m ev → SafeEnd m → Balanced false .quiet .any .any s m none
  | .mk _ _ _ _ _ _ _ h0 _ h2 h3, hm => seq (bcast (oneDash (.dash h0))) (seq (tBlockIndentedTape h2 (by safe_boundary)) (tCompactSeqTailTape h3 (by safe_boundary)))

lemma tCompactSeqTailTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactSeqTail n s m ev → SafeEnd m → Balanced false .quiet .any .any s m none
  | .nil _ _, hm => empty
  | .cons _ _ _ _ _ _ _ _ h0 h1 _ h3 h4, hm => seq (oneSep (P:=.any) (.indent h0)) (seq (bcast (oneDash (.dash h1))) (seq (tBlockIndentedTape h3 (by safe_boundary)) (tCompactSeqTailTape h4 (by safe_boundary))))

lemma tCompactMapTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactMap n s m ev → SafeEnd m → Balanced false .quiet .any .any s m none
  | .mk _ _ _ _ _ _ h0 h1, hm => seq (tBlockMapEntryTape h0 (by safe_boundary)) (tCompactMapTailTape h1 (by safe_boundary))

lemma tCompactMapTailTape {n : Nat} {s m : SurfPos} {ev : List Event} : TCompactMapTail n s m ev → SafeEnd m → Balanced false .quiet .any .any s m none
  | .nil _ _, hm => empty
  | .cons _ _ _ _ _ _ _ h0 _ h2 h3, hm => seq (oneSep (P:=.any) (.indent h0)) (seq (tBlockMapEntryTape h2 (by safe_boundary)) (tCompactMapTailTape h3 (by safe_boundary)))

lemma tImplicitKeyTape {s m : SurfPos} {ev : List Event} : TImplicitKey s m ev → SafeEnd m → TrailingEnd m → Balanced false .quiet .any .any s m none
  | .jsonKey _ _ _ _ h0 h1, hm, ht => seq (bcast (tFlowNodeTape h0 (by safe_boundary) (by simp [inside]) (fun _ => inline_trailing h1 ht))) (optSep (P:=.any) (fun h => oneSep (.inlineSep h)) h1)
  | .yamlKey _ _ _ h0 h1, hm, ht => seq (bcast (onePlain (.plain h0 rfl (by simp [FlowGuard,inside])))) (optSep (P:=.any) (fun h => oneSep (.inlineSep h)) h1)

lemma tFlowNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowNode n c s m ev → SafeEnd m → (inside c = true → FStop n c m) → OuterEnd (inside c) m → Balanced (inside c) .quiet .starter .node s m none
  | .alias _ _ _ _ _ h0, hm, hf, ht => onePlain (.alias h0.1 ht)
  | .content _ _ _ _ _ h0, hm, hf, ht => tFlowContentTape h0 (by safe_boundary) hf ht
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3, hm, hf, ht => seq (props h0 (by safe_boundary)) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (tFlowContentTape h3 (by safe_boundary) hf ht)))
  | .propsEmpty _ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (props h0 (by safe_boundary))

lemma tFlowContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowContent n c s m ev → SafeEnd m → (inside c = true → FStop n c m) → OuterEnd (inside c) m → Balanced (inside c) .quiet .starter .node s m none
  | .plain _ _ _ _ h0, hm, hf, ht => onePlain (.plain h0 rfl (hf))
  | .flowSeq _ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (tFlowSequenceTape h0 (by safe_boundary) ht)
  | .flowMap _ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (tFlowMappingTape h0 (by safe_boundary) ht)
  | .singleQ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (oneJson (.quotedSingle h0 (safeSingle h0 (by safe_boundary)) ht))
  | .doubleQ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (oneJson (.quotedDouble h0 ht))

lemma tCFlowJsonContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonContent n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced (inside c) .quiet .starter .json s m none
  | .flowSeq _ _ _ _ _ h0, hm, ht => tFlowSequenceTape h0 (by safe_boundary) ht
  | .flowMap _ _ _ _ _ h0, hm, ht => tFlowMappingTape h0 (by safe_boundary) ht
  | .singleQ _ _ _ _ h0, hm, ht => oneJson (.quotedSingle h0 (safeSingle h0 (by safe_boundary)) ht)
  | .doubleQ _ _ _ _ h0, hm, ht => oneJson (.quotedDouble h0 ht)

lemma tCFlowJsonNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonNode n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced (inside c) .quiet .starter .json s m none
  | .content _ _ _ _ _ h0, hm, ht => tCFlowJsonContentTape h0 (by safe_boundary) ht
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2, hm, ht => seq (props h0 (by safe_boundary)) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.json) (tCFlowJsonContentTape h2 (by safe_boundary) ht)))

lemma tFlowSequenceTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSequence n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced (inside c) .quiet .starter .json s m none
  | .empty _ _ _ _ _ _ h0 h1 h2, hm, ht => surroundSeq h0 (weaken (R:=.fresh) (S:=.any) (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1)) h2 ht
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, ht => surroundSeq h0 (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1) (tFlowSeqEntriesTape (inside_inFlowCtx _) h2 (by safe_boundary) (litStop_of_lit h3 (by simp)))) h3 ht

lemma tFlowSeqEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowSeqEntries n c s m ev → SafeEnd m → EStop m → Balanced true .entry .fresh .any s m none
  | .single _ _ _ _ _ _ h0 h1, hm, hf => entryify (weaken (R:=.fresh) (S:=.any) (seq (tFlowSeqEntryTape hctx h0 (by safe_boundary) ⟨_,h1,hf⟩) (optSep (P:=.node) (fun h => oneSep (.sep h)) h1)))
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => entryify (seq (tFlowSeqEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (oneComma (.comma h2)) (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h3) (tFlowSeqEntriesTape hctx h4 (by safe_boundary) hf)))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, hf => entryify (weaken (R:=.fresh) (S:=.any) (seq (tFlowSeqEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (oneComma (.comma h2)) (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h3)))))

lemma tFlowSeqEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowSeqEntry n c s m ev → SafeEnd m → EFollow n c m → Balanced true .entry .fresh .node s m none
  | .node _ _ _ _ _ h0, hm, hf => entryify (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 hline h3 h4 h5, hm, hf =>
      entryify (seq (seqKeySpan
        (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3)) (fun _ => key_fstop h1 h3 (Or.inr ⟨_,h4,h5⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))
          (optSep (P:=.node) (fun h => oneSep (.sep h)) h1))
        (flow_node_key_head hctx h0) (flow_node_start h0) ((gopt_suffix (fun _ _ => sSeparate_suffix) h1).trans (tFlowNode_suffix h0)) hline h3
        (pieceWeaken (Q:=.node) (ownColon (.colon h3 (Or.inr (colon_follow_at h3 (Or.inr ⟨_,h4,h5⟩) hf))))))
        (seq (oneSep (P:=.mid) (.sep h4)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h5 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 hline h3, hm, hf =>
      entryify (weaken (R:=.fresh) (S:=.node) (seqKeySpan
        (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3)) (fun _ => key_fstop h1 h3 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))
          (optSep (P:=.node) (fun h => oneSep (.sep h)) h1))
        (flow_node_key_head hctx h0) (flow_node_start h0) ((gopt_suffix (fun _ _ => sSeparate_suffix) h1).trans (tFlowNode_suffix h0)) hline h3
        (pieceWeaken (Q:=.node) (ownColon (.colon h3 (Or.inr (colon_follow_at h3 (Or.inl ⟨rfl,rfl⟩) hf)))))))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 hline h3 h4 h5, hm, hf =>
      entryify (seq (seqKeySpan
        (seq (weaken (R:=.fresh) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h3)) (fun hf0 => by rw [hctx] at hf0; cases hf0))))
          (optSep (P:=.json) (fun h => oneSep (.sep h)) h1))
        (json_node_key_head hctx h0) (json_node_start h0) ((gopt_suffix (fun _ _ => sSeparate_suffix) h1).trans (tCFlowJsonNode_suffix h0)) hline h3 (ownGlued (.gluedColon h3)))
        (seq (optSep (P:=.mid) (fun h => oneSep (.sep h)) h4) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h5 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf =>
      entryify (seq (seqExplicitSpan h0 (question_separation h0 h1)
        (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (optSep (P:=.json) (fun h => oneSep (.sep h)) h3)))
        h4 (ownGlued (.gluedColon h4)))
        (seq (optSep (P:=.mid) (fun h => oneSep (.sep h)) h5) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf =>
      entryify (seq (seqExplicitSpan h0 (question_separation h0 h1)
        (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inr ⟨_,h5,h6⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (optSep (P:=.node) (fun h => oneSep (.sep h)) h3)))
        h4 (pieceWeaken (Q:=.node) (ownColon (.colon h4 (Or.inr (colon_follow_at h4 (Or.inr ⟨_,h5,h6⟩) hf))))))
        (seq (oneSep (P:=.mid) (.sep h5)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf =>
      entryify (weaken (R:=.fresh) (S:=.node) (seqExplicitSpan h0 (question_separation h0 h1)
        (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (optSep (P:=.node) (fun h => oneSep (.sep h)) h3)))
        h4 (pieceWeaken (Q:=.node) (ownColon (.colon h4 (Or.inr (colon_follow_at h4 (Or.inl ⟨rfl,rfl⟩) hf)))))))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm, hf => entryify (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1, hm, hf => entryify (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (oneSep (P:=.mid) (.sep h1))))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm, hf => entryify (seq ((emptyColon (.colon h0 (Or.inr (colon_follow_at h0 (Or.inr ⟨_,h1,h2⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))
  | .emptyKeyEmpty _ _ _ _ h0, hm, hf => entryify (weaken (R:=.fresh) (S:=.node) ((emptyColon (.colon h0 (Or.inr (colon_follow_at h0 (Or.inl ⟨rfl,rfl⟩) hf))))))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf =>
      entryify (seq (seqExplicitSpan h0 (question_separation h0 h1) (oneSep (P:=.mid) (.sep h1))
        h2 (pieceWeaken (Q:=.mid) (ownColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf))))))
        (seq (oneSep (P:=.mid) (.sep h3)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm, hf =>
      entryify (weaken (R:=.fresh) (S:=.node) (seqExplicitSpan h0 (question_separation h0 h1) (oneSep (P:=.mid) (.sep h1))
        h2 (pieceWeaken (Q:=.mid) (ownColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf)))))))

lemma tFlowMappingTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapping n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced (inside c) .quiet .starter .json s m none
  | .empty _ _ _ _ _ _ h0 h1 h2, hm, ht => surroundMap h0 (weaken (R:=.fresh) (S:=.any) (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1)) h2 ht
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, ht => surroundMap h0 (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1) (tFlowMapEntriesTape (inside_inFlowCtx _) h2 (by safe_boundary) (litStop_of_lit h3 (by simp)))) h3 ht

lemma tFlowMapEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowMapEntries n c s m ev → SafeEnd m → EStop m → Balanced true .entry .fresh .any s m (some false)
  | .single _ _ _ _ _ _ h0 h1, hm, hf => entryify (weaken (R:=.fresh) (S:=.any) (seq (tFlowMapEntryTape hctx h0 (by safe_boundary) ⟨_,h1,hf⟩) (optSep (P:=.node) (fun h => oneSep (.sep h)) h1)))
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => entryify (seq (tFlowMapEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (oneComma (.comma h2)) (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h3) (tFlowMapEntriesTape hctx h4 (by safe_boundary) hf)))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, hf => entryify (weaken (R:=.fresh) (S:=.any) (seq (tFlowMapEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (oneComma (.comma h2)) (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h3)))))

lemma tFlowMapEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowMapEntry n c s m ev → SafeEnd m → EFollow n c m → Balanced true .entry .fresh .node s m (some false)
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => entryify (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inr ⟨_,h5,h6⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h3) (seq (weaken (R:=.node) (S:=.mid) (oneColon (.colon h4 (Or.inr (colon_follow_at h4 (Or.inr ⟨_,h5,h6⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h5)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))))))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => entryify (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h3) (weaken (R:=.node) (S:=.mid) (oneColon (.colon h4 (Or.inr (colon_follow_at h4 (Or.inl ⟨rfl,rfl⟩) hf))))))))))
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm, hf => entryify (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => entryify (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2)) (fun _ => key_fstop h1 h2 (Or.inr ⟨_,h3,h4⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (weaken (R:=.node) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h3)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))))
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2, hm, hf => entryify (weaken (R:=.fresh) (S:=.node) (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2)) (fun _ => key_fstop h1 h2 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (weaken (R:=.node) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf))))))))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => entryify (seq (weaken (R:=.fresh) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h2)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (.sep h)) h1) (seq (oneGluedColon (.gluedColon h2)) (seq (optSep (P:=.mid) (fun h => oneSep (.sep h)) h3) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => entryify (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (.sep h)) h3) (seq (oneGluedColon (.gluedColon h4)) (seq (optSep (P:=.mid) (fun h => oneSep (.sep h)) h5) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))))))
  | .bareKey _ _ _ _ _ h0, hm, hf => entryify (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm, hf => entryify (seq (weaken (R:=.fresh) (S:=.mid) (oneColon (.colon h0 (Or.inr (colon_follow_at h0 (Or.inr ⟨_,h1,h2⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))
  | .emptyKeyEmpty _ _ _ _ h0, hm, hf => entryify (weaken (R:=.fresh) (S:=.node) (weaken (R:=.fresh) (S:=.mid) (oneColon (.colon h0 (Or.inr (colon_follow_at h0 (Or.inl ⟨rfl,rfl⟩) hf))))))
  | .explicitEmptyNodes _ _ _ _ _ h0 h1, hm, hf => entryify (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (oneSep (P:=.mid) (.sep h1))))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => entryify (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h3)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0))))))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm, hf => entryify (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf))))))))

end













end L4YAML.Tests.Guards.GrammarOwnedColonGrammar
