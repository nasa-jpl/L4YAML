module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleTape

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarContextTape (inside inside_inFlowCtx)
open L4YAML.Tests.Guards.GrammarRoleTape
open L4YAML.Tests.Guards.GrammarFlowFollowTape (FlowGuard)
open L4YAML.Tests.Guards.GrammarOuterTrailing
namespace L4YAML.Tests.Guards.GrammarRoleGrammar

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



lemma sepProps {n c s m ev} (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s m ev)
    (hm : SafeEnd m) : Balanced false .any .any s m := by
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
    Balanced false .any .any s m := by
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















end L4YAML.Tests.Guards.GrammarRoleGrammar
