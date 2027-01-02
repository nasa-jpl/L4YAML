module
public import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock
public import L4YAML.Proofs.Serialization.TraceOf.Document

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
namespace L4YAML.Tests.Guards.GrammarContextTape

/-- Each non-structural fragment carries its exact original grammar production
and positions, rather than a guessed lexer classification. -/
inductive Neutral : SurfPos → SurfPos → Prop where
  | sep {n c s m} : SSeparate n c s m → Neutral s m
  | inlineSep {s m} : SSeparateInLine s m → Neutral s m
  | indent {n s m} : SIndent n s m → Neutral s m
  | comments {s m} : SSLComments s m → Neutral s m
  | lineComment {s m} : SLComment s m → Neutral s m
  | docPrefix {s m} : SLDocumentPrefix s m → Neutral s m
  | directive {s m} : SLDirective s m → Neutral s m
  | docStart {s m} : SCDirectivesEnd s m → Neutral s m
  | docEnd {s m} : SCDocumentEnd s m → Neutral s m
  | emptyNode {s m} : SENode s m → Neutral s m
  | quotedSingle {n c s m} : SCSingleQuoted n c s m → NotQuote m → Neutral s m
  | quotedDouble {n c s m} : SCDoubleQuoted n c s m → Neutral s m
  | literal {n s m} : SCLLiteral n s m → BlockScalarEnd (SCLLiteral n) n s m → Neutral s m
  | folded {n s m} : SCLFolded n s m → BlockScalarEnd (SCLFolded n) n s m → Neutral s m
  | tag {s m} : SCNsTagProperty s m → TagStop m → Neutral s m
  | anchor {s m} : SCNsAnchorProperty s m → Neutral s m
  | alias {s m} : SCNsAliasNode s m → Neutral s m
  | dash {s m} : GLit '-' s m → Neutral s m
  | question {s m} : GLit '?' s m → Neutral s m
  | colon {s m} : GLit ':' s m → Neutral s m
  | comma {s m} : GLit ',' s m → Neutral s m

def inside (c : YamlContext) : Bool :=
  match c with
  | .flowIn | .flowKey => true
  | _ => false

@[simp] lemma inside_inFlowCtx (c : YamlContext) : inside (inFlowCtx c) = true := by
  cases c <;> rfl

/-- The grammar's exact structural role, with the flow stack at both ends.
true stands for a sequence and false for a mapping. -/
inductive Fragment : SurfPos → SurfPos → List Bool → List Bool → Prop where
  | neutral {s m stack} : Neutral s m → Fragment s m stack stack
  | plain {n c s m stack} : SNsPlain n c s m → (!stack.isEmpty) = inside c → Fragment s m stack stack
  | seqOpen {s m stack} : GLit '[' s m → Fragment s m stack (true :: stack)
  | seqClose {s m stack} : GLit ']' s m → Fragment s m (true :: stack) stack
  | mapOpen {s m stack} : GLit '{' s m → Fragment s m stack (false :: stack)
  | mapClose {s m stack} : GLit '}' s m → Fragment s m (false :: stack) stack

/-- Typed, positioned grammar receipt tape. Concatenation retains the exact
boundary and the actual flow orientation, not just a count. -/
inductive Tape : SurfPos → SurfPos → List Bool → List Bool → Prop where
  | nil {s stack} : Tape s s stack stack
  | atom {s m a b} : Fragment s m a b → Tape s m a b
  | append {s m f a b c} : Tape s m a b → Tape m f b c → Tape s f a c

abbrev Balanced (mode : Bool) (s m : SurfPos) :=
  ∀ stack, (!stack.isEmpty) = mode → Tape s m stack stack

lemma one {mode s m} (h : Neutral s m) : Balanced mode s m := fun _ _ => .atom (.neutral h)
lemma join {mode s m f} (a : Balanced mode s m) (b : Balanced mode m f) : Balanced mode s f :=
  fun stack hm => .append (a stack hm) (b stack hm)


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

lemma props {mode : Bool} {n c s m ev} (h : TCNsProperties n c s m ev) (hm : SafeEnd m) : Balanced mode s m := by
  cases h with
  | tagFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact one (.tag h1.1 (safeTag h1.1 hm))
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ha =>
        exact join (one (.tag h1.1 (safeTag h1.1 (safeSep hs.1))))
          (join (one (.sep hs.1)) (one (.anchor ha.1)))
  | anchorFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => exact one (.anchor h1.1)
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ht =>
        exact join (one (.anchor h1.1))
          (join (one (.sep hs.1)) (one (.tag ht.1 (safeTag ht.1 hm))))

lemma sepProps {mode : Bool} {n c s m ev} (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) s m ev)
    (hm : SafeEnd m) : Balanced mode s m := by
  cases h with
  | none => exact fun _ _ => .nil
  | some _ _ _ hu => cases hu with
    | mk _ _ _ _ _ hs hp => exact join (one (.sep hs.1)) (props hp hm)
lemma propsSep {mode : Bool} {n c s m ev} (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s m ev) : Balanced mode s m := by
  cases h with
  | none => exact fun _ _ => .nil
  | some _ _ _ hu => cases hu with
    | mk _ _ _ _ _ hp hs => exact join (props hp (safeSep hs.1)) (one (.sep hs.1))














end L4YAML.Tests.Guards.GrammarContextTape
