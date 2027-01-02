module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockPlainReplay
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonGrammar

@[expose] public section

open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarOwnedColonTape
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Read Action Can)
open L4YAML.Tests.Guards.GrammarContextTape (inside)
open L4YAML.Tests.Guards.GrammarAtomicPlan (blank_native)
namespace L4YAML.Tests.Guards.GrammarBlockOwnerPlan

/-- A value's source floor belongs to a concrete source producer, not to the
column of the current native cursor or to an arbitrary outside lexical read. -/
inductive Owner where
  | root (start : SurfPos)
  | sequence (dash : SurfPos)
  | explicitKey (question : SurfPos)
  | explicitValue (colon : SurfPos)
  | implicitValue (key colon : SurfPos)
  | emptyValue (colon : SurfPos)

def Owner.floor : Owner → Nat
  | .root _ => 0
  | .sequence s | .explicitKey s | .explicitValue s | .emptyValue s => s.col+1
  | .implicitValue key _ => key.col+1

/-- The next source object is the end, a document marker, or a lower
indentation. The document-field alternative is essential at floor zero. -/
def OwnerFollow (n : Nat) (r : SurfPos) : Prop :=
  DocFollow (skipSep r) ∨ (skipSep r).col < n

lemma follow_mono {n k : Nat} {r : SurfPos} (h : OwnerFollow n r) (hk : n≤k) : OwnerFollow k r :=
  h.elim Or.inl (fun hn => .inr (Nat.lt_of_lt_of_le hn hk))

/-- Ends of actual block nodes are line starts or EOF. -/
def AtLine (r : SurfPos) : Prop := r.col=0 ∨ r.chars=[]

lemma sbcomment_atLine {q r : SurfPos} (h : SBComment q r) : AtLine r := by
  cases h with
  | eof _ => exact .inr rfl
  | «break» _ _ hb => cases hb <;> exact .inl rfl

lemma slcomment_atLine {q r : SurfPos} (h : SLComment q r) : AtLine r := by
  cases h with | mk _ _ _ _ _ hb => exact sbcomment_atLine hb

lemma line_comments_atLine {q r : SurfPos} (h : GStar SLComment q r) (hq : AtLine q) : AtLine r := by
  induction h with
  | nil => exact hq
  | cons _ _ _ h1 _ ih => exact ih (slcomment_atLine h1)

lemma sslcomments_atLine {q r : SurfPos} (h : SSLComments q r) : AtLine r := by
  cases h with
  | startOfLine _ _ hh => exact line_comments_atLine hh (.inl rfl)
  | withComment _ _ _ hs hg =>
    exact line_comments_atLine hg (by cases hs <;> exact sbcomment_atLine (by assumption))

/-- The owner is the actual preceding producer, including the original
implicit key's column.  Preparation may consume only genuine source
separation and properties, never a different block node. -/
inductive OwnerStart : Owner → SurfPos → Prop where
  | root (q) : OwnerStart (.root q) q
  | sequence {q r} : GLit '-' q r → OwnerStart (.sequence q) r
  | explicitKey {q r} : GLit '?' q r → OwnerStart (.explicitKey q) r
  | explicitValue {q r} : GLit ':' q r → OwnerStart (.explicitValue q) r
  | implicitValue {key q r} : GLit ':' q r → key.col≤q.col → OwnerStart (.implicitValue key q) r
  | emptyValue {q r} : GLit ':' q r → OwnerStart (.emptyValue q) r

lemma owner_start_ge {o : Owner} {q : SurfPos} (h : OwnerStart o q) : o.floor≤q.col := by
  cases h with
  | root => simp [Owner.floor]
  | sequence h | explicitKey h | explicitValue h | emptyValue h => cases h; simp [Owner.floor]
  | implicitValue h hk => cases h; simp [Owner.floor] at *; omega

inductive PrepStep (n : Nat) : SurfPos → SurfPos → Prop where
  | sep {c q r} : SSeparate n c q r → PrepStep n q r
  | propertiesSep {c d q m r ev} : TCNsProperties n c q m ev → SSeparate n d m r → PrepStep n q r

def Custody (o : Owner) (q : SurfPos) : Prop :=
  ∃ s, OwnerStart o s ∧ GStar (PrepStep o.floor) s q

lemma custody_start {o : Owner} {q : SurfPos} (h : OwnerStart o q) : Custody o q :=
  ⟨q,h,.nil _⟩

lemma custody_step {o : Owner} {q r : SurfPos} (h : Custody o q)
    (hs : PrepStep o.floor q r) : Custody o r := by
  obtain ⟨s,ho,ht⟩ := h
  exact ⟨s,ho,L4YAML.Proofs.Serialization.TraceOf.gstar_append ht (.cons _ _ _ hs (.nil _))⟩

lemma custody_ge {o : Owner} {q : SurfPos} (h : Custody o q) : o.floor≤q.col := by
  obtain ⟨s,ho,ht⟩ := h
  have hg := owner_start_ge ho
  clear ho
  induction ht with
  | nil => exact hg
  | cons _ _ _ h _ ih =>
    apply ih
    cases h with
    | sep h => exact sep_ge h hg
    | propertiesSep h hs => exact sep_ge hs (props_ge hg h)

lemma custody_optProps {o : Owner} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (ho : o.floor=n) (hc : Custody o q)
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) q r ev) : Custody o r := by
  cases h with
  | none => exact hc
  | some _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hp hs =>
      exact custody_step hc (by rw [ho]; exact .propertiesSep hp hs.1)

/-- Only actual non-scalar leaf/collection producers inhabit this form.
An arbitrary balanced tape containing a weak plain Read does not. -/
inductive Ordinary : SurfPos → SurfPos → Prop where
  | tag {q r} : SCNsTagProperty q r → TagStop r → Ordinary q r
  | anchor {q r} : SCNsAnchorProperty q r → Ordinary q r
  | alias {q r} : SCNsAliasNode q r → TrailingEnd r → Ordinary q r
  | singleQuote {n c q r} : SCSingleQuoted n c q r → NotQuote r → TrailingEnd r → Ordinary q r
  | doubleQuote {n c q r} : SCDoubleQuoted n c q r → TrailingEnd r → Ordinary q r
  | flowSeq {n c q r ev} : TFlowSequence n c q r ev → inside c=false → SafeEnd r → TrailingEnd r → Ordinary q r
  | flowMap {n c q r ev} : TFlowMapping n c q r ev → inside c=false → SafeEnd r → TrailingEnd r → Ordinary q r


inductive ColonOwner : Owner → SurfPos → Prop where
  | explicitValue (q) : ColonOwner (.explicitValue q) q
  | implicitValue (key q) : ColonOwner (.implicitValue key q) q
  | emptyValue (q) : ColonOwner (.emptyValue q) q

/-- Atomic source schedule separates non-scalar native steps, retains
the producer for each scalar, and records the _original_ key's colon or
the node's trailing comments and lower-indent/document continuation. -/
inductive Piece : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Piece q r
  | other {q r} : Ordinary q r → Piece q r
  | dash {q r} : GLit '-' q r → blankHead r.chars=true → Piece q r
  | question {q r} : GLit '?' q r → BlockQuestionAt r → Piece q r
  | colon {q r} (o : Owner) : ColonOwner o q → GLit ':' q r → colonAt q=true → Piece q r
  | literal {q r} (o : Owner) : Custody o q → SCLLiteral o.floor q r → BlockScalarEnd (SCLLiteral o.floor) o.floor q r → Piece q r
  | folded {q r} (o : Owner) : Custody o q → SCLFolded o.floor q r → BlockScalarEnd (SCLFolded o.floor) o.floor q r → Piece q r
  | plainKey {q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → Piece q r
  | plainNode {q r e} (o : Owner) :
      Custody o q → SNsPlainMultiLine o.floor .flowOut q r → SSLComments r e → OwnerFollow o.floor e → Piece q r

abbrev Plan := GStar Piece
lemma singleton {q r : SurfPos} (h : Piece q r) : Plan q r := .cons _ _ _ h (.nil _)
lemma sep {n : Nat} {c : YamlContext} {q r : SurfPos} (h : SSeparate n c q r) : Plan q r :=
  singleton (.trivia (sSeparate_suffix h) (sep_skip h))
lemma indent {n : Nat} {q r : SurfPos} (h : SIndent n q r) : Plan q r :=
  singleton (.trivia (sIndent_suffix h) (sindent_skip h))
lemma comments {q r : SurfPos} (h : SSLComments q r) : Plan q r :=
  singleton (.trivia (sslComments_suffix h) (sslComments_skip h))










-- The original block syntax's own endpoint, not a scanner observation.
mutual
lemma end_node {n c q r ev} : TBlockNode n c q r ev → AtLine r
  | .blockLiteral _ _ _ _ _ _ _ _ _ _ _ h => by obtain ⟨_,_,_,hc⟩ := h; exact sslcomments_atLine hc
  | .blockFolded _ _ _ _ _ _ _ _ _ _ _ h => by obtain ⟨_,_,_,hc⟩ := h; exact sslcomments_atLine hc
  | .blockSeq _ _ _ _ _ _ _ _ _ _ _ h => end_seq h
  | .blockMap _ _ _ _ _ _ _ _ _ _ _ h => end_map h
  | .flowInBlock _ _ _ _ _ _ _ _ _ _ h => sslcomments_atLine h
  | .emptyNode _ _ _ _ h => sslcomments_atLine h
lemma end_indented {n c q r ev} : TBlockIndented n c q r ev → AtLine r
  | .compactSeq _ _ _ _ _ _ _ _ h => end_compactSeq h
  | .compactMap _ _ _ _ _ _ _ _ h => end_compactMap h
  | .node _ _ _ _ _ h => end_node h
  | .empty _ _ _ _ h => sslcomments_atLine h
lemma end_seq {n q r ev} : TBlockSeqEntries n q r ev → AtLine r
  | .single _ _ _ _ _ _ _ _ _ _ h => end_indented h
  | .cons _ _ _ _ _ _ _ _ _ _ _ _ h => end_seq h
lemma end_mapEntry {n q r ev} : TBlockMapEntry n q r ev → AtLine r
  | .explicit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => end_indented h
  | .explicitEmpty _ _ _ _ _ _ _ h => end_indented h
  | .implicitKeyNode _ _ _ _ _ _ _ _ _ h => end_node h
  | .implicitKeyEmpty _ _ _ _ _ _ _ _ h => sslcomments_atLine h
  | .emptyKeyNode _ _ _ _ _ _ h => end_node h
  | .emptyKeyEmpty _ _ _ _ _ h => sslcomments_atLine h
lemma end_map {n q r ev} : TBlockMapEntries n q r ev → AtLine r
  | .single _ _ _ _ _ _ h => end_mapEntry h
  | .cons _ _ _ _ _ _ _ _ _ _ h => end_map h
lemma end_compactSeq {n q r ev} : TCompactSeq n q r ev → AtLine r
  | .mk _ _ _ _ _ _ _ _ _ h ht => end_compactSeqTail ht (end_indented h)
lemma end_compactSeqTail {n q r ev} : TCompactSeqTail n q r ev → AtLine q → AtLine r
  | .nil _ _, h => h
  | .cons _ _ _ _ _ _ _ _ _ _ _ h ht, _ => end_compactSeqTail ht (end_indented h)
lemma end_compactMap {n q r ev} : TCompactMap n q r ev → AtLine r
  | .mk _ _ _ _ _ _ h ht => end_compactMapTail ht (end_mapEntry h)
lemma end_compactMapTail {n q r ev} : TCompactMapTail n q r ev → AtLine q → AtLine r
  | .nil _ _, h => h
  | .cons _ _ _ _ _ _ _ _ _ h ht, _ => end_compactMapTail ht (end_mapEntry h)
end

lemma actual_indent_col {n : Nat} {q s : SurfPos} (h : SIndent n q s) (hq : AtLine q)
    (hne : s.chars≠[]) : s.col=n := by
  have hsub := sIndent_suffix h
  have hqne : q.chars≠[] := by intro he; have := hsub.length_le; rw [he] at this; simp at this; contradiction
  have qc := hq.resolve_right hqne
  rw [sindent_col h,qc,Nat.zero_add]

lemma dash_blank {n : Nat} {q r e : SurfPos} {ev : List Event}
    (hl : GLit '-' q r) (hn : GNot SNsChar r) (h : TBlockIndented n .blockIn r e ev) :
    blankHead r.chars=true := by
  have hh := dashAt_iff.mpr (dash_dashAt hl hn h)
  cases hl
  exact hh

lemma next_dash {n : Nat} {q s r : SurfPos}
    (hi : SIndent n q s) (hl : GLit '-' s r) (hq : AtLine q) :
    OwnerFollow (n+1) q := by
  have hcol := actual_indent_col hi hq (by cases hl; simp)
  right
  rw [sindent_skip hi]
  have he : skipSep s=s := by cases hl; rfl
  rw [he,hcol]
  omega

lemma next_colon {n : Nat} {q s r : SurfPos}
    (hi : SIndent n q s) (hl : GLit ':' s r) (hq : AtLine q) :
    OwnerFollow (n+1) q := by
  have hcol := actual_indent_col hi hq (by cases hl; simp)
  right
  rw [sindent_skip hi]
  have he : skipSep s=s := by cases hl; rfl
  rw [he,hcol]; omega

lemma next_entry {n : Nat} {q s r : SurfPos} {ev : List Event}
    (hi : SIndent n q s) (he : TBlockMapEntry n s r ev) (hq : AtLine q) : OwnerFollow (n+1) q := by
  have hh := mapEntry_head he
  have hcol := actual_indent_col hi hq hh.ne_nil
  right
  rw [sindent_skip hi,skipSep_stop (nsP_sepStop (hh.mono fun _ _ h => mapP_ns h)),hcol]; omega

lemma entry_col {n : Nat} {q s r : SurfPos} {ev : List Event}
    (hi : SIndent n q s) (h : TBlockMapEntry n s r ev) (hq : AtLine q) : s.col=n :=
  actual_indent_col hi hq (mapEntry_head h).ne_nil

lemma seq_next_follow {n : Nat} {q r : SurfPos} {ev : List Event}
    (h : TBlockSeqEntries n q r ev) (hq : AtLine q) : OwnerFollow (n+1) q := by
  cases h with
  | single _ _ _ _ _ _ _ hi hd _ _ => exact next_dash hi hd hq
  | cons _ _ _ _ _ _ _ _ hi hd _ _ _ => exact next_dash hi hd hq

lemma map_next_follow {n : Nat} {q r : SurfPos} {ev : List Event}
    (h : TBlockMapEntries n q r ev) (hq : AtLine q) : OwnerFollow (n+1) q := by
  cases h with
  | single _ _ _ _ _ hi he => exact next_entry hi he hq
  | cons _ _ _ _ _ _ _ hi he _ _ => exact next_entry hi he hq

lemma compactSeqTail_follow {n : Nat} {q r : SurfPos} {ev : List Event}
    (h : TCompactSeqTail n q r ev) (hq : AtLine q) (hf : OwnerFollow (n+1) r) :
    OwnerFollow (n+1) q := by
  cases h with
  | nil => exact hf
  | cons _ _ _ _ _ _ _ _ hi hd _ _ _ => exact next_dash hi hd hq
lemma compactMapTail_follow {n : Nat} {q r : SurfPos} {ev : List Event}
    (h : TCompactMapTail n q r ev) (hq : AtLine q) (hf : OwnerFollow (n+1) r) :
    OwnerFollow (n+1) q := by
  cases h with
  | nil => exact hf
  | cons _ _ _ _ _ _ _ hi _ he _ => exact next_entry hi he hq


lemma floor_seq_le (n m : Nat) (c : YamlContext) :
    n≤seqSpaces n c+m+1 := by cases c <;> simp [seqSpaces] <;> omega

-- The mutually recursive grammar producer emits a complete source plan.
-- It transports lexical follow and concrete owner through every block rule.
-- No native scanner outcome is an hypothesis.



lemma ordinary_suffix {q r : SurfPos} (h : Ordinary q r) : r.chars <:+ q.chars := by
  cases h with
  | tag h _ => exact scNsTagProperty_suffix h
  | anchor h => exact scNsAnchorProperty_suffix h
  | alias h _ => exact scNsAliasNode_suffix h
  | singleQuote h _ _ => exact scSingleQuoted_suffix h
  | doubleQuote h _ => exact scDoubleQuoted_suffix h
  | flowSeq h _ _ _ => exact tFlowSequence_suffix h
  | flowMap h _ _ _ => exact tFlowMapping_suffix h



open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.GrammarAtomicPlan (explicit_blank comments_blank)

inductive DocumentPiece : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → DocumentPiece q r
  | directive {q r} : SLDirective q r → DocumentPiece q r
  | start {q r} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → DocumentPiece q r
  | finish {q r} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → DocumentPiece q r
  | body {q r ev} : TLBareDocument q r ev → DocFollow (skipSep r) → Plan q r → DocumentPiece q r











end L4YAML.Tests.Guards.GrammarBlockOwnerPlan
