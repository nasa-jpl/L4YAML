module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyFollower
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryRenewal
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
open L4YAML.Tests.Guards.GrammarPropertyFollower
open L4YAML.Tests.Guards.GrammarBlockCustody
namespace L4YAML.Tests.Guards.GrammarBlockPropertySchedule

/-- none: a real source producer arms the key; some a: a completed
    scalar/property/collection at a requires a subsequent physical break.
    The end-of-input arm cannot begin a further productive source entry. -/
def Ready (m : Option SurfPos) (q : SurfPos) : Prop :=
  m=none ∨ (∃ a, m=some a ∧ BreakBetween a q) ∨ q.chars=[]

lemma ready_seed (q : SurfPos) : Ready none q := .inl rfl
lemma ready_suffix {m : Option SurfPos} {q r : SurfPos} (h : Ready m q)
    (hs : r.chars <:+ q.chars) : Ready m r := by
  rcases h with hn|⟨a,ha,hb⟩|he
  · exact .inl hn
  · exact .inr (.inl ⟨a,ha,breakBetween_extend_right hs hb⟩)
  · exact .inr (.inr (by have hlen := hs.length_le; rw [he] at hlen; exact List.length_eq_zero_iff.mp (by simp_all)))

lemma ready_comments {q r : SurfPos} (hc : SSLComments q r) (hcol : 0<q.col) :
    Ready (some q) r := by
  rcases sslComments_inline_or_breakOrEnd hc with ⟨_,hz⟩|hb|he
  · omega
  · exact .inr (.inl ⟨q,rfl,hb⟩)
  · exact .inr (.inr he)

/-- Exact first property landing, before consuming a source property. -/
def FreshOwner (o : Owner) (q : SurfPos) : Prop :=
  ∃ a, OwnerStart o a ∧ skipSep a=skipSep q

lemma FreshOwner.sep {o : Owner} {q r : SurfPos} {n : Nat} {c : YamlContext}
    (h : FreshOwner o q) (hs : SSeparate n c q r) : FreshOwner o r := by
  obtain ⟨a,ha,he⟩ := h
  exact ⟨a,ha,he.trans (sep_skip hs)⟩

lemma FreshOwner.start {o : Owner} {q : SurfPos} (h : OwnerStart o q) : FreshOwner o q := ⟨q,h,rfl⟩

/-- A property is the first of its actual source group or the other kind
after exactly one original property and separation. -/
inductive PropertyLead (o : Owner) (q : SurfPos) : Char → Prop where
  | first {c} : FreshOwner o q → PropertyLead o q c
  | afterTag {a r} : FreshOwner o a → SCNsTagProperty a r → TagStop r →
      skipSep r=skipSep q → o.floor≤a.col → PropertyLead o q '&'
  | afterAnchor {a r} : FreshOwner o a → SCNsAnchorProperty a r →
      skipSep r=skipSep q → o.floor≤a.col → PropertyLead o q '!'

inductive ValueOrdinary (A : Warrant) : SurfPos → SurfPos → Prop where
  | tag {o q r} : A o → Custody o q → SCNsTagProperty q r → TagStop r → SafePropertyEnd false r → PropertyLead o q '!' → ValueOrdinary A q r
  | anchor {o q r} : A o → Custody o q → SCNsAnchorProperty q r → SafePropertyEnd false r → PropertyLead o q '&' → ValueOrdinary A q r
  | alias {o q r} : A o → Custody o q → SCNsAliasNode q r → TrailingEnd r → SafePropertyEnd false r → FreshOwner o q → ValueOrdinary A q r
  | single {o q r} : A o → Custody o q → SCSingleQuoted o.floor .flowOut q r →
      NotQuote r → TrailingEnd r → ValueOrdinary A q r
  | double {o q r} : A o → Custody o q → SCDoubleQuoted o.floor .flowOut q r →
      TrailingEnd r → ValueOrdinary A q r
  | seq {o q r ev} : A o → Custody o q → TFlowSequence o.floor .flowOut q r ev →
      SafeEnd r → TrailingEnd r → ValueOrdinary A q r
  | map {o q r ev} : A o → Custody o q → TFlowMapping o.floor .flowOut q r ev →
      SafeEnd r → TrailingEnd r → ValueOrdinary A q r

lemma ValueOrdinary.source {A : Warrant} {q r : SurfPos} (h : ValueOrdinary A q r) : Ordinary q r := by
  cases h with
  | tag _ _ h hs _ _ => exact .tag h hs
  | anchor _ _ h _ _ => exact .anchor h
  | alias _ _ h ht _ _ => exact .alias h ht
  | single _ _ h hn ht => exact (.singleQuote h hn ht)
  | double _ _ h ht => exact (.doubleQuote h ht)
  | seq _ _ h hs ht => exact .flowSeq h rfl hs ht
  | map _ _ h hs ht => exact .flowMap h rfl hs ht


/-- The original typed entry history is kept at the first source column.
No token or scanner frame is assumed by this source-only certificate. -/
inductive MapTrail (n : Nat) (first : SurfPos) : SurfPos → Prop where
  | entry {r ev} : TBlockMapEntry n first r ev → MapTrail n first r
  | next {e q r ev} : MapTrail n first e → SIndent n e q → LaterColonOk q →
      TBlockMapEntry n q r ev → MapTrail n first r

/-- The last source entry's actual value/key producer and the exact
body following it. It retains a live native owner warrant until the next
sibling has consumed it. -/
inductive MapBody (n : Nat) : Owner → SurfPos → SurfPos → Prop where
  | question {q a e ev} : q.col=n → GLit '?' q a → BlockQuestionAt a →
      TBlockIndented n .blockOut a e ev → MapBody n (.explicitKey q) a e
  | explicit {q a e ev} : q.col=n → GLit ':' q a → colonAt q=true →
      TBlockIndented n .blockOut a e ev → MapBody n (.explicitValue q) a e
  | implicitNode {key q a e ev ev'} : key.col=n → TImplicitKey key q ev →
      GLit ':' q a → colonAt q=true → TBlockNode (n+1) .blockOut a e ev' →
      MapBody n (.implicitValue key q) a e
  | implicitEmpty {key q a e ev} : key.col=n → TImplicitKey key q ev →
      GLit ':' q a → colonAt q=true → SSLComments a e → MapBody n (.implicitValue key q) a e
  | emptyNode {q a e ev} : q.col=n → GLit ':' q a → colonAt q=true →
      TBlockNode (n+1) .blockOut a e ev → MapBody n (.emptyValue q) a e
  | emptyEmpty {q a e} : q.col=n → GLit ':' q a → colonAt q=true →
      SSLComments a e → MapBody n (.emptyValue q) a e

def PreviousMap (A : Warrant) (n : Nat) (e : SurfPos) : Prop :=
  ∃ o a, A o ∧ MapBody n o a e

/-- A mapping entry either opens the original owner's collection, or
continues that exact earlier collection, preserving its entire grammar
prefix and original owner. -/
inductive MapOrigin (A : Warrant) (q : SurfPos) : Prop where
  | first {o : Owner} : A o → Custody o q → MapOrigin A q
  | later {o first e} : A o → Custody o first → first.col=q.col →
      MapTrail q.col first e → SIndent q.col e q → LaterColonOk q → PreviousMap A q.col e → MapOrigin A q

lemma MapOrigin.weaken {A B : Warrant} {q : SurfPos} (h : MapOrigin A q)
    (hAB : ∀ o, A o → B o) : MapOrigin B q := by
  cases h with
  | first ha hc => exact .first (hAB _ ha) hc
  | later ha hc hw ht hi hl hprev =>
    obtain ⟨o,a,ho,hbody⟩ := hprev
    exact .later (hAB _ ha) hc hw ht hi hl ⟨o,a,hAB _ ho,hbody⟩

lemma MapOrigin.advance {A : Warrant} {n : Nat} {q e r : SurfPos} {ev : List Event}
    (h : MapOrigin A q) (hcol : q.col=n) (he : TBlockMapEntry n q e ev)
    (hi : SIndent n e r) (hr : r.col=n) (hlater : LaterColonOk r) (hprev : PreviousMap A n e) :
    MapOrigin A r := by
  cases h with
  | first ha hcu =>
    exact .later ha hcu (hcol.trans hr.symm) (by rw [hr]; exact .entry he)
      (by rwa [hr]) hlater (by rwa [hr])
  | later ha hcu hfirst htrail hind hcurrent _ =>
    exact .later ha hcu (hfirst.trans (hcol.trans hr.symm))
      (by rw [hr]; exact .next (by rwa [←hcol]) (by rwa [←hcol]) hcurrent he)
      (by rwa [hr]) hlater (by rwa [hr])

/-- Count only actual property heads in an owner preparation. Trivia
does not spend a slot. This is the exact bound read by nodeSlotAwaited. -/
inductive CountedPrep (n : Nat) : Nat → SurfPos → SurfPos → Prop where
  | nil (q : SurfPos) : CountedPrep n 0 q q
  | trivia {k q r f} : r.chars<:+q.chars → skipSep q=skipSep r → CountedPrep n k r f → CountedPrep n k q f
  | anchor {k q r f} : n≤q.col → SCNsAnchorProperty q r → CountedPrep n k r f → CountedPrep n (k+1) q f
  | tag {k q r f} : n≤q.col → SCNsTagProperty q r → TagStop r → CountedPrep n k r f → CountedPrep n (k+1) q f

lemma counted_append {n k l : Nat} {q r f : SurfPos}
    (h : CountedPrep n k q r) (ht : CountedPrep n l r f) : CountedPrep n (k+l) q f := by
  induction h with
  | nil => simpa using ht
  | trivia hs he _ ih => exact .trivia hs he (ih ht)
  | anchor hg ha _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using CountedPrep.anchor hg ha (ih ht)
  | tag hg ha hs _ ih => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using CountedPrep.tag hg ha hs (ih ht)

lemma counted_props {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (hg : n≤q.col) (he : SafeEnd r) :
    ∃ k, k≤2 ∧ CountedPrep n k q r := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => exact ⟨1,by decide,.tag hg ht.1 (safeTag ht.1 he) (.nil _)⟩
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ha =>
        have hg' : n≤_ := sep_ge hs.1 (by have := tag_col ht.1; omega)
        exact ⟨2,by decide,.tag hg ht.1 (safeTag ht.1 (safeSep hs.1))
          (.trivia (sSeparate_suffix hs.1) (sep_skip hs.1) (.anchor hg' ha.1 (.nil _)))⟩
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact ⟨1,by decide,.anchor hg ha.1 (.nil _)⟩
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ht =>
        have hg' : n≤_ := sep_ge hs.1 (by have := anchor_col ha.1; omega)
        exact ⟨2,by decide,.anchor hg ha.1
          (.trivia (sSeparate_suffix hs.1) (sep_skip hs.1) (.tag hg' ht.1 (safeTag ht.1 he) (.nil _)))⟩

/-- Exact preceding siblings of a sequence. The indentless case shares
the mapping's width, and therefore needs the native dash journal as well
as the collection's original owner. -/
inductive SeqTrail (n : Nat) (first : SurfPos) : SurfPos → Prop where
  | entry {a r ev} : GLit '-' first a → GNot SNsChar a →
      TBlockIndented n .blockIn a r ev → SeqTrail n first r
  | next {e q a r ev} : SeqTrail n first e → SIndent n e q →
      GLit '-' q a → GNot SNsChar a → TBlockIndented n .blockIn a r ev →
      SeqTrail n first r

inductive SeqOrigin (A : Warrant) (q : SurfPos) : Prop where
  | first {o : Owner} {a : SurfPos} : A o → OwnerStart o a → PrepPlan o.floor a q →
      o.floor≤q.col+1 → (∃ k, k≤2 ∧ CountedPrep o.floor k a q) → SeqOrigin A q
  | later {o : Owner} {a first e : SurfPos} : A o → OwnerStart o a → PrepPlan o.floor a first →
      o.floor≤first.col+1 → first.col=q.col → SeqTrail q.col first e →
      SIndent q.col e q →
      (∃ d a ev, A (.sequence d) ∧ d.col=q.col ∧ GLit '-' d a ∧
        GNot SNsChar a ∧ TBlockIndented q.col .blockIn a e ev) → SeqOrigin A q

lemma SeqOrigin.weaken {A B : Warrant} {q : SurfPos} (h : SeqOrigin A q)
    (hAB : ∀ o, A o → B o) : SeqOrigin B q := by
  cases h with
  | first ha hs hp hf hcount => exact .first (hAB _ ha) hs hp hf hcount
  | later ha hs hp hf hc ht hi hprev =>
    obtain ⟨d,a,ev,hd,hcol,hl,hn,he⟩ := hprev
    exact .later (hAB _ ha) hs hp hf hc ht hi ⟨d,a,ev,hAB _ hd,hcol,hl,hn,he⟩

lemma SeqOrigin.advance {A : Warrant} {n : Nat} {q a e r : SurfPos} {ev : List Event}
    (h : SeqOrigin A q) (hcol : q.col=n) (hl : GLit '-' q a)
    (hb : GNot SNsChar a) (he : TBlockIndented n .blockIn a e ev)
    (hi : SIndent n e r) (hr : r.col=n) (hkeep : A (.sequence q)) : SeqOrigin A r := by
  have hprev : ∃ d a ev, A (.sequence d) ∧ d.col=r.col ∧ GLit '-' d a ∧ GNot SNsChar a ∧ TBlockIndented r.col .blockIn a e ev :=
    ⟨q,a,ev,hkeep,hcol.trans hr.symm,hl,hb,by rwa [hr]⟩
  cases h with
  | first ha hs hp hf _ =>
    exact .later ha hs hp hf (hcol.trans hr.symm) (by rw [hr]; exact .entry hl hb he) (by rwa [hr]) hprev
  | later ha hs hp hf hfirst htrail hind _ =>
    exact .later ha hs hp hf (hfirst.trans (hcol.trans hr.symm))
      (by rw [hr]; exact .next (by rwa [←hcol]) (by rwa [←hcol]) hl hb he) (by rwa [hr]) hprev

lemma first_seq_origin {A : Warrant} {o : Owner} {n m : Nat} {c : YamlContext}
    {q r f a : SurfPos} {ev : List Event}
    (ho : o.floor=n) (hstart : OwnerStart o q) (ha : A o)
    (hp : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) q r ev)
    (hc : SSLComments r f) (hi : SIndent m f a) (hn : n≤a.col+1) :
    SeqOrigin A a := by
  have hlast : PrepPlan o.floor r a :=
    prep_single (.trivia ((sIndent_suffix hi).trans (sslComments_suffix hc))
      ((sslComments_skip hc).trans (sindent_skip hi)))
  have hf : o.floor≤a.col+1 := by rwa [ho]
  have hlast' : CountedPrep o.floor 0 r a :=
    .trivia ((sIndent_suffix hi).trans (sslComments_suffix hc))
      ((sslComments_skip hc).trans (sindent_skip hi)) (.nil _)
  cases hp with
  | none => exact .first ha hstart hlast hf ⟨0,by decide,hlast'⟩
  | some _ _ _ h =>
    cases h with
    | mk _ mid _ _ _ hs hprop =>
      have hsep : PrepPlan o.floor q mid := by rw [ho]; exact prep_sep hs.1
      have hge := sep_ge hs.1 (by rw [←ho]; exact owner_start_ge hstart)
      have hpp : PrepPlan o.floor mid r := by rw [ho]; exact prep_props hprop hge (safeComments hc)
      obtain ⟨k,hk,hcnt⟩ := counted_props hprop hge (safeComments hc)
      have hcnt' : CountedPrep o.floor k mid r := by rwa [ho]
      exact .first ha hstart (prep_join hsep (prep_join hpp hlast)) hf
        ⟨k,hk,.trivia (sSeparate_suffix hs.1) (sep_skip hs.1) (by simpa using counted_append hcnt' hlast')⟩

lemma compact_seq_origin {A : Warrant} {o : Owner} {a q : SurfPos} {m : Nat}
    (ha : A o) (hstart : OwnerStart o a) (hi : SIndent m a q) : SeqOrigin A q := by
  refine SeqOrigin.first ha hstart
    (prep_single (.trivia (sIndent_suffix hi) (sindent_skip hi))) ?_
    ⟨0,by decide,.trivia (sIndent_suffix hi) (sindent_skip hi) (.nil _)⟩
  have hge := owner_start_ge hstart
  have hcol := sindent_col hi
  omega

lemma first_map_custody {o : Owner} {n m : Nat} {c : YamlContext}
    {q r f a : SurfPos} {ev : List Event}
    (ho : o.floor=n) (hstart : OwnerStart o q)
    (hp : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) q r ev)
    (hc : SSLComments r f) (hi : SIndent m f a) (hn : n≤m) :
    Custody o a := by
  have hs : SSeparate n .flowOut r a :=
    SSeparateLines.commented _ _ _ _ hc (white_line_prefix hi (.nil _) hn)
  cases hp with
  | none => exact custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)
  | some _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hsep hprops =>
      exact custody_step (custody_step (custody_start hstart) (by rw [ho]; exact .sep hsep.1))
        (by rw [ho]; exact .propertiesSep hprops hs)

lemma compact_map_custody {o : Owner} {a q : SurfPos} {m : Nat}
    (hstart : OwnerStart o a) (hi : SIndent m a q) : Custody o q := by
  cases hi with
  | zero => exact custody_start hstart
  | succ n cs col q h =>
    exact custody_step (custody_start hstart) (.sep (c:=.flowOut)
      (SSeparateLines.inline _ _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (SIndent_gives_GStar_SSWhite h)))))

/-- Exact origin of the stream-level tab guard and the final separator.
The guard's start can precede a property run, whereas the separator
starts after that run. Both are suffixes of the original owner custody. -/
def TopOrigin (o : Owner) (q : SurfPos) : Prop :=
  ∃ a start gap c, Custody o a ∧ start.chars <:+ a.chars ∧
    gap.chars <:+ start.chars ∧ SSeparate o.floor c gap q ∧
    TopTabOk o.floor start q ∧
    (OwnerStart o gap ∨ ∃ p, Custody o p ∧ LastNonWhite p gap)

lemma top_origin_direct {o : Owner} {q r : SurfPos} {c : YamlContext}
    (hstart : OwnerStart o q) (hsep : SSeparate o.floor c q r)
    (ht : TopTabOk o.floor q r) : TopOrigin o r :=
  ⟨q,q,q,c,custody_start hstart,List.suffix_rfl,List.suffix_rfl,hsep,ht,.inl hstart⟩

lemma top_origin_props {o : Owner} {q b r : SurfPos} {c : YamlContext} {ev : List Event}
    (hcu : Custody o q) (hp : TCNsProperties o.floor c q b ev)
    (hs : SSeparate o.floor c b r) (ht : TopTabOk o.floor b r) :
    TopOrigin o r :=
  ⟨q,b,b,c,hcu,tprops_suffix hp,List.suffix_rfl,hs,ht,.inr ⟨q,hcu,props_last hp⟩⟩

lemma top_origin_scalar {o : Owner} {n : Nat} {c : YamlContext} {q b r : SurfPos} {ev : List Event}
    (ho : o.floor=n) (hstart : OwnerStart o q)
    (hs : SSeparate n c q b)
    (hp : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) b r ev)
    (ht : TopTabOk n q r) : TopOrigin o r := by
  cases hp with
  | none => exact top_origin_direct hstart (by rwa [ho]) (by rwa [ho])
  | some _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hp hsep =>
      exact ⟨q,q,_,c,custody_start hstart,List.suffix_rfl,(tprops_suffix hp).trans (sSeparate_suffix hs),
        by rw [ho]; exact hsep.1,by rwa [ho],.inr ⟨b,
          custody_step (custody_start hstart) (by rw [ho]; exact .sep hs),props_last hp⟩⟩
/-- The value marker owns its real earlier question and the complete
original key body, rather than merely sharing its indentation. -/
def ExplicitColonLink (A : Warrant) (colon : SurfPos) : Prop :=
  ∃ key a b ev, A (.explicitKey key) ∧ GLit '?' key a ∧ BlockQuestionAt a ∧
    TBlockIndented key.col .blockOut a b ev ∧ SIndent key.col b colon ∧
    key.col=colon.col

/-- The original owner-licensed source program augmented with one exact
    entry-renewal phase. This phase is not an independent guess about the
    scanner: every entry is required to follow a producer or a break. -/
inductive Schedule : Warrant → Warrant → Option SurfPos → Option SurfPos → SurfPos → SurfPos → (floor : Nat := 0) → Prop where
  | nil {floor : Nat} {A m q} : Schedule A A m m q q floor
  | trivia {floor : Nat} {A m q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Schedule A A m m q r floor
  | ordinary {floor : Nat} {A m q r} : ValueOrdinary A q r → HashBoundary r → floor≤q.col → Schedule A A m (some r) q r floor
  | nodePlain {floor : Nat} {A m o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → TopOrigin o q → floor≤q.col → Schedule A A m (some r) q r floor
  | literal {floor : Nat} {A m o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → TopOrigin o q → floor≤q.col → Schedule A A m none q r floor
  | folded {floor : Nat} {A m o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → TopOrigin o q → floor≤q.col → Schedule A A m none q r floor
  | dash {floor : Nat} {A m a q r} : EntryOrigin A a q → Ready m q → GLit '-' q r → blankHead r.chars=true → SeqOrigin A q → floor≤q.col+1 →
      Schedule A (add A (.sequence q)) m none a r floor
  | question {floor : Nat} {A m a q r} : EntryOrigin A a q → Ready m q → GLit '?' q r → BlockQuestionAt r → MapOrigin A q → floor≤q.col →
      Schedule A (add A (.explicitKey q)) m none a r floor
  | explicitColon {floor : Nat} {A m a q r} : EntryOrigin A a q → Ready m q → GLit ':' q r → colonAt q=true → NoTabAt r → ExplicitColonLink A q → floor≤q.col →
      Schedule A (add A (.explicitValue q)) m none a r floor
  | implicitPair {floor : Nat} {A m a key q r ev} : EntryOrigin A a key → Ready m key → TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r → MapOrigin A key → floor≤key.col →
      Schedule A (add A (.implicitValue key q)) m none a r floor
  | emptyColon {floor : Nat} {A m a q r} : EntryOrigin A a q → Ready m q → GLit ':' q r → colonAt q=true → MapOrigin A q → floor≤q.col →
      Schedule A (add A (.emptyValue q)) m none a r floor
  | append {floor : Nat} {A B C m n k q r f} : Schedule A B m n q r floor → Schedule B C n k r f floor → Schedule A C m k q f floor
  | release {floor : Nat} {A B C m n q r} : Schedule A B m n q r floor → (∀ o, C o → B o) → Schedule A C m n q r floor

abbrev Local (A : Warrant) (m n : Option SurfPos) (q r : SurfPos) (floor : Nat := 0) := Schedule A A m n q r floor
abbrev Completed (A : Warrant) (m : Option SurfPos) (q r : SurfPos) (floor : Nat := 0) :=
  ∃ n, Local A m n q r floor ∧ Ready n r
lemma erase {floor : Nat} {A B : Warrant} {m n : Option SurfPos} {q r : SurfPos} (h : Schedule A B m n q r floor) : Licensed A B q r := by
  induction h with
  | nil => exact .nil
  | trivia hs he => exact .trivia hs he
  | ordinary h _ _ => exact .ordinary h.source
  | nodePlain ha hc hp hcom hfollow _ _ => exact .nodePlain ha hc hp hcom hfollow
  | literal ha hc hl he _ _ => exact .literal ha hc hl he
  | folded ha hc hl he _ _ => exact .folded ha hc hl he
  | dash hor _ hl hb _ _ => exact .append (.trivia hor.suffix hor.skip) (.dash hl hb)
  | question hor _ hl hb _ _ => exact .append (.trivia hor.suffix hor.skip) (.question hl hb)
  | explicitColon hor _ hl hb _ _ _ => exact .append (.trivia hor.suffix hor.skip) (.explicitColon hl hb)
  | implicitPair hor _ hk hc hplan hl _ _ => exact .append (.trivia hor.suffix hor.skip) (.implicitPair hk hc hplan hl)
  | emptyColon hor _ hl hb _ _ => exact .append (.trivia hor.suffix hor.skip) (.emptyColon hl hb)
  | append _ _ ih1 ih2 => exact .append ih1 ih2
  | release _ hr ih => exact .release ih hr

lemma use {floor : Nat} {A : Warrant} {o : Owner} {m n : Option SurfPos} {q r f : SurfPos}
    (h : Schedule A (add A o) m none q r floor) (ht : Local (add A o) none n r f floor) :
    Local A m n q f floor := .release (.append h ht) (fun _ ho => .inl ho)

lemma sep' {floor : Nat} {A : Warrant} {m : Option SurfPos} {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SSeparate n c q r) : Local A m m q r floor := .trivia (sSeparate_suffix h) (sep_skip h)
lemma comments' {floor : Nat} {A : Warrant} {m : Option SurfPos} {q r : SurfPos}
    (h : SSLComments q r) : Local A m m q r floor := .trivia (sslComments_suffix h) (sslComments_skip h)

lemma properties' {floor : Nat} {A : Warrant} {m : Option SurfPos} {o : Owner} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (ho : o.floor=n) (hcu : Custody o q) (hperm : A o) (hfloor : floor≤o.floor) (he : SafeEnd r) (hb : HashBoundary r) (hend : SafePropertyEnd false r) (hfirst : FreshOwner o q) : Local A m (some r) q r floor ∧ 0<r.col := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none =>
      exact ⟨.ordinary (.tag hperm hcu ht.1 (safeTag ht.1 he) hend (.first hfirst)) hb (Nat.le_trans hfloor (custody_ge hcu)),by have := L4YAML.Proofs.StreamAccum.tagProperty_col_lt ht.1; omega⟩
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ha =>
        exact ⟨.append (.ordinary (.tag hperm hcu ht.1 (safeTag ht.1 (safeSep hs.1)) (property_sep hs.1) (.first hfirst)) (hash_sep hs.1) (Nat.le_trans hfloor (custody_ge hcu)))
          (.append (sep' hs.1) (.ordinary (.anchor hperm (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.tagFirst (c:=c) _ _ _ _ _ ht (.none _)) hs.1)) ha.1 hend (.afterTag hfirst ht.1 (safeTag ht.1 (safeSep hs.1)) (sep_skip hs.1) (custody_ge hcu))) hb (Nat.le_trans hfloor (custody_ge (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.tagFirst (c:=c) _ _ _ _ _ ht (.none _)) hs.1)))))),
          by have := L4YAML.Proofs.StreamAccum.anchorProperty_col_lt ha.1; omega⟩
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact ⟨.ordinary (.anchor hperm hcu ha.1 hend (.first hfirst)) hb (Nat.le_trans hfloor (custody_ge hcu)),by have := L4YAML.Proofs.StreamAccum.anchorProperty_col_lt ha.1; omega⟩
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ht =>
        exact ⟨.append (.ordinary (.anchor hperm hcu ha.1 (property_sep hs.1) (.first hfirst)) (hash_sep hs.1) (Nat.le_trans hfloor (custody_ge hcu))) (.append (sep' hs.1)
          (.ordinary (.tag hperm (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.anchorFirst (c:=c) _ _ _ _ _ ha (.none _)) hs.1)) ht.1 (safeTag ht.1 he) hend (.afterAnchor hfirst ha.1 (sep_skip hs.1) (custody_ge hcu))) hb (Nat.le_trans hfloor (custody_ge (custody_step hcu (by rw [ho]; exact .propertiesSep (TCNsProperties.anchorFirst (c:=c) _ _ _ _ _ ha (.none _)) hs.1)))))),
          by have := L4YAML.Proofs.StreamAccum.tagProperty_col_lt ht.1; omega⟩

lemma sepProps_comments' {floor : Nat} {A : Warrant} {m : Option SurfPos} {o : Owner} {n : Nat} {c : YamlContext} {q r f : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) q r ev)
    (hc : SSLComments r f) (ho : o.floor=n) (hcu : Custody o q) (hperm : A o) (hfloor : floor≤o.floor) (hr : Ready m q) (hfirst : FreshOwner o q) : Completed A m q f floor := by
  cases h with
  | none => exact ⟨m,comments' hc,ready_suffix hr (sslComments_suffix hc)⟩
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hs hp =>
      obtain ⟨hprop,hcol⟩ := properties' (A:=A) (m:=m) hp ho (custody_step hcu (by rw [ho]; exact .sep hs.1)) hperm hfloor (safeComments hc) (hash_comments hc) (property_comments hc) (hfirst.sep hs.1)
      exact ⟨_,.append (sep' hs.1) (.append hprop (comments' hc)),ready_comments hc hcol⟩

lemma propsSep' {floor : Nat} {A : Warrant} {m : Option SurfPos} {o : Owner} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) q r ev) (ho : o.floor=n) (hcu : Custody o q) (hperm : A o) (hfloor : floor≤o.floor) (hfirst : FreshOwner o q) :
    ∃ k, Local A m k q r floor := by
  cases h with
  | none => exact ⟨m,.nil⟩
  | some _ _ _ h =>
    cases h with | mk _ _ _ _ _ hp hs =>
      exact ⟨_,.append (properties' hp ho hcu hperm hfloor (safeSep hs.1) (hash_sep hs.1) (property_sep hs.1) hfirst).1 (sep' hs.1)⟩

lemma content' {floor : Nat} {A : Warrant} {m : Option SurfPos} {o : Owner} {q r e : SurfPos} {ev : List Event}
    (h : TFlowContent o.floor .flowOut q r ev) (hcu : Custody o q) (ha : A o)
    (hc : SSLComments r e) (hf : OwnerFollow o.floor e) (htop : TopOrigin o q) (hfloor : floor≤o.floor) : Local A m (some r) q r floor ∧ 0<r.col := by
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
    (hc : SSLComments r e) (hf : OwnerFollow o.floor e) (htop : TopOrigin o q) (hfloor : floor≤o.floor) (hfirst : FreshOwner o q) : Local A m (some r) q r floor ∧ 0<r.col := by
  cases h with
  | alias _ _ _ _ _ h => exact ⟨.ordinary (.alias ha hcu h.1 (sslcomments_trailing hc) (property_comments hc) hfirst) (hash_comments hc) (Nat.le_trans hfloor (custody_ge hcu)),L4YAML.Proofs.StreamAccum.aliasNode_col_pos h.1⟩
  | content _ _ _ _ _ h => exact content' h hcu ha hc hf htop hfloor
  | propsContent _ _ _ _ _ _ _ _ hp hs htab h =>
    obtain ⟨hv,hcol⟩ := content' (A:=A) (m:=some _) h (custody_step hcu (.propertiesSep hp hs)) ha hc hf (top_origin_props hcu hp hs (htab rfl)) hfloor
    exact ⟨.append (properties' hp rfl hcu ha hfloor (safeSep hs) (hash_sep hs) (property_sep hs) hfirst).1 (.append (sep' hs) hv),hcol⟩
  | propsEmpty _ _ _ _ _ hp => exact properties' hp rfl hcu ha hfloor (safeComments hc) (hash_comments hc) (property_comments hc) hfirst


lemma append_done {floor : Nat} {A : Warrant} {m n : Option SurfPos} {q r f : SurfPos}
    (h : Local A m n q r floor) (ht : Completed A n r f floor) : Completed A m q f floor := by
  obtain ⟨k,hp,hr⟩ := ht
  exact ⟨k,.append h hp,hr⟩

lemma use_done {floor : Nat} {A : Warrant} {o : Owner} {m : Option SurfPos} {q r f : SurfPos}
    (h : Schedule A (add A o) m none q r floor) (ht : Completed (add A o) none r f floor) :
    Completed A m q f floor := by
  obtain ⟨k,hp,hr⟩ := ht
  exact ⟨k,use h hp,hr⟩

lemma sequence_done {floor : Nat} {A : Warrant} {m : Option SurfPos} {q r f : SurfPos}
    (h : Completed A m q r floor) (ht : ∀ n, Ready n r → Completed A n r f floor) :
    Completed A m q f floor := by
  obtain ⟨k,hp,hr⟩ := h
  exact append_done hp (ht k hr)

def KeptMap (A : Warrant) (n : Nat) (m : Option SurfPos) (a r : SurfPos) (floor : Nat) : Prop :=
  ∃ B k, Schedule A B m k a r floor ∧ Ready k r ∧ (∀ o, A o → B o) ∧ PreviousMap B n r

lemma kept_entry {A : Warrant} {n floor : Nat} {o : Owner} {m : Option SurfPos} {q a r : SurfPos}
    (h : Schedule A (add A o) m none q a floor) (ht : Completed (add A o) none a r floor)
    (hb : MapBody n o a r) : KeptMap A n m q r floor := by
  obtain ⟨k,hp,hr⟩ := ht
  exact ⟨_,k,.append h hp,hr,fun _ ho => .inl ho,⟨o,a,.inr rfl,hb⟩⟩

lemma KeptMap.release {A : Warrant} {n floor : Nat} {m : Option SurfPos} {q r : SurfPos}
    (h : KeptMap A n m q r floor) : Completed A m q r floor := by
  obtain ⟨B,k,hp,hr,hsub,_⟩ := h
  exact ⟨k,.release hp hsub,hr⟩


mutual
lemma scheduled_node {floor : Nat} {A : Warrant} {n c q r ev} :
    TBlockNode n c q r ev → ∀ o : Owner, o.floor=n → OwnerStart o q → A o → floor≤n →
      OwnerFollow n r → ∀ m, Ready m q → Completed A m q r floor
  | .blockLiteral _ _ _ _ _ _ _ hs hp htab hl he, o, ho, hstart, hperm, hfloor, hf, m, hr => by
    obtain ⟨k,hprops⟩ := propsSep' (A:=A) (m:=m) hp ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm (by rwa [ho]) ((FreshOwner.start hstart).sep hs)
    exact ⟨none,.append (sep' hs) (.append hprops (.literal hperm
      (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp)
      (by rw [ho]; exact hl) (by rw [ho]; exact he) (top_origin_scalar ho hstart hs hp htab) (Nat.le_trans (show floor≤o.floor by rwa [ho]) (custody_ge (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp))))),ready_seed _⟩
  | .blockFolded _ _ _ _ _ _ _ hs hp htab hl he, o, ho, hstart, hperm, hfloor, hf, m, hr => by
    obtain ⟨k,hprops⟩ := propsSep' (A:=A) (m:=m) hp ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm (by rwa [ho]) ((FreshOwner.start hstart).sep hs)
    exact ⟨none,.append (sep' hs) (.append hprops (.folded hperm
      (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp)
      (by rw [ho]; exact hl) (by rw [ho]; exact he) (top_origin_scalar ho hstart hs hp htab) (Nat.le_trans (show floor≤o.floor by rwa [ho]) (custody_ge (custody_optProps ho (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hp))))),ready_seed _⟩
  | .blockSeq _ _ n' _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hfloor, hf, m, hr =>
    sequence_done (sepProps_comments' hp hc ho (custody_start hstart) hperm (by rwa [ho]) hr (FreshOwner.start hstart)) (fun k hready =>
      scheduled_seq he (sslcomments_atLine hc)
        (fun a hi ha => first_seq_origin ho hstart hperm hp hc hi (by rw [ha]; exact floor_seq_le n n' c))
        (by have := floor_seq_le n n' c; omega) (follow_mono hf (floor_seq_le n n' c)) k hready)
  | .blockMap _ _ n' _ _ _ _ _ _ hp hc he, o, ho, hstart, hperm, hfloor, hf, m, hr =>
    sequence_done (sepProps_comments' hp hc ho (custody_start hstart) hperm (by rwa [ho]) hr (FreshOwner.start hstart)) (fun k hready =>
      scheduled_map he (sslcomments_atLine hc) (fun _ hi _ => .first hperm (first_map_custody ho hstart hp hc hi (by omega))) (by omega) (follow_mono hf (by omega)) k hready)
  | .flowInBlock _ _ _ _ _ _ _ hs htab hn hc, o, ho, hstart, hperm, hfloor, hf, m, hr => by
    obtain ⟨hval,hcol⟩ := value' (A:=A) (m:=m) (o:=o) (by rw [ho]; exact hn)
      (custody_step (custody_start hstart) (by rw [ho]; exact .sep hs)) hperm hc (by rw [ho]; exact hf) (top_origin_direct hstart (by rwa [ho]) (by rwa [ho])) (by rwa [ho]) ((FreshOwner.start hstart).sep hs)
    exact ⟨_,.append (sep' hs) (.append hval (comments' hc)),ready_comments hc hcol⟩
  | .emptyNode _ _ _ _ hc, o, ho, hstart, hperm, hfloor, hf, m, hr =>
    ⟨m,comments' hc,ready_suffix hr (sslComments_suffix hc)⟩

lemma scheduled_indented {floor : Nat} {A : Warrant} {n c q r ev} :
    TBlockIndented n c q r ev → ∀ o : Owner, o.floor=n+1 → OwnerStart o q → CompactOwner o → A o → floor≤n+1 →
      q.col=n+1 → OwnerFollow (n+1) r → ∀ m, Ready m q → Completed A m q r floor
  | .compactSeq _ _ n' _ _ _ _ hi he, o, ho, hstart, hcompact, hperm, hfloor, hq, hf, m, hr =>
    scheduled_compactSeq he (.compact hperm hstart hcompact hi) (compact_seq_origin hperm hstart hi) (by rw [sindent_col hi,hq]) (by omega)
      (follow_mono hf (by omega)) m (ready_suffix hr (sIndent_suffix hi))
  | .compactMap _ _ n' _ _ _ _ hi he, o, ho, hstart, hcompact, hperm, hfloor, hq, hf, m, hr =>
    scheduled_compactMap he (.compact hperm hstart hcompact hi) (.first hperm (compact_map_custody hstart hi)) (by rw [sindent_col hi,hq]) (by omega)
      (follow_mono hf (by omega)) m (ready_suffix hr (sIndent_suffix hi))
  | .node _ _ _ _ _ hn, o, ho, hstart, hcompact, hperm, hfloor, hq, hf, m, hr =>
    scheduled_node hn o ho hstart hperm hfloor hf m hr
  | .empty _ _ _ _ hc, o, ho, hstart, hcompact, hperm, hfloor, hq, hf, m, hr =>
    ⟨m,comments' hc,ready_suffix hr (sslComments_suffix hc)⟩

lemma scheduled_seq {floor : Nat} {A : Warrant} {n q r ev} :
    TBlockSeqEntries n q r ev → AtLine q → (∀ a, SIndent n q a → a.col=n → SeqOrigin A a) → floor≤n+1 → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r floor
  | .single _ _ s₁ s₂ _ _ _ hi hl hn he, hq, horigin, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    exact use_done (.dash (.line hq hi) (ready_suffix hr (sIndent_suffix hi)) hl (dash_blank hl hn he) (horigin _ hi hs₁) (by rwa [hs₁]))
      (scheduled_indented he (.sequence s₁) (by simp [Owner.floor,hs₁]) (.sequence hl) (.sequence _) (.inr rfl) (by omega) hs₂ hf none (ready_seed _))
  | .cons _ _ s₁ s₂ mid _ _ _ hi hl hn he ht, hq, horigin, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    have hm := end_indented he
    let B := add A (.sequence s₁)
    obtain ⟨k,hbody,hready⟩ := scheduled_indented (A:=B) he (.sequence s₁) (by simp [Owner.floor,hs₁])
      (.sequence hl) (.sequence _) (.inr rfl) (by omega) hs₂ (seq_next_follow ht hm) none (ready_seed _)
    have hfirst := (horigin _ hi hs₁).weaken (B:=B) (fun _ h => .inl h)
    obtain ⟨l,htail,hfinal⟩ := scheduled_seq (A:=B) ht hm
      (fun a hiLater hcol => hfirst.advance hs₁ hl hn he hiLater hcol (.inr rfl)) hfloor hf k hready
    exact ⟨l,.release (.append (.append (.dash (.line hq hi) (ready_suffix hr (sIndent_suffix hi))
      hl (dash_blank hl hn he) (horigin _ hi hs₁) (by rwa [hs₁])) hbody) htail) (fun _ h => .inl h),hfinal⟩

lemma scheduled_mapEntry {floor : Nat} {A : Warrant} {n a q r ev} :
    TBlockMapEntry n q r ev → EntryOrigin A a q → MapOrigin A q → q.col=n → floor≤n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → KeptMap A n m a r floor
  | .explicit _ _ s₁ s₂ s₃ s₄ _ _ _ hl hq hk hi hc hb hv, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    have hs₂ := end_indented hk
    have hs₃ : s₃.col=n := actual_indent_col hi hs₂ (by cases hc; simp)
    have hs₄ : s₄.col=n+1 := by cases hc; simp_all
    have hstop := next_colon hi hc hs₂
    have hvcol := colonAt_iff.mpr (colon_ind_blank hc hb)
    let B := add A (.explicitKey q)
    let C := add B (.explicitValue s₃)
    obtain ⟨k,hkey,hready⟩ := scheduled_indented (A:=B) (floor:=floor) hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.explicitKey _) (.inr rfl) (by omega) hs₁ hstop none (ready_seed _)
    obtain ⟨l,hval,hfinal⟩ := scheduled_indented (A:=C) (floor:=floor) hv (.explicitValue s₃) (by simp [Owner.floor,hs₃]) (.explicitValue hc) (.explicitValue _) (.inr rfl) (by omega) hs₄ hf none (ready_seed _)
    refine ⟨C,l,.append (.append (.question hor hr hl hq hmap (by rwa [hcol])) hkey)
        (.append (.explicitColon (.line hs₂ hi) (ready_suffix hready (sIndent_suffix hi)) hc hvcol hb.1
          ⟨q,s₁,s₂,_,.inr rfl,hl,hq,by rwa [hcol],by rwa [hcol],hcol.trans hs₃.symm⟩ (by rwa [hs₃])) hval),
      hfinal,fun _ ho => .inl (.inl ho),⟨_,s₄,.inr rfl,.explicit hs₃ hc hvcol hv⟩⟩
  | .explicitEmpty _ _ s₁ _ _ hl hq hk, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    exact kept_entry (.question hor hr hl hq hmap (by rwa [hcol]))
      (scheduled_indented hk (.explicitKey q) (by simp [Owner.floor,hcol]) (.explicitKey hl) (.explicitKey _) (.inr rfl) (by omega) hs₁ hf none (ready_seed _)) (.question hcol hl hq hk)
  | .implicitKeyNode _ _ s₁ s₂ _ _ _ hk hl hn, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact kept_entry (.implicitPair hor hr hk hc (implicit_key hk hc) hl hmap (by rwa [hcol]))
      (scheduled_node hn (.implicitValue q s₁) (by simp [Owner.floor,hcol]) (.implicitValue hl (key_cle hk)) (.inr rfl) (by omega) hf none (ready_seed _)) (.implicitNode hcol hk hl hc hn)
  | .implicitKeyEmpty _ _ s₁ s₂ _ _ hk hl hc, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hcol' := colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))
    exact kept_entry (.implicitPair hor hr hk hcol' (implicit_key hk hcol') hl hmap (by rwa [hcol]))
      ⟨none,comments' hc,ready_seed _⟩ (.implicitEmpty hcol hk hl hcol' hc)
  | .emptyKeyNode _ _ s₁ _ _ hl hn, hor, hmap, hcol, hfloor, hf, m, hr => by
    have hc := colonAt_iff.mpr (colon_ind hl (node_sepHead hn (by cases hl; simp)))
    exact kept_entry (.emptyColon hor hr hl hc hmap (by rwa [hcol]))
      (scheduled_node hn (.emptyValue q) (by simp [Owner.floor,hcol]) (.emptyValue hl) (.inr rfl) (by omega) hf none (ready_seed _)) (.emptyNode hcol hl hc hn)
  | .emptyKeyEmpty _ _ s₁ _ hl hc, hor, hmap, hcol, hfloor, hf, m, hr =>
    kept_entry (.emptyColon hor hr hl (colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))) hmap (by rwa [hcol]))
      ⟨none,comments' hc,ready_seed _⟩ (.emptyEmpty hcol hl (colonAt_iff.mpr (colon_ind hl (comments_sepHead hl hc))) hc)

lemma scheduled_map {floor : Nat} {A : Warrant} {n q r ev} :
    TBlockMapEntries n q r ev → AtLine q → (∀ a, SIndent n q a → a.col=n → MapOrigin A a) → floor≤n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r floor
  | .single _ _ s₁ _ _ hi he, hq, hmap, hfloor, hf, m, hr =>
    (scheduled_mapEntry he (.line hq hi) (hmap _ hi (entry_col hi he hq)) (entry_col hi he hq) hfloor hf m
      (ready_suffix hr (sIndent_suffix hi))).release
  | .cons _ _ s₁ mid _ _ _ hi he hlater ht, hq, hmap, hfloor, hf, m, hr => by
    have hwidth := entry_col hi he hq
    obtain ⟨B,k,hentry,hready,hsub,hprev⟩ := scheduled_mapEntry he (.line hq hi) (hmap _ hi hwidth) hwidth hfloor
      (map_next_follow ht (end_mapEntry he)) m (ready_suffix hr (sIndent_suffix hi))
    have hfirst := (hmap _ hi hwidth).weaken hsub
    obtain ⟨l,htail,hfinal⟩ := scheduled_map (A:=B) ht (end_mapEntry he)
      (fun a hiLater hcol => hfirst.advance hwidth he hiLater hcol (hlater a hiLater) hprev) hfloor hf k hready
    exact ⟨l,.release (.append hentry htail) hsub,hfinal⟩

lemma scheduled_compactSeq {floor : Nat} {A : Warrant} {n a q r ev} :
    TCompactSeq n q r ev → EntryOrigin A a q → SeqOrigin A q → q.col=n → floor≤n+1 → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m a r floor
  | .mk _ _ s₁ mid _ _ _ hl hn he ht, hor, horigin, hq, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n+1 := by cases hl; simp_all
    let B := add A (.sequence q)
    obtain ⟨k,hbody,hready⟩ := scheduled_indented (A:=B) he (.sequence q) (by simp [Owner.floor,hq])
      (.sequence hl) (.sequence _) (.inr rfl) (by omega) hs₁ (compactSeqTail_follow ht (end_indented he) hf) none (ready_seed _)
    have hfirst := horigin.weaken (B:=B) (fun _ h => .inl h)
    obtain ⟨l,htail,hfinal⟩ := scheduled_compactSeqTail (A:=B) ht (end_indented he)
      (fun a hi hcol => hfirst.advance hq hl hn he hi hcol (.inr rfl)) hfloor hf k hready
    exact ⟨l,.release (.append (.append (.dash hor hr hl (dash_blank hl hn he) horigin (by rwa [hq]))
      hbody) htail) (fun _ h => .inl h),hfinal⟩

lemma scheduled_compactSeqTail {floor : Nat} {A : Warrant} {n q r ev} :
    TCompactSeqTail n q r ev → AtLine q → (∀ a, SIndent n q a → a.col=n → SeqOrigin A a) → floor≤n+1 → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r floor
  | .nil _ _, hq, horigin, hfloor, hf, m, hr => ⟨m,.nil,hr⟩
  | .cons _ _ s₁ s₂ mid _ _ _ hi hl hn he ht, hq, horigin, hfloor, hf, m, hr => by
    have hs₁ : s₁.col=n := actual_indent_col hi hq (by cases hl; simp)
    have hs₂ : s₂.col=n+1 := by cases hl; simp_all
    let B := add A (.sequence s₁)
    obtain ⟨k,hbody,hready⟩ := scheduled_indented (A:=B) he (.sequence s₁) (by simp [Owner.floor,hs₁])
      (.sequence hl) (.sequence _) (.inr rfl) (by omega) hs₂ (compactSeqTail_follow ht (end_indented he) hf) none (ready_seed _)
    have hfirst := (horigin _ hi hs₁).weaken (B:=B) (fun _ h => .inl h)
    obtain ⟨l,htail,hfinal⟩ := scheduled_compactSeqTail (A:=B) ht (end_indented he)
      (fun a hiLater hcol => hfirst.advance hs₁ hl hn he hiLater hcol (.inr rfl)) hfloor hf k hready
    exact ⟨l,.release (.append (.append (.dash (.line hq hi) (ready_suffix hr (sIndent_suffix hi))
      hl (dash_blank hl hn he) (horigin _ hi hs₁) (by rwa [hs₁])) hbody) htail) (fun _ h => .inl h),hfinal⟩

lemma scheduled_compactMap {floor : Nat} {A : Warrant} {n a q r ev} :
    TCompactMap n q r ev → EntryOrigin A a q → MapOrigin A q → q.col=n → floor≤n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m a r floor
  | .mk _ _ mid _ _ _ he ht, hor, hmap, hq, hfloor, hf, m, hr => by
    obtain ⟨B,k,hentry,hready,hsub,hprev⟩ := scheduled_mapEntry he hor hmap hq hfloor
      (compactMapTail_follow ht (end_mapEntry he) hf) m hr
    have hfirst := hmap.weaken hsub
    obtain ⟨l,htail,hfinal⟩ := scheduled_compactMapTail (A:=B) ht (end_mapEntry he)
      (fun a hi hcol hlater => hfirst.advance hq he hi hcol hlater hprev) hfloor hf k hready
    exact ⟨l,.release (.append hentry htail) hsub,hfinal⟩

lemma scheduled_compactMapTail {floor : Nat} {A : Warrant} {n q r ev} :
    TCompactMapTail n q r ev → AtLine q → (∀ a, SIndent n q a → a.col=n → LaterColonOk a → MapOrigin A a) → floor≤n → OwnerFollow (n+1) r →
      ∀ m, Ready m q → Completed A m q r floor
  | .nil _ _, hq, hmap, hfloor, hf, m, hr => ⟨m,.nil,hr⟩
  | .cons _ _ s₁ mid _ _ _ hi hlater he ht, hq, hmap, hfloor, hf, m, hr => by
    have hwidth := entry_col hi he hq
    obtain ⟨B,k,hentry,hready,hsub,hprev⟩ := scheduled_mapEntry he (.line hq hi) (hmap _ hi hwidth hlater) hwidth hfloor
      (compactMapTail_follow ht (end_mapEntry he) hf) m (ready_suffix hr (sIndent_suffix hi))
    have hfirst := (hmap _ hi hwidth hlater).weaken hsub
    obtain ⟨l,htail,hfinal⟩ := scheduled_compactMapTail (A:=B) ht (end_mapEntry he)
      (fun a hiLater hcol hlaterNext => hfirst.advance hwidth he hiLater hcol hlaterNext hprev) hfloor hf k hready
    exact ⟨l,.release (.append hentry htail) hsub,hfinal⟩
end

lemma original_document_schedule {q r : SurfPos} {ev : List Event}
    (h : TLBareDocument q r ev) (hf : DocFollow (skipSep r)) :
    Completed (fun o => o=.root q) none q r := by
  cases h with
  | mk _ _ _ hn _ =>
    exact scheduled_node (A:=fun o => o=.root q) hn (.root q) rfl (.root _) rfl (Nat.zero_le _) (.inl hf) none (ready_seed _)

end L4YAML.Tests.Guards.GrammarBlockPropertySchedule
