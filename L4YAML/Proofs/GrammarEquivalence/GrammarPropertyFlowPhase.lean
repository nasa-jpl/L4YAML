module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyFollower
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleGrammar
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowLayout

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarContextTape (inside inside_inFlowCtx)
open L4YAML.Tests.Guards.GrammarRoleTape (Role Demand Can Action Need After OrdinaryColonFollow)
open L4YAML.Tests.Guards.GrammarFlowFollowTape (FlowGuard)
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Proofs.Acceptance (TrailingOk)
open L4YAML.Tests.Guards.GrammarRoleGrammar
open L4YAML.Tests.Guards.GrammarPropertyFollower
namespace L4YAML.Tests.Guards.GrammarPropertyFlowPhase

/-- Source lexical reads carry one common original flow floor. Role and
layout are certified by the same derivation, rather than by separate
possibly-incompatible source paths. -/
inductive Phase where
  | empty | anchor | tag | both
  deriving DecidableEq, Repr

abbrev Req := Option Phase
def Allows (req : Req) (p : Phase) : Prop := req=none ∨ req=some p

def addAnchor : Phase → Phase
  | .empty => .anchor
  | _ => .both
def addTag : Phase → Phase
  | .empty => .tag
  | _ => .both

inductive Read (n : Nat) (mode : Bool) : SurfPos → SurfPos → Action → List Event → Phase → Phase → Prop where
  | sep {c s m ph} : SSeparate n c s m → Read n mode s m .trivia [] ph ph
  | plain {c s m ph} : SNsPlain n c s m → mode = inside c → FlowGuard n c s m → Read n mode s m .plain [] ph .empty
  | quotedSingle {c s m ph} : SCSingleQuoted n c s m → NotQuote m → OuterEnd mode m → Read n mode s m .json [] ph .empty
  | quotedDouble {c s m ph} : SCDoubleQuoted n c s m → OuterEnd mode m → Read n mode s m .json [] ph .empty
  | tag {s m ph} : SCNsTagProperty s m → TagStop m → SafePropertyEnd mode m → (ph=.empty ∨ ph=.anchor) → Read n mode s m .prop (tagEvents (span s m)) ph (addTag ph)
  | anchor {s m ph} : SCNsAnchorProperty s m → SafePropertyEnd mode m → (ph=.empty ∨ ph=.tag) → Read n mode s m .prop (anchorEvents (span s m)) ph (addAnchor ph)
  | alias {s m} : SCNsAliasNode s m → OuterEnd mode m → SafePropertyEnd mode m → Read n mode s m .plain (aliasEvents (span s m)) .empty .empty
  | question {s m ph} : GLit '?' s m → (mode = false ∨ blankHead m.chars = true) → Read n mode s m .question [] ph .empty
  | colon {s m ph} : GLit ':' s m → (mode = false ∨ OrdinaryColonFollow m.chars) → Read n mode s m .colon [] ph .empty
  | gluedColon {s m ph} : GLit ':' s m → Read n mode s m .gluedColon [] ph .empty
  | comma {s m ph} : GLit ',' s m → Read n mode s m .comma [] ph .empty


inductive Fragment (n : Nat) : SurfPos → SurfPos → List Bool → List Bool → Role → Role → List Event → Phase → Phase → Prop where
  | neutral {s m stack before act ev ph ph'} : Read n (!stack.isEmpty) s m act ev ph ph' →
      Need (!stack.isEmpty) before act → Fragment n s m stack stack before (After before act) ev ph ph'
  | seqOpen {s m stack before ph} : GLit '[' s m → Can (!stack.isEmpty) .starter before →
      Fragment n s m stack (true::stack) before .fresh [] ph .empty
  | seqClose {s m stack before ph} : GLit ']' s m → (stack = [] → TrailingOk m.chars) →
      Fragment n s m (true::stack) stack before .json [] ph .empty
  | mapOpen {s m stack before ph} : GLit '{' s m → Can (!stack.isEmpty) .starter before →
      Fragment n s m stack (false::stack) before .fresh [] ph .empty
  | mapClose {s m stack before ph} : GLit '}' s m → (stack = [] → TrailingOk m.chars) →
      Fragment n s m (false::stack) stack before .json [] ph .empty

inductive Tape (n : Nat) : SurfPos → SurfPos → List Bool → List Bool → Role → Role → List Event → Phase → Phase → Prop where
  | nil {s stack r ph} : Tape n s s stack stack r r [] ph ph
  | atom {s m a b r u ev ph ph'} : Fragment n s m a b r u ev ph ph' → Tape n s m a b r u ev ph ph'
  | append {s m f a b c r u v ev1 ev2 ph ph' ph''} : Tape n s m a b r u ev1 ph ph' → Tape n m f b c u v ev2 ph' ph'' → Tape n s f a c r v (ev1++ev2) ph ph''


abbrev Balanced (n : Nat) (mode : Bool) (pre post : Demand) (s m : SurfPos) (ev : List Event) (p q : Req) :=
  ∀ stack, (!stack.isEmpty) = mode → ∀ before, Can mode pre before →
    ∀ ph, Allows p ph → ∃ after ph', Tape n s m stack stack before after ev ph ph' ∧ Can mode post after ∧ Allows q ph'

lemma weaken {n : Nat} {mode : Bool} {P Q R S : Demand} {s m : SurfPos} {ev : List Event} {p q : Req}
    (h : Balanced n mode P Q s m ev p q)
    (hp : ∀ r, Can mode R r → Can mode P r := by intro r hr; cases r <;> simp_all [Can])
    (hq : ∀ r, Can mode Q r → Can mode S r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced n mode R S s m ev p q := by
  intro stack hm r hr ph ha
  obtain ⟨t,ph',ht,hqt,ha'⟩ := h stack hm r (hp _ hr) ph ha
  exact ⟨t,ph',ht,hq _ hqt,ha'⟩

lemma phaseWeaken {n : Nat} {mode : Bool} {P Q : Demand} {s m : SurfPos} {ev : List Event} {p q : Req}
    (h : Balanced n mode P Q s m ev p q) (p' q' : Req)
    (hp : ∀ r, Allows p' r → Allows p r := by intro r hr; first | exact hr | exact .inl rfl | simp_all [Allows])
    (hq : ∀ r, Allows q r → Allows q' r := by intro r hr; first | exact hr | exact .inl rfl | simp_all [Allows]) :
    Balanced n mode P Q s m ev p' q' := by
  intro stack hm r hr ph ha
  obtain ⟨t,ph',ht,hqt,ha'⟩ := h stack hm r hr ph (hp _ ha)
  exact ⟨t,ph',ht,hqt,hq _ ha'⟩

lemma seq {n : Nat} {mode : Bool} {P Q R : Demand} {s m f : SurfPos} {ev ev2 : List Event} {p q r : Req}
    (h : Balanced n mode P Q s m ev p q) (h' : Balanced n mode Q R m f ev2 q r) :
    Balanced n mode P R s f (ev++ev2) p r := by
  intro stack hm role hr ph ha
  obtain ⟨u,pu,hu,hqu,hpu⟩ := h stack hm role hr ph ha
  obtain ⟨v,pv,hv,hsv,hpv⟩ := h' stack hm u hqu pu hpu
  exact ⟨v,pv,.append hu hv,hsv,hpv⟩

lemma oneSep {n : Nat} {mode : Bool} {P : Demand} {s m : SurfPos} {p : Req}
    (h : ∀ ph, Read n mode s m .trivia [] ph ph) :
    Balanced n mode P P s m [] p p := by
  intro stack hm r hr ph ha
  exact ⟨r,ph,.atom (.neutral (stack:=stack) (before:=r) (act:=.trivia) (hm.symm ▸ h ph) trivial),hr,ha⟩

lemma onePlain {n : Nat} {mode : Bool} {s m : SurfPos} {ev : List Event} {p : Req}
    (h : ∀ ph, Read n mode s m .plain ev ph .empty) :
    Balanced n mode .starter .node s m ev p (some .empty) := by
  intro stack hm r hr ph ha
  refine ⟨.yaml,.empty,.atom (.neutral (stack:=stack) (before:=r) (act:=.plain) (hm.symm ▸ h ph) ?_),by simp [Can],by simp [Allows]⟩
  simpa [Need,hm] using hr

lemma oneAlias {n : Nat} {mode : Bool} {s m : SurfPos} {ev : List Event}
    (h : Read n mode s m .plain ev .empty .empty) :
    Balanced n mode .starter .node s m ev (some .empty) (some .empty) := by
  intro stack hm r hr ph ha
  have he : ph=.empty := by simpa [Allows,eq_comm] using ha
  subst ph
  refine ⟨.yaml,.empty,.atom (.neutral (stack:=stack) (before:=r) (act:=.plain) (hm.symm ▸ h) ?_),by simp [Can],by simp [Allows]⟩
  simpa [Need,hm] using hr

lemma oneJson {n : Nat} {mode : Bool} {s m : SurfPos} {p : Req}
    (h : ∀ ph, Read n mode s m .json [] ph .empty) :
    Balanced n mode .starter .json s m [] p (some .empty) := by
  intro stack hm r hr ph ha
  refine ⟨.json,.empty,.atom (.neutral (stack:=stack) (before:=r) (act:=.json) (hm.symm ▸ h ph) ?_),rfl,by simp [Allows]⟩
  simpa [Need,hm] using hr

lemma oneProp {n : Nat} {mode : Bool} {s m : SurfPos} {ev : List Event} {ph ph' : Phase}
    (h : Read n mode s m .prop ev ph ph') :
    Balanced n mode .starter .mid s m ev (some ph) (some ph') := by
  intro stack hm r hr x ha
  have he : x=ph := by simpa [Allows,eq_comm] using ha
  subst x
  refine ⟨.mid,ph',.atom (.neutral (stack:=stack) (before:=r) (act:=.prop) (hm.symm ▸ h) ?_),rfl,by simp [Allows]⟩
  simpa [Need,hm] using hr

lemma oneQuestion {n : Nat} {mode : Bool} {s m : SurfPos} {p : Req}
    (h : ∀ ph, Read n mode s m .question [] ph .empty) :
    Balanced n mode .fresh .mid s m [] p (some .empty) := by
  intro stack hm r hr ph ha
  refine ⟨.mid,.empty,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h ph) ?_),rfl,by simp [Allows]⟩
  exact Or.inr hr

lemma oneColon {n : Nat} {mode : Bool} {s m : SurfPos} {p : Req}
    (h : ∀ ph, Read n mode s m .colon [] ph .empty) :
    Balanced n mode .any .mid s m [] p (some .empty) := by
  intro stack hm r _ ph ha
  exact ⟨.mid,.empty,.atom (.neutral (stack:=stack) (before:=r) (act:=.colon) (hm.symm ▸ h ph) trivial),rfl,by simp [Allows]⟩

lemma oneGluedColon {n : Nat} {s m : SurfPos} {p : Req}
    (h : ∀ ph, Read n true s m .gluedColon [] ph .empty) :
    Balanced n true .json .mid s m [] p (some .empty) := by
  intro stack hm r hr ph ha
  exact ⟨.mid,.empty,.atom (.neutral (stack:=stack) (before:=r) (act:=.gluedColon)
    (hm.symm ▸ h ph) ⟨hm,hr⟩),rfl,by simp [Allows]⟩

lemma oneComma {n : Nat} {s m : SurfPos} {p : Req}
    (h : ∀ ph, Read n true s m .comma [] ph .empty) :
    Balanced n true .node .fresh s m [] p (some .empty) := by
  intro stack hm r hr ph ha
  exact ⟨.fresh,.empty,.atom (.neutral (stack:=stack) (before:=r) (act:=.comma) (hm.symm ▸ h ph) ⟨hm,hr⟩),rfl,by simp [Allows]⟩

lemma surroundSeq {n : Nat} {mode : Bool} {s a b f : SurfPos} {ev : List Event} {p q : Req} (l : GLit '[' s a)
    (h : Balanced n true .fresh .any a b ev (some .empty) q) (r : GLit ']' b f)
    (htrail : OuterEnd mode f) :
    Balanced n mode .starter .json s f ev p (some .empty) := by
  intro stack hm before hbefore ph ha
  obtain ⟨after,ph',ha,_⟩ := h (true::stack) rfl .fresh rfl .empty (by simp [Allows])
  have ht : stack = [] → TrailingOk f.chars := by
    intro hnil
    have hz : mode = false := by simp [hnil] at hm; exact hm
    exact htrail hz (by cases r; simp)
  exact ⟨.json,.empty,by simpa using Tape.append (.atom (.seqOpen l (hm.symm ▸ hbefore))) (.append ha (.atom (.seqClose r ht))),rfl,by simp [Allows]⟩

lemma surroundMap {n : Nat} {mode : Bool} {s a b f : SurfPos} {ev : List Event} {p q : Req} (l : GLit '{' s a)
    (h : Balanced n true .fresh .any a b ev (some .empty) q) (r : GLit '}' b f)
    (htrail : OuterEnd mode f) :
    Balanced n mode .starter .json s f ev p (some .empty) := by
  intro stack hm before hbefore ph ha
  obtain ⟨after,ph',ha,_⟩ := h (false::stack) rfl .fresh rfl .empty (by simp [Allows])
  have ht : stack = [] → TrailingOk f.chars := by
    intro hnil
    have hz : mode = false := by simp [hnil] at hm; exact hm
    exact htrail hz (by cases r; simp)
  exact ⟨.json,.empty,by simpa using Tape.append (.atom (.mapOpen l (hm.symm ▸ hbefore))) (.append ha (.atom (.mapClose r ht))),rfl,by simp [Allows]⟩

lemma optSep {n : Nat} {mode : Bool} {P : Demand} {Q : SurfPos → SurfPos → Prop} {p : Req}
    (liftP : ∀ {s m}, Q s m → Balanced n mode P P s m [] p p) {s m : SurfPos} (h : GOpt Q s m) :
    Balanced n mode P P s m [] p p := by
  cases h with
  | none => exact fun _ _ r hr ph ha => ⟨r,ph,.nil,hr,ha⟩
  | some _ h => exact liftP h

lemma flowcast {n : Nat} {c : YamlContext} {P Q : Demand} {s m : SurfPos} {ev : List Event} {p q : Req}
    (h : inside c = true) (b : Balanced n (inside c) P Q s m ev p q) : Balanced n true P Q s m ev p q :=
  h ▸ b

lemma props {n c s m ev} (h : TCNsProperties n c s m ev) (hm : SafeEnd m) (hprop : SafePropertyEnd (inside c) m) :
    Balanced n (inside c) .starter .mid s m ev (some .empty) none := by
  cases h with
  | tagFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => simpa [h1.2,addTag] using phaseWeaken (oneProp (.tag (ph:=.empty) h1.1 (safeTag h1.1 hm) hprop (.inl rfl))) (some .empty) none
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ha =>
        simpa [h1.2,ha.2,hs.2,List.append_assoc,addTag,addAnchor] using phaseWeaken (seq (oneProp (.tag (ph:=.empty) h1.1 (safeTag h1.1 (safeSep hs.1)) (property_sep hs.1) (.inl rfl)))
          (seq (oneSep (P:=.mid) (fun _ => .sep hs.1))
            (weaken (R:=.mid) (S:=.mid) (oneProp (.anchor (ph:=.tag) ha.1 hprop (.inr rfl)))))) (some .empty) none
  | anchorFirst _ _ _ _ _ h1 h2 =>
    cases h2 with
    | none => simpa [h1.2,addAnchor] using phaseWeaken (oneProp (.anchor (ph:=.empty) h1.1 hprop (.inl rfl))) (some .empty) none
    | some _ _ _ hu =>
      cases hu with
      | mk _ _ _ _ _ hs ht =>
        simpa [h1.2,ht.2,hs.2,List.append_assoc,addTag,addAnchor] using phaseWeaken (seq (oneProp (.anchor (ph:=.empty) h1.1 (property_sep hs.1) (.inl rfl)))
          (seq (oneSep (P:=.mid) (fun _ => .sep hs.1))
            (weaken (R:=.mid) (S:=.mid) (oneProp (.tag (ph:=.anchor) ht.1 (safeTag ht.1 hm) hprop (.inr rfl)))))) (some .empty) none

mutual
lemma tFlowNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowNode n c s m ev → SafeEnd m → (inside c = true → FStop n c m) → OuterEnd (inside c) m → SafePropertyEnd (inside c) m → Balanced n (inside c) .starter .node s m ev (some .empty) none
  | .alias _ _ _ _ _ h0, hm, hf, ht, hprop => by simpa [h0.2,List.append_assoc] using phaseWeaken (oneAlias (.alias h0.1 ht hprop)) (some .empty) none
  | .content _ _ _ _ _ h0, hm, hf, ht, hprop => by simpa [List.append_assoc] using phaseWeaken (tFlowContentTape h0 (by safe_boundary) hf ht) (some .empty) none
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3, hm, hf, ht, hprop => by simpa [List.append_assoc] using phaseWeaken (seq (props h0 (by safe_boundary) (property_sep h1)) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (weaken (R:=.mid) (S:=.node) (tFlowContentTape h3 (by safe_boundary) hf ht)))) (some .empty) none
  | .propsEmpty _ _ _ _ _ h0, hm, hf, ht, hprop => by simpa [List.append_assoc] using weaken (R:=.starter) (S:=.node) (props h0 (by safe_boundary) hprop)

lemma tFlowContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowContent n c s m ev → SafeEnd m → (inside c = true → FStop n c m) → OuterEnd (inside c) m → Balanced n (inside c) .starter .node s m ev none (some .empty)
  | .plain _ _ _ _ h0, hm, hf, ht => by simpa [List.append_assoc] using onePlain (fun _ => .plain h0 rfl (hf))
  | .flowSeq _ _ _ _ _ h0, hm, hf, ht => by simpa [List.append_assoc] using weaken (R:=.starter) (S:=.node) (tFlowSequenceTape h0 (by safe_boundary) ht)
  | .flowMap _ _ _ _ _ h0, hm, hf, ht => by simpa [List.append_assoc] using weaken (R:=.starter) (S:=.node) (tFlowMappingTape h0 (by safe_boundary) ht)
  | .singleQ _ _ _ _ h0, hm, hf, ht => by simpa [List.append_assoc] using weaken (R:=.starter) (S:=.node) (oneJson (fun _ => .quotedSingle h0 (safeSingle h0 (by safe_boundary)) ht))
  | .doubleQ _ _ _ _ h0, hm, hf, ht => by simpa [List.append_assoc] using weaken (R:=.starter) (S:=.node) (oneJson (fun _ => .quotedDouble h0 ht))

lemma tCFlowJsonContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonContent n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced n (inside c) .starter .json s m ev none (some .empty)
  | .flowSeq _ _ _ _ _ h0, hm, ht => by simpa [List.append_assoc] using tFlowSequenceTape h0 (by safe_boundary) ht
  | .flowMap _ _ _ _ _ h0, hm, ht => by simpa [List.append_assoc] using tFlowMappingTape h0 (by safe_boundary) ht
  | .singleQ _ _ _ _ h0, hm, ht => by simpa [List.append_assoc] using oneJson (fun _ => .quotedSingle h0 (safeSingle h0 (by safe_boundary)) ht)
  | .doubleQ _ _ _ _ h0, hm, ht => by simpa [List.append_assoc] using oneJson (fun _ => .quotedDouble h0 ht)

lemma tCFlowJsonNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonNode n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced n (inside c) .starter .json s m ev (some .empty) (some .empty)
  | .content _ _ _ _ _ h0, hm, ht => by simpa [List.append_assoc] using phaseWeaken (tCFlowJsonContentTape h0 (by safe_boundary) ht) (some .empty) (some .empty)
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2, hm, ht => by simpa [List.append_assoc] using seq (props h0 (by safe_boundary) (property_sep h1)) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (weaken (R:=.mid) (S:=.json) (tCFlowJsonContentTape h2 (by safe_boundary) ht)))

lemma tFlowSequenceTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSequence n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced n (inside c) .starter .json s m ev none (some .empty)
  | .empty _ _ _ _ _ _ h0 h1 h2, hm, ht => by simpa [List.append_assoc] using surroundSeq h0 (weaken (R:=.fresh) (S:=.any) (optSep (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) h1)) h2 ht
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, ht => by simpa [List.append_assoc] using surroundSeq h0 (seq (optSep (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) h1) (tFlowSeqEntriesTape (inside_inFlowCtx _) h2 (by safe_boundary) (litStop_of_lit h3 (by simp)))) h3 ht

lemma tFlowSeqEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowSeqEntries n c s m ev → SafeEnd m → EStop m → Balanced n true .fresh .any s m ev (some .empty) none
  | .single _ _ _ _ _ _ h0 h1, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.any) (seq (tFlowSeqEntryTape hctx h0 (by safe_boundary) ⟨_,h1,hf⟩) (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1))) (some .empty) none
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (tFlowSeqEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1) (seq (oneComma (fun _ => .comma h2)) (seq (optSep (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) h3) (tFlowSeqEntriesTape hctx h4 (by safe_boundary) hf))))) (some .empty) none
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.any) (seq (tFlowSeqEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1) (seq (oneComma (fun _ => .comma h2)) (optSep (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) h3))))) (some .empty) none

lemma tFlowSeqEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowSeqEntry n c s m ev → SafeEnd m → EFollow n c m → Balanced n true .fresh .node s m ev (some .empty) none
  | .node _ _ _ _ _ h0, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))) (some .empty) none
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 h5, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3)) (fun _ => key_fstop h1 h3 (Or.inr ⟨_,h4,h5⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_opt_sep h1 (property_ordinary_colon h3 (colon_follow_at h3 (Or.inr ⟨_,h4,h5⟩) hf)))))) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1) (seq (weaken (R:=.node) (S:=.mid) (oneColon (fun _ => .colon h3 (Or.inr (colon_follow_at h3 (Or.inr ⟨_,h4,h5⟩) hf))))) (seq (oneSep (P:=.mid) (fun _ => .sep h4)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h5 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))) (some .empty) none
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 _ h3, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3)) (fun _ => key_fstop h1 h3 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_opt_sep h1 (property_ordinary_colon h3 (colon_follow_at h3 (Or.inl ⟨rfl,rfl⟩) hf)))))) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1) (weaken (R:=.node) (S:=.mid) (oneColon (fun _ => .colon h3 (Or.inr (colon_follow_at h3 (Or.inl ⟨rfl,rfl⟩) hf)))))))) (some .empty) none
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 h5, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (weaken (R:=.fresh) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h3)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (fun _ => .sep h)) h1) (seq (oneGluedColon (fun _ => .gluedColon h3)) (seq (optSep (P:=.mid) (fun h => oneSep (fun _ => .sep h)) h4) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h5 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))) (some .empty) none
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (seq (weaken (R:=.mid) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (fun _ => .sep h)) h3) (seq (oneGluedColon (fun _ => .gluedColon h4)) (seq (optSep (P:=.mid) (fun h => oneSep (fun _ => .sep h)) h5) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))))) (some .empty) none
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inr ⟨_,h5,h6⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_opt_sep h3 (property_ordinary_colon h4 (colon_follow_at h4 (Or.inr ⟨_,h5,h6⟩) hf)))))) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h3) (seq (weaken (R:=.node) (S:=.mid) (oneColon (fun _ => .colon h4 (Or.inr (colon_follow_at h4 (Or.inr ⟨_,h5,h6⟩) hf))))) (seq (oneSep (P:=.mid) (fun _ => .sep h5)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))))) (some .empty) none
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_opt_sep h3 (property_ordinary_colon h4 (colon_follow_at h4 (Or.inl ⟨rfl,rfl⟩) hf)))))) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h3) (weaken (R:=.node) (S:=.mid) (oneColon (fun _ => .colon h4 (Or.inr (colon_follow_at h4 (Or.inl ⟨rfl,rfl⟩) hf)))))))))) (some .empty) none
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))) (some .empty) none
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (oneSep (P:=.mid) (fun _ => .sep h1)))) (some .empty) none
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (weaken (R:=.fresh) (S:=.mid) (oneColon (fun _ => .colon h0 (Or.inr (colon_follow_at h0 (Or.inr ⟨_,h1,h2⟩) hf))))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))) (some .empty) none
  | .emptyKeyEmpty _ _ _ _ h0, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (weaken (R:=.fresh) (S:=.mid) (oneColon (fun _ => .colon h0 (Or.inr (colon_follow_at h0 (Or.inl ⟨rfl,rfl⟩) hf)))))) (some .empty) none
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (seq (weaken (R:=.mid) (S:=.mid) (oneColon (fun _ => .colon h2 (Or.inr (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf))))) (seq (oneSep (P:=.mid) (fun _ => .sep h3)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))) (some .empty) none
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (weaken (R:=.mid) (S:=.mid) (oneColon (fun _ => .colon h2 (Or.inr (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf)))))))) (some .empty) none

lemma tFlowMappingTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapping n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced n (inside c) .starter .json s m ev none (some .empty)
  | .empty _ _ _ _ _ _ h0 h1 h2, hm, ht => by simpa [List.append_assoc] using surroundMap h0 (weaken (R:=.fresh) (S:=.any) (optSep (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) h1)) h2 ht
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, ht => by simpa [List.append_assoc] using surroundMap h0 (seq (optSep (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) h1) (tFlowMapEntriesTape (inside_inFlowCtx _) h2 (by safe_boundary) (litStop_of_lit h3 (by simp)))) h3 ht

lemma tFlowMapEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowMapEntries n c s m ev → SafeEnd m → EStop m → Balanced n true .fresh .any s m ev (some .empty) none
  | .single _ _ _ _ _ _ h0 h1, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.any) (seq (tFlowMapEntryTape hctx h0 (by safe_boundary) ⟨_,h1,hf⟩) (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1))) (some .empty) none
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (tFlowMapEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1) (seq (oneComma (fun _ => .comma h2)) (seq (optSep (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) h3) (tFlowMapEntriesTape hctx h4 (by safe_boundary) hf))))) (some .empty) none
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.any) (seq (tFlowMapEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1) (seq (oneComma (fun _ => .comma h2)) (optSep (P:=.fresh) (fun h => oneSep (fun _ => .sep h)) h3))))) (some .empty) none

lemma tFlowMapEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowMapEntry n c s m ev → SafeEnd m → EFollow n c m → Balanced n true .fresh .node s m ev (some .empty) none
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inr ⟨_,h5,h6⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_opt_sep h3 (property_ordinary_colon h4 (colon_follow_at h4 (Or.inr ⟨_,h5,h6⟩) hf)))))) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h3) (seq (weaken (R:=.node) (S:=.mid) (oneColon (fun _ => .colon h4 (Or.inr (colon_follow_at h4 (Or.inr ⟨_,h5,h6⟩) hf))))) (seq (oneSep (P:=.mid) (fun _ => .sep h5)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))))) (some .empty) none
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_opt_sep h3 (property_ordinary_colon h4 (colon_follow_at h4 (Or.inl ⟨rfl,rfl⟩) hf)))))) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h3) (weaken (R:=.node) (S:=.mid) (oneColon (fun _ => .colon h4 (Or.inr (colon_follow_at h4 (Or.inl ⟨rfl,rfl⟩) hf)))))))))) (some .empty) none
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))) (some .empty) none
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2)) (fun _ => key_fstop h1 h2 (Or.inr ⟨_,h3,h4⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_opt_sep h1 (property_ordinary_colon h2 (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf)))))) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1) (seq (weaken (R:=.node) (S:=.mid) (oneColon (fun _ => .colon h2 (Or.inr (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf))))) (seq (oneSep (P:=.mid) (fun _ => .sep h3)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))) (some .empty) none
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2)) (fun _ => key_fstop h1 h2 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_opt_sep h1 (property_ordinary_colon h2 (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf)))))) (seq (optSep (P:=.node) (fun h => oneSep (fun _ => .sep h)) h1) (weaken (R:=.node) (S:=.mid) (oneColon (fun _ => .colon h2 (Or.inr (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf)))))))) (some .empty) none
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (weaken (R:=.fresh) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h2)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (fun _ => .sep h)) h1) (seq (oneGluedColon (fun _ => .gluedColon h2)) (seq (optSep (P:=.mid) (fun h => oneSep (fun _ => .sep h)) h3) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))) (some .empty) none
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (seq (weaken (R:=.mid) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (fun _ => .sep h)) h3) (seq (oneGluedColon (fun _ => .gluedColon h4)) (seq (optSep (P:=.mid) (fun h => oneSep (fun _ => .sep h)) h5) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))))) (some .empty) none
  | .bareKey _ _ _ _ _ h0, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))) (some .empty) none
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (weaken (R:=.fresh) (S:=.mid) (oneColon (fun _ => .colon h0 (Or.inr (colon_follow_at h0 (Or.inr ⟨_,h1,h2⟩) hf))))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))) (some .empty) none
  | .emptyKeyEmpty _ _ _ _ h0, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (weaken (R:=.fresh) (S:=.mid) (oneColon (fun _ => .colon h0 (Or.inr (colon_follow_at h0 (Or.inl ⟨rfl,rfl⟩) hf)))))) (some .empty) none
  | .explicitEmptyNodes _ _ _ _ _ h0 h1, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (oneSep (P:=.mid) (fun _ => .sep h1)))) (some .empty) none
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => by simpa [List.append_assoc] using phaseWeaken (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (seq (weaken (R:=.mid) (S:=.mid) (oneColon (fun _ => .colon h2 (Or.inr (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf))))) (seq (oneSep (P:=.mid) (fun _ => .sep h3)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0) (by rw [hctx]; exact property_efollow hf)))))))) (some .empty) none
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm, hf => by simpa [List.append_assoc] using phaseWeaken (weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (fun _ => .question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (fun _ => .sep h1)) (weaken (R:=.mid) (S:=.mid) (oneColon (fun _ => .colon h2 (Or.inr (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf)))))))) (some .empty) none

end
end L4YAML.Tests.Guards.GrammarPropertyFlowPhase
