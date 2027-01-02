module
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
namespace L4YAML.Tests.Guards.GrammarLayoutRole

/-- Source lexical reads carry one common original flow floor. Role and
layout are certified by the same derivation, rather than by separate
possibly-incompatible source paths. -/
inductive Read (n : Nat) (mode : Bool) : SurfPos → SurfPos → Action → Prop where
  | sep {c s m} : SSeparate n c s m → Read n mode s m .trivia
  | plain {c s m} : SNsPlain n c s m → mode = inside c → FlowGuard n c s m → Read n mode s m .plain
  | quotedSingle {c s m} : SCSingleQuoted n c s m → NotQuote m → OuterEnd mode m → Read n mode s m .json
  | quotedDouble {c s m} : SCDoubleQuoted n c s m → OuterEnd mode m → Read n mode s m .json
  | tag {s m} : SCNsTagProperty s m → TagStop m → Read n mode s m .prop
  | anchor {s m} : SCNsAnchorProperty s m → Read n mode s m .prop
  | alias {s m} : SCNsAliasNode s m → OuterEnd mode m → Read n mode s m .plain
  | question {s m} : GLit '?' s m → (mode = false ∨ blankHead m.chars = true) → Read n mode s m .question
  | colon {s m} : GLit ':' s m → (mode = false ∨ OrdinaryColonFollow m.chars) → Read n mode s m .colon
  | gluedColon {s m} : GLit ':' s m → Read n mode s m .gluedColon
  | comma {s m} : GLit ',' s m → Read n mode s m .comma


inductive Fragment (n : Nat) : SurfPos → SurfPos → List Bool → List Bool → Role → Role → Prop where
  | neutral {s m stack before act} : Read n (!stack.isEmpty) s m act →
      Need (!stack.isEmpty) before act → Fragment n s m stack stack before (After before act)
  | seqOpen {s m stack before} : GLit '[' s m → Can (!stack.isEmpty) .starter before →
      Fragment n s m stack (true::stack) before .fresh
  | seqClose {s m stack before} : GLit ']' s m → (stack = [] → TrailingOk m.chars) →
      Fragment n s m (true::stack) stack before .json
  | mapOpen {s m stack before} : GLit '{' s m → Can (!stack.isEmpty) .starter before →
      Fragment n s m stack (false::stack) before .fresh
  | mapClose {s m stack before} : GLit '}' s m → (stack = [] → TrailingOk m.chars) →
      Fragment n s m (false::stack) stack before .json

inductive Tape (n : Nat) : SurfPos → SurfPos → List Bool → List Bool → Role → Role → Prop where
  | nil {s stack r} : Tape n s s stack stack r r
  | atom {s m a b r u} : Fragment n s m a b r u → Tape n s m a b r u
  | append {s m f a b c r u v} : Tape n s m a b r u → Tape n m f b c u v → Tape n s f a c r v

abbrev Balanced (n : Nat) (mode : Bool) (pre post : Demand) (s m : SurfPos) :=
  ∀ stack, (!stack.isEmpty) = mode → ∀ before, Can mode pre before →
    ∃ after, Tape n s m stack stack before after ∧ Can mode post after

lemma weaken {n : Nat} {mode : Bool} {P Q R S : Demand} {s m : SurfPos}
    (h : Balanced n mode P Q s m)
    (hp : ∀ r, Can mode R r → Can mode P r := by intro r hr; cases r <;> simp_all [Can])
    (hq : ∀ r, Can mode Q r → Can mode S r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced n mode R S s m := by
  intro stack hm r hr
  obtain ⟨t,ht,hqt⟩ := h stack hm r (hp _ hr)
  exact ⟨t,ht,hq _ hqt⟩

lemma join {n : Nat} {mode : Bool} {P Q R S : Demand} {s m f : SurfPos}
    (h : Balanced n mode P Q s m) (h' : Balanced n mode R S m f)
    (hs : ∀ r, Can mode Q r → Can mode R r := by intro r hr; cases r <;> simp_all [Can]) :
    Balanced n mode P S s f := by
  intro stack hm r hr
  obtain ⟨u,hu,hqu⟩ := h stack hm r hr
  obtain ⟨v,hv,hsv⟩ := h' stack hm u (hs _ hqu)
  exact ⟨v,.append hu hv,hsv⟩

lemma oneSep {n : Nat} {mode : Bool} {P : Demand} {s m : SurfPos} (h : Read n mode s m .trivia) :
    Balanced n mode P P s m := by
  intro stack hm r hr
  exact ⟨r,.atom (.neutral (stack:=stack) (before:=r) (act:=.trivia) (hm.symm ▸ h) trivial),hr⟩
lemma onePlain {n : Nat} {mode : Bool} {s m : SurfPos} (h : Read n mode s m .plain) :
    Balanced n mode .starter .node s m := by
  intro stack hm r hr
  refine ⟨.yaml,.atom (.neutral (stack:=stack) (before:=r) (act:=.plain) (hm.symm ▸ h) ?_),by simp [Can]⟩
  simpa [Need,hm] using hr
lemma oneJson {n : Nat} {mode : Bool} {s m : SurfPos} (h : Read n mode s m .json) :
    Balanced n mode .starter .json s m := by
  intro stack hm r hr
  refine ⟨.json,.atom (.neutral (stack:=stack) (before:=r) (act:=.json) (hm.symm ▸ h) ?_),rfl⟩
  simpa [Need,hm] using hr
lemma oneProp {n : Nat} {mode : Bool} {s m : SurfPos} (h : Read n mode s m .prop) :
    Balanced n mode .starter .mid s m := by
  intro stack hm r hr
  refine ⟨.mid,.atom (.neutral (stack:=stack) (before:=r) (act:=.prop) (hm.symm ▸ h) ?_),rfl⟩
  simpa [Need,hm] using hr
lemma oneQuestion {n : Nat} {mode : Bool} {s m : SurfPos} (h : Read n mode s m .question) :
    Balanced n mode .fresh .mid s m := by
  intro stack hm r hr
  refine ⟨.mid,.atom (.neutral (stack:=stack) (before:=r) (act:=.question) (hm.symm ▸ h) ?_),rfl⟩
  exact Or.inr hr
lemma oneColon {n : Nat} {mode : Bool} {s m : SurfPos} (h : Read n mode s m .colon) :
    Balanced n mode .any .mid s m := by
  intro stack hm r _
  exact ⟨.mid,.atom (.neutral (stack:=stack) (before:=r) (act:=.colon) (hm.symm ▸ h) trivial),rfl⟩
lemma oneGluedColon {n : Nat} {s m : SurfPos} (h : Read n true s m .gluedColon) :
    Balanced n true .json .mid s m := by
  intro stack hm r hr
  exact ⟨.mid,.atom (.neutral (stack:=stack) (before:=r) (act:=.gluedColon)
    (hm.symm ▸ h) ⟨hm,hr⟩),rfl⟩
lemma oneComma {n : Nat} {s m : SurfPos} (h : Read n true s m .comma) :
    Balanced n true .node .fresh s m := by
  intro stack hm r hr
  exact ⟨.fresh,.atom (.neutral (stack:=stack) (before:=r) (act:=.comma) (hm.symm ▸ h) ⟨hm,hr⟩),rfl⟩
lemma surroundSeq {n : Nat} {mode : Bool} {s a b f : SurfPos} (l : GLit '[' s a)
    (h : Balanced n true .fresh .any a b) (r : GLit ']' b f) (htrail : OuterEnd mode f) :
    Balanced n mode .starter .json s f := by
  intro stack hm before hbefore
  obtain ⟨after,ha,_⟩ := h (true::stack) rfl .fresh rfl
  have ht : stack = [] → TrailingOk f.chars := by
    intro hnil
    have hz : mode = false := by simp [hnil] at hm; exact hm
    exact htrail hz (by cases r; simp)
  exact ⟨.json,.append (.atom (.seqOpen l (hm.symm ▸ hbefore))) (.append ha (.atom (.seqClose r ht))),rfl⟩
lemma surroundMap {n : Nat} {mode : Bool} {s a b f : SurfPos} (l : GLit '{' s a)
    (h : Balanced n true .fresh .any a b) (r : GLit '}' b f) (htrail : OuterEnd mode f) :
    Balanced n mode .starter .json s f := by
  intro stack hm before hbefore
  obtain ⟨after,ha,_⟩ := h (false::stack) rfl .fresh rfl
  have ht : stack = [] → TrailingOk f.chars := by
    intro hnil
    have hz : mode = false := by simp [hnil] at hm; exact hm
    exact htrail hz (by cases r; simp)
  exact ⟨.json,.append (.atom (.mapOpen l (hm.symm ▸ hbefore))) (.append ha (.atom (.mapClose r ht))),rfl⟩

lemma optSep {n : Nat} {mode : Bool} {P : Demand} {Q : SurfPos → SurfPos → Prop}
    (liftP : ∀ {s m}, Q s m → Balanced n mode P P s m) {s m} (h : GOpt Q s m) :
    Balanced n mode P P s m := by
  cases h with
  | none => exact fun _ _ r hr => ⟨r,.nil,hr⟩
  | some _ h => exact liftP h

lemma seq {n : Nat} {mode : Bool} {P Q R : Demand} {s m f : SurfPos}
    (h : Balanced n mode P Q s m) (h' : Balanced n mode Q R m f) : Balanced n mode P R s f :=
  join h h' (fun _ hr => hr)
lemma flowcast {n : Nat} {c : YamlContext} {P Q : Demand} {s m : SurfPos}
    (h : inside c = true) (p : Balanced n (inside c) P Q s m) : Balanced n true P Q s m :=
  h ▸ p

lemma props {n c s m ev} (h : TCNsProperties n c s m ev) (hm : SafeEnd m) :
    Balanced n (inside c) .starter .mid s m := by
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


mutual
lemma tFlowNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowNode n c s m ev → SafeEnd m → (inside c = true → FStop n c m) → OuterEnd (inside c) m → Balanced n (inside c) .starter .node s m
  | .alias _ _ _ _ _ h0, hm, hf, ht => onePlain (.alias h0.1 ht)
  | .content _ _ _ _ _ h0, hm, hf, ht => tFlowContentTape h0 (by safe_boundary) hf ht
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 _ h3, hm, hf, ht => seq (props h0 (by safe_boundary)) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (tFlowContentTape h3 (by safe_boundary) hf ht)))
  | .propsEmpty _ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (props h0 (by safe_boundary))

lemma tFlowContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowContent n c s m ev → SafeEnd m → (inside c = true → FStop n c m) → OuterEnd (inside c) m → Balanced n (inside c) .starter .node s m
  | .plain _ _ _ _ h0, hm, hf, ht => onePlain (.plain h0 rfl (hf))
  | .flowSeq _ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (tFlowSequenceTape h0 (by safe_boundary) ht)
  | .flowMap _ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (tFlowMappingTape h0 (by safe_boundary) ht)
  | .singleQ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (oneJson (.quotedSingle h0 (safeSingle h0 (by safe_boundary)) ht))
  | .doubleQ _ _ _ _ h0, hm, hf, ht => weaken (R:=.starter) (S:=.node) (oneJson (.quotedDouble h0 ht))

lemma tCFlowJsonContentTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonContent n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced n (inside c) .starter .json s m
  | .flowSeq _ _ _ _ _ h0, hm, ht => tFlowSequenceTape h0 (by safe_boundary) ht
  | .flowMap _ _ _ _ _ h0, hm, ht => tFlowMappingTape h0 (by safe_boundary) ht
  | .singleQ _ _ _ _ h0, hm, ht => oneJson (.quotedSingle h0 (safeSingle h0 (by safe_boundary)) ht)
  | .doubleQ _ _ _ _ h0, hm, ht => oneJson (.quotedDouble h0 ht)

lemma tCFlowJsonNodeTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TCFlowJsonNode n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced n (inside c) .starter .json s m
  | .content _ _ _ _ _ h0, hm, ht => tCFlowJsonContentTape h0 (by safe_boundary) ht
  | .propsContent _ _ _ _ _ _ _ _ h0 h1 h2, hm, ht => seq (props h0 (by safe_boundary)) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.json) (tCFlowJsonContentTape h2 (by safe_boundary) ht)))

lemma tFlowSequenceTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowSequence n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced n (inside c) .starter .json s m
  | .empty _ _ _ _ _ _ h0 h1 h2, hm, ht => surroundSeq h0 (weaken (R:=.fresh) (S:=.any) (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1)) h2 ht
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, ht => surroundSeq h0 (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1) (tFlowSeqEntriesTape (inside_inFlowCtx _) h2 (by safe_boundary) (litStop_of_lit h3 (by simp)))) h3 ht

lemma tFlowSeqEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowSeqEntries n c s m ev → SafeEnd m → EStop m → Balanced n true .fresh .any s m
  | .single _ _ _ _ _ _ h0 h1, hm, hf => weaken (R:=.fresh) (S:=.any) (seq (tFlowSeqEntryTape hctx h0 (by safe_boundary) ⟨_,h1,hf⟩) (optSep (P:=.node) (fun h => oneSep (.sep h)) h1))
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => seq (tFlowSeqEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (oneComma (.comma h2)) (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h3) (tFlowSeqEntriesTape hctx h4 (by safe_boundary) hf))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, hf => weaken (R:=.fresh) (S:=.any) (seq (tFlowSeqEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (oneComma (.comma h2)) (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h3))))

lemma tFlowSeqEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowSeqEntry n c s m ev → SafeEnd m → EFollow n c m → Balanced n true .fresh .node s m
  | .node _ _ _ _ _ h0, hm, hf => weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))
  | .pairValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 h5, hm, hf => seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3)) (fun _ => key_fstop h1 h3 (Or.inr ⟨_,h4,h5⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (weaken (R:=.node) (S:=.mid) (oneColon (.colon h3 (Or.inr (colon_follow_at h3 (Or.inr ⟨_,h4,h5⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h4)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h5 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))
  | .pairEmpty _ _ _ _ _ _ _ h0 h1 _ h3, hm, hf => weaken (R:=.fresh) (S:=.node) (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h3)) (fun _ => key_fstop h1 h3 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (weaken (R:=.node) (S:=.mid) (oneColon (.colon h3 (Or.inr (colon_follow_at h3 (Or.inl ⟨rfl,rfl⟩) hf)))))))
  | .pairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 _ h3 h4 h5, hm, hf => seq (weaken (R:=.fresh) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h3)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (.sep h)) h1) (seq (oneGluedColon (.gluedColon h3)) (seq (optSep (P:=.mid) (fun h => oneSep (.sep h)) h4) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h5 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))
  | .explicitPairJsonAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (.sep h)) h3) (seq (oneGluedColon (.gluedColon h4)) (seq (optSep (P:=.mid) (fun h => oneSep (.sep h)) h5) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))))
  | .explicitPairValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inr ⟨_,h5,h6⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h3) (seq (weaken (R:=.node) (S:=.mid) (oneColon (.colon h4 (Or.inr (colon_follow_at h4 (Or.inr ⟨_,h5,h6⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h5)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))))
  | .explicitPairEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h3) (weaken (R:=.node) (S:=.mid) (oneColon (.colon h4 (Or.inr (colon_follow_at h4 (Or.inl ⟨rfl,rfl⟩) hf)))))))))
  | .explicitPairKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm, hf => seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))
  | .explicitPairEmptyNodes _ _ _ _ _ h0 h1, hm, hf => weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (oneSep (P:=.mid) (.sep h1)))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm, hf => seq (weaken (R:=.fresh) (S:=.mid) (oneColon (.colon h0 (Or.inr (colon_follow_at h0 (Or.inr ⟨_,h1,h2⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))
  | .emptyKeyEmpty _ _ _ _ h0, hm, hf => weaken (R:=.fresh) (S:=.node) (weaken (R:=.fresh) (S:=.mid) (oneColon (.colon h0 (Or.inr (colon_follow_at h0 (Or.inl ⟨rfl,rfl⟩) hf)))))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h3)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm, hf => weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf)))))))

lemma tFlowMappingTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} : TFlowMapping n c s m ev → SafeEnd m → OuterEnd (inside c) m → Balanced n (inside c) .starter .json s m
  | .empty _ _ _ _ _ _ h0 h1 h2, hm, ht => surroundMap h0 (weaken (R:=.fresh) (S:=.any) (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1)) h2 ht
  | .nonempty _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, ht => surroundMap h0 (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h1) (tFlowMapEntriesTape (inside_inFlowCtx _) h2 (by safe_boundary) (litStop_of_lit h3 (by simp)))) h3 ht

lemma tFlowMapEntriesTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowMapEntries n c s m ev → SafeEnd m → EStop m → Balanced n true .fresh .any s m
  | .single _ _ _ _ _ _ h0 h1, hm, hf => weaken (R:=.fresh) (S:=.any) (seq (tFlowMapEntryTape hctx h0 (by safe_boundary) ⟨_,h1,hf⟩) (optSep (P:=.node) (fun h => oneSep (.sep h)) h1))
  | .consMore _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => seq (tFlowMapEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (oneComma (.comma h2)) (seq (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h3) (tFlowMapEntriesTape hctx h4 (by safe_boundary) hf))))
  | .consEnd _ _ _ _ _ _ _ _ h0 h1 h2 h3, hm, hf => weaken (R:=.fresh) (S:=.any) (seq (tFlowMapEntryTape hctx h0 (safeOptSep h1 (safeComma h2)) ⟨_,h1,litStop_of_lit h2 (by simp)⟩) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (oneComma (.comma h2)) (optSep (P:=.fresh) (fun h => oneSep (.sep h)) h3))))

lemma tFlowMapEntryTape {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hctx : inside c = true) : TFlowMapEntry n c s m ev → SafeEnd m → EFollow n c m → Balanced n true .fresh .node s m
  | .explicitValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inr ⟨_,h5,h6⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h3) (seq (weaken (R:=.node) (S:=.mid) (oneColon (.colon h4 (Or.inr (colon_follow_at h4 (Or.inr ⟨_,h5,h6⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h5)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))))
  | .explicitEmpty _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun _ => key_fstop h3 h4 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h3) (weaken (R:=.node) (S:=.mid) (oneColon (.colon h4 (Or.inr (colon_follow_at h4 (Or.inl ⟨rfl,rfl⟩) hf)))))))))
  | .explicitKeyOnly _ _ _ _ _ _ _ h0 h1 h2, hm, hf => seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))
  | .implicitValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2)) (fun _ => key_fstop h1 h2 (Or.inr ⟨_,h3,h4⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (seq (weaken (R:=.node) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h3)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))
  | .implicitEmpty _ _ _ _ _ _ _ h0 h1 h2, hm, hf => weaken (R:=.fresh) (S:=.node) (seq (weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (safeOptSep h1 (safeColon h2)) (fun _ => key_fstop h1 h2 (Or.inl ⟨rfl,rfl⟩) hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.node) (fun h => oneSep (.sep h)) h1) (weaken (R:=.node) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf)))))))
  | .jsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => seq (weaken (R:=.fresh) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h0 (safeOptSep h1 (safeColon h2)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (.sep h)) h1) (seq (oneGluedColon (.gluedColon h2)) (seq (optSep (P:=.mid) (fun h => oneSep (.sep h)) h3) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))
  | .explicitJsonKeyAdjacentValue _ _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4 h5 h6, hm, hf => seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.json) (flowcast hctx (tCFlowJsonNodeTape h2 (safeOptSep h3 (safeColon h4)) (fun hf0 => by rw [hctx] at hf0; cases hf0)))) (seq (optSep (P:=.json) (fun h => oneSep (.sep h)) h3) (seq (oneGluedColon (.gluedColon h4)) (seq (optSep (P:=.mid) (fun h => oneSep (.sep h)) h5) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h6 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))))
  | .bareKey _ _ _ _ _ h0, hm, hf => weaken (R:=.fresh) (S:=.node) (flowcast hctx (tFlowNodeTape h0 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))
  | .emptyKeyValue _ _ _ _ _ _ _ h0 h1 h2, hm, hf => seq (weaken (R:=.fresh) (S:=.mid) (oneColon (.colon h0 (Or.inr (colon_follow_at h0 (Or.inr ⟨_,h1,h2⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h2 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))
  | .emptyKeyEmpty _ _ _ _ h0, hm, hf => weaken (R:=.fresh) (S:=.node) (weaken (R:=.fresh) (S:=.mid) (oneColon (.colon h0 (Or.inr (colon_follow_at h0 (Or.inl ⟨rfl,rfl⟩) hf)))))
  | .explicitEmptyNodes _ _ _ _ _ h0 h1, hm, hf => weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (oneSep (P:=.mid) (.sep h1)))
  | .explicitEmptyKeyValue _ _ _ _ _ _ _ _ _ h0 h1 h2 h3 h4, hm, hf => seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (seq (weaken (R:=.mid) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inr ⟨_,h3,h4⟩) hf))))) (seq (oneSep (P:=.mid) (.sep h3)) (weaken (R:=.mid) (S:=.node) (flowcast hctx (tFlowNodeTape h4 (by safe_boundary) (fun _ => efollow_fstop hf) (fun hf0 => by rw [hctx] at hf0; cases hf0)))))))
  | .explicitEmptyKeyEmpty _ _ _ _ _ _ h0 h1 h2, hm, hf => weaken (R:=.fresh) (S:=.node) (seq (oneQuestion (.question h0 (Or.inr (question_separation h0 h1)))) (seq (oneSep (P:=.mid) (.sep h1)) (weaken (R:=.mid) (S:=.mid) (oneColon (.colon h2 (Or.inr (colon_follow_at h2 (Or.inl ⟨rfl,rfl⟩) hf)))))))

end
end L4YAML.Tests.Guards.GrammarLayoutRole
