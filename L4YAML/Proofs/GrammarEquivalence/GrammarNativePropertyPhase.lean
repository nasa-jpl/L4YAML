module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyFlowNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyRunReceipt
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalNativeFlow

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.PropsRunLineCoupling
open L4YAML.Tests.Guards.GrammarPropertyFlowPhase
open L4YAML.Tests.Guards.GrammarPropertyRunReceipt
open L4YAML.Tests.Guards.PositionalStepFacts
namespace L4YAML.Tests.Guards.GrammarNativePropertyPhase

def EmptyRun (s : ScannerState) : Prop :=
  ∃ v, LastReceipt s v ∧ v.val.isNodeProperty=false

/-- The actual nearest pair, not merely two bounded token labels. -/
def OneRun (s : ScannerState) (kind : YamlToken → Bool) : Prop :=
  ∃ v u j k, LastReceipt s v ∧ kind v.val=true ∧
    penultRealToken? s.tokens=some u ∧ u.val.isNodeProperty=false ∧
    s.tokens[j]?=some v ∧ prevRealIdx? s.tokens s.tokens.size=some j ∧
    s.tokens[k]?=some u ∧ prevRealIdx? s.tokens j=some k

def Rel (s : ScannerState) : Phase → Prop
  | .empty => EmptyRun s
  | .anchor => OneRun s YamlToken.isAnchorProperty
  | .tag => OneRun s YamlToken.isTagProperty
  | .both => True

lemma push_empty {p t : ScannerState} {v : PT}
    (ht : t.tokens=p.tokens.push v) (hn : v.val≠.placeholder) (hb : v.val.isNodeProperty=false) :
    Rel t .empty := by
  exact ⟨v,⟨by rw [ht]; exact lastRealToken_push hn,hn⟩,hb⟩

lemma push_one {p t : ScannerState} {v : PT} {kind : YamlToken → Bool}
    (h : Rel p .empty) (ht : t.tokens=p.tokens.push v) (hn : v.val≠.placeholder)
    (hk : kind v.val=true) : OneRun t kind := by
  obtain ⟨u,hu,hb⟩ := h
  obtain ⟨k,hk',hprev⟩ := hu.index
  have hkl : k<p.tokens.size := (Array.getElem?_eq_some_iff.mp hk').1
  refine ⟨v,u,p.tokens.size,k,⟨by rw [ht]; exact lastRealToken_push hn,hn⟩,hk,?_,hb,?_,?_,?_,?_⟩
  · rw [ht,penultRealToken_push hn]; exact hu.1
  · simp [ht,Array.getElem?_push]
  · rw [ht,Array.size_push,prevRealIdx?_push_top hn]
  · rw [ht,Array.getElem?_push]
    simp [hkl,show k≠p.tokens.size by omega, (Array.getElem?_eq_some_iff.mp hk').2]
  · rw [ht,prevRealIdx?_push _ (Nat.le_refl _),hprev]

lemma push_anchor {p t : ScannerState} {ph : Phase} {v : PT}
    (ht : t.tokens=p.tokens.push v) (hv : v.val.isAnchorProperty=true)
    (hn : v.val≠.placeholder) (hph : ph=.empty ∨ ph=.tag) (hr : Rel p ph) : Rel t (addAnchor ph) := by
  rcases hph with rfl|rfl
  · exact push_one hr ht hn hv
  · trivial

lemma push_tag {p t : ScannerState} {ph : Phase} {v : PT}
    (ht : t.tokens=p.tokens.push v) (hv : v.val.isTagProperty=true)
    (hn : v.val≠.placeholder) (hph : ph=.empty ∨ ph=.anchor) (hr : Rel p ph) : Rel t (addTag ph) := by
  rcases hph with rfl|rfl
  · exact push_one hr ht hn hv
  · trivial

lemma prev_two_ph {ts : Array PT} {v : PT} (h : v.val=.placeholder) :
    prevRealIdx? ((ts.push v).push v) ((ts.push v).push v).size = prevRealIdx? ts ts.size := by
  rw [prevRealIdx?_push_placeholder_top h,prevRealIdx?_push_placeholder_top h]

lemma prepared_one {s p : ScannerState} {c : Char} {kind : YamlToken → Bool}
    (hf : s.inFlow=true) (hr : LastTokenReal s.tokens)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (h : OneRun s kind) :
    OneRun p kind := by
  obtain ⟨v,u,j,k,hv,hkind,hpen,hu,hj,hprev,hk,hpred⟩ := h
  have hjs : j<s.tokens.size := (Array.getElem?_eq_some_iff.mp hj).1
  have hks : k<s.tokens.size := (Array.getElem?_eq_some_iff.mp hk).1
  rcases preprocess_tokens_of_inFlow hf hp with ht|⟨x,hx,ht⟩
  · exact ⟨v,u,j,k,⟨by rw [ht]; exact hv.1,hv.2⟩,hkind,by rwa [ht],hu,
      by rwa [ht],by rwa [ht],by rwa [ht],by rwa [ht]⟩
  · refine ⟨v,u,j,k,⟨by rw [ht,lastRealToken_push_two_ph_of_real hx hx hr]; exact hv.1,hv.2⟩,
      hkind,by rw [ht,penultRealToken_push_two_ph_of_real hx hx hr]; exact hpen,hu,?_,?_,?_,?_⟩
    · rw [ht,Array.getElem?_push,Array.getElem?_push]; simp_all [Array.size_push,show j≠s.tokens.size by omega,show j≠s.tokens.size+1 by omega]
    · rw [ht,prev_two_ph hx,hprev]
    · rw [ht,Array.getElem?_push,Array.getElem?_push]; simp_all [Array.size_push,show k≠s.tokens.size by omega,show k≠s.tokens.size+1 by omega]
    · rw [ht,prevRealIdx?_push _ (by simp [Array.size_push];omega),prevRealIdx?_push _ (by omega),hpred]

lemma prepared {s p : ScannerState} {c : Char} {ph : Phase}
    (hf : s.inFlow=true) (hr : LastTokenReal s.tokens)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (h : Rel s ph) :
    Rel p ph := by
  cases ph with
  | empty =>
    obtain ⟨v,hv,hb⟩ := h
    rcases preprocess_tokens_of_inFlow hf hp with ht|⟨x,hx,ht⟩
    · exact ⟨v,⟨by rw [ht]; exact hv.1,hv.2⟩,hb⟩
    · exact ⟨v,⟨by rw [ht,lastRealToken_push_two_ph_of_real hx hx hr]; exact hv.1,hv.2⟩,hb⟩
  | anchor => exact prepared_one hf hr hp h
  | tag => exact prepared_one hf hr hp h
  | both => trivial

lemma one_no_other {s : ScannerState} {kind other : YamlToken → Bool} (h : OneRun s kind)
    (hexcl : ∀ v, kind v=true → other v=false)
    (hnprop : ∀ v, v.isNodeProperty=false → other v=false) :
    (trailingPropertyRun s.tokens).any other=false ∧
    (trailingPropertyRunOnLine s.tokens s.line).any other=false ∧ propertyRunFull s=false := by
  obtain ⟨v,u,j,k,hv,hkind,hpen,hu,hj,hprev,hk,hpred⟩ := h
  have hother := hexcl _ hkind
  have hotheru := hnprop _ hu
  have hl := last_value_position s.tokens
  rw [hv.1] at hl
  have hpl := penult_value_position s.tokens
  rw [hpen] at hpl
  refine ⟨?_,?_,full_guard_clear hj hprev (.inr ⟨k,u,hpred,hk,.inl hu⟩)⟩
  · simp [trailingPropertyRun,hl,hpl,hu,hother]
  · simp [trailingPropertyRunOnLine,hv.1,hpen,hu,hother]
    intro x _ _ hx; subst x; exact hother

lemma anchor_ready {s : ScannerState} {ph : Phase} (h : Rel s ph)
    (hp : ph=.empty ∨ ph=.tag) : propertyRunHasAnchor s=false ∧ propertyRunFull s=false := by
  rcases hp with rfl|rfl
  · obtain ⟨v,hv,hn⟩ := h
    have hr := no_active_property hv (.inl hn)
    exact ⟨hr.1,hr.2.2.1⟩
  · have hr := one_no_other (other:=YamlToken.isAnchorProperty) h
      (by intro v; cases v <;> simp [YamlToken.isAnchorProperty,YamlToken.isTagProperty])
      (by intro v; cases v <;> simp [YamlToken.isAnchorProperty,YamlToken.isNodeProperty])
    exact ⟨by simp [propertyRunHasAnchor,hr.1,hr.2.1],hr.2.2⟩

lemma tag_ready {s : ScannerState} {ph : Phase} (h : Rel s ph)
    (hp : ph=.empty ∨ ph=.anchor) : propertyRunHasTag s=false ∧ propertyRunFull s=false := by
  rcases hp with rfl|rfl
  · obtain ⟨v,hv,hn⟩ := h
    have hr := no_active_property hv (.inl hn)
    exact ⟨hr.2.1,hr.2.2.1⟩
  · have hr := one_no_other (other:=YamlToken.isTagProperty) h
      (by intro v; cases v <;> simp [YamlToken.isAnchorProperty,YamlToken.isTagProperty])
      (by intro v; cases v <;> simp [YamlToken.isTagProperty,YamlToken.isNodeProperty])
    exact ⟨by simp [propertyRunHasTag,hr.1,hr.2.1],hr.2.2⟩

lemma alias_ready {s : ScannerState} (h : Rel s .empty) : lastTokenIsNodeProperty s=false := by
  obtain ⟨v,hv,hn⟩ := h
  exact (no_active_property hv (.inl hn)).2.2.2

end L4YAML.Tests.Guards.GrammarNativePropertyPhase
