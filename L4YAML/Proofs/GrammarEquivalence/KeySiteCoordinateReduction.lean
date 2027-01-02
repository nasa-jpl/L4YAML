module
public import L4YAML.Proofs.GrammarEquivalence.TokenLines
public import L4YAML.Proofs.GrammarEquivalence.ParserFloor
public import L4YAML.Proofs.GrammarEquivalence.TrailingFrontier

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.EntrySiteClosure
namespace L4YAML.Tests.Guards.KeySiteCoordinateReduction

lemma ordered_get {ts : Array PT} (h : OrderedLines ts) {i j : Nat}
    (hi : i < ts.size) (hj : j < ts.size) (hle : i ≤ j) :
    ts[i].pos.line ≤ ts[j].pos.line :=
  h i j hle _ _ (by simp [lineAt,Array.getElem?_eq_getElem hi])
    (by simp [lineAt,Array.getElem?_eq_getElem hj])

lemma peekPos_eq {p : ParseState} (h : p.pos < p.tokens.size) :
    p.peekPos?.getD {offset:=0,line:=0,col:=0} = p.tokens[p.pos].pos := by
  simp [ParseState.peekPos?,h,getElem!_pos]

/-- A successfully parsed block key followed by its value has immutable
token storage, forward cursor progress, and depth zero at the value. -/
lemma key_span {ts : Array PT} {p q : ParseState} {fuel : Nat} {key : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .key)
    (hz : flowNesting ts p.pos = 0)
    (h : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q)) :
    q.tokens = ts ∧ p.pos < q.pos ∧ flowNesting ts q.pos = 0 := by
  have hspan : Span p p.advance := Span.advance_neutral hp rfl
  have hs : Span p q := by
    split at h
    · exact Span.trans hspan (parseNode_floor _ _ _ _ h)
    · cases h; exact hspan
  exact ⟨hs.1.trans ht,by
    have hpos := hs.2.1
    have hi : p.advance.pos ≤ q.pos := by
      split at h
      · exact (parseNode_floor _ _ _ _ h).2.1
      · cases h; exact Nat.le_refl _
    change p.pos+1 ≤ q.pos at hi
    omega,by rwa [←ht,hs.2.2.1,ht]⟩

/-- If a block opener after a parsed key's value is on the key line,
the key, its value colon and the opener are all on that same line.
Conversely, a property on a different line from the value is strictly
later, never earlier. This is a proof over exact filtered scanner tokens. -/
lemma key_value_line_order {input : String} {ts : Array PT} {p q : ParseState}
    {fuel : Nat} {key : YamlValue}
    (hs : scanFiltered input = .ok ts) (ht : p.tokens = ts)
    (hp : p.peek? = some .key) (hz : flowNesting ts p.pos = 0)
    (h : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q))
    (hv : q.peek? = some .value) :
    (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line ≤ valueLine q.advance ∧
    (∀ i, q.advance.pos ≤ i → i < q.advance.tokens.size →
      valueLine q.advance ≤ q.advance.tokens[i]!.pos.line) := by
  obtain ⟨hqt,hpq,_⟩ := key_span ht hp hz h
  have hpi := pos_lt_of_peek hp
  have hqi := pos_lt_of_peek hv
  have hpi' : p.pos < ts.size := by rwa [←ht]
  have hqi' : q.pos < ts.size := by rwa [←hqt]
  have hvl : valueLine q.advance = ts[q.pos].pos.line := by
    unfold valueLine
    simp only [ParseState.advance,Nat.zero_lt_succ,↓reduceIte,Nat.add_sub_cancel]
    rw [hqt,getElem!_pos ts _ hqi']
  have hkl : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).line = ts[p.pos].pos.line := by
    rw [peekPos_eq hpi]; simpa [ht]
  have ho := ordered_filtered hs
  refine ⟨by rw [hkl,hvl]; exact ordered_get ho hpi' hqi' (by omega),?_⟩
  intro i hlo hhi
  have hb : i < ts.size := by simpa [ParseState.advance,hqt] using hhi
  rw [hvl]
  change ts[q.pos].pos.line ≤ q.tokens[i]!.pos.line
  rw [hqt,getElem!_pos ts i hb]
  exact ordered_get ho hqi' hb (by change q.pos+1 ≤ i at hlo; omega)






end L4YAML.Tests.Guards.KeySiteCoordinateReduction
