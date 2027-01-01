module
public import L4YAML.Proofs.GrammarEquivalence.RootBoundaryGuards
public import L4YAML.Proofs.GrammarEquivalence.UniversalShape27
public import L4YAML.Proofs.GrammarEquivalence.FuelClosure

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape
open L4YAML.Proofs.Serialization.ScannerShape
open L4YAML.Tests.Guards.DocumentProgress
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.SecondPropertyClosure
open L4YAML.Tests.Guards.NarrowFrontier
open L4YAML.Tests.Guards.IffGapCensus
namespace L4YAML.Tests.Guards.BoundaryOnlyFrontier

/-- A document starts either after an actual stream/suffix marker,
or at the next explicit document's own boundary. -/
def RootHead (ts : TrailingFrontier.Toks) (i : Nat) : Prop :=
  (0 < i ∧ (tok ts (i-1) = some .streamStart ∨ tok ts (i-1) = some .documentEnd)) ∨
    isBoundary (tok ts i) = true

/-- Isolated last premise, before stream-iteration induction:
successful parses from document heads terminate on a boundary.
No assumption is made about other parser entry points. -/
def RootDocumentEnds (ts : TrailingFrontier.Toks) : Prop :=
  ∀ p q : ParseState, ∀ d : YamlDocument, p.tokens = ts → p.pos ≤ ts.size → RootHead ts p.pos →
    parseDocument p = .ok (d,q) → isBoundary (tok ts q.pos) = true

lemma boundary_from_root {input : String} {ts : TrailingFrontier.Toks} (hs : scanFiltered input = .ok ts)
    (hroot : RootDocumentEnds ts) : AfterDocumentBoundary ts := by
  intro track p docs hr
  have h : ∀ {p docs st}, StreamReach ts track p docs st →
      st = .afterDocument → isBoundary (tok ts p.pos) = true := by
    intro p docs st hr
    induction hr with
    | seed hex => intro he; cases he
    | suffix hp hpk ih => intro he; cases he
    | doc hp hpk hse hde hv hdoc hprog ih =>
      rename_i a b ds st t d
      intro hs'
      have hh : RootHead ts a.pos := by
        by_cases hst : st = .afterDocument
        · exact .inr (ih hst)
        · exact .inl ⟨(reach_boundary hs hp).1,(reach_boundary hs hp).2 hst⟩
      have hboundary := hroot a b d (shape_reach hs hp).1 (shape_reach hs hp).2.1 hh hdoc
      rcases tryConsume_eq (Reset b) .documentEnd _ _ rfl with
        ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
      · change ((Reset b).tryConsume .documentEnd).1 = false at h1
        change ((Reset b).tryConsume .documentEnd).2 = Reset b at h2
        rw [h2]
        exact hboundary
      · change ((Reset b).tryConsume .documentEnd).1 = true at h1
        rw [h1] at hs'
        cases hs'
  exact h hr rfl

/-- A node is at the document root after a start marker or the initial/suffix
head, or is an empty root at its own boundary. -/
def RootNodeHead (ts : TrailingFrontier.Toks) (i : Nat) : Prop :=
  RootHead ts i ∨ (0 < i ∧ tok ts (i-1) = some .documentStart)

def RootNodeEnds (ts : TrailingFrontier.Toks) : Prop :=
  ∀ p q : ParseState, ∀ v : YamlValue,
    p.tokens = ts → RootNodeHead ts p.pos →
    parseNode p (4*ts.size+4) = .ok (v,q) → isBoundary (tok ts q.pos) = true

lemma root_doc_from_node {input : String} {ts : TrailingFrontier.Toks}
    (hs : scanFiltered input = .ok ts) (hn : RootNodeEnds ts) : RootDocumentEnds ts := by
  intro p q d ht hb hh hd
  unfold parseDocument at hd
  simp only [bind,Except.bind] at hd
  split at hd
  · contradiction
  · rename_i r hp
    obtain ⟨ds,p1⟩ := r
    dsimp only at hd
    obtain ⟨ht1,k,hd1,_,hds,_⟩ := prepare_sh hp ht hb (scanFiltered_DirectivesClosed input ts hs)
    have hhead : RootNodeHead ts p1.pos := by
      rcases hds with ⟨hmark,hpos,_⟩ | ⟨_,hpos,hzero⟩
      · exact .inr ⟨by omega,by rw [hpos, Nat.add_sub_cancel]; exact hmark⟩
      · rw [hpos,←hzero]
        exact .inl hh
    have hpk : p1.peek? = tok ts p1.pos := peek_tok ht1
    split at hd
    · rename_i h
      rw [hpk] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj hd)
      rw [h]; rfl
    · rename_i h
      rw [hpk] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj hd)
      rw [h]; rfl
    · rename_i h
      rw [hpk] at h
      obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj hd)
      rw [h]; rfl
    · split at hd
      · contradiction
      · rename_i r2 hnode
        obtain ⟨v,p2⟩ := r2
        obtain ⟨_,rfl⟩ := Prod.mk.inj (Except.ok.inj hd)
        rw [ht1] at hnode
        exact hn p1 p2 v ht1 hhead hnode

/-- The remaining two parser-shape census leaves depend on document
termination alone: no unresolved property, owner, flow or fuel premise. -/
lemma last_two_from_root
    (hroot : ∀ input ts, scanFiltered input = .ok ts → RootDocumentEnds ts) :
    ShapeAt 30 ∧ ShapeAt 36 :=
  paired_shape_from_property_boundary (fun _ _ hs => property_sites_universal hs)
    (fun i t hs => boundary_from_root hs (hroot i t hs))

lemma last_two_from_node
    (hroot : ∀ input ts, scanFiltered input = .ok ts → RootNodeEnds ts) :
    ShapeAt 30 ∧ ShapeAt 36 :=
  last_two_from_root (fun i t hs => root_doc_from_node hs (hroot i t hs))

end L4YAML.Tests.Guards.BoundaryOnlyFrontier
