module
public import L4YAML.Proofs.GrammarEquivalence.GrammarSourceTapeSpan
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedCut
public import L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree

@[expose] public section

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)
open L4YAML.Tests.Guards.FlowPlainExactMarker
namespace L4YAML.Tests.Guards.GrammarDocumentWindow

/-- Actual source document body with its exact forbidden-free certificate.
The stream's optional leading mark has already been excluded. -/
structure DocumentWindow (i : String) (b e : SurfPos) : Prop where
  baseSuffix : b.chars <:+ (behindMark i.toList).chars
  body : ∃ ev, TLBareDocument b e ev

lemma behindMark_suffix (cs : List Char) : (behindMark cs).chars <:+ cs := by
  cases cs with
  | nil => exact List.suffix_refl _
  | cons c cs => by_cases h : c='\uFEFF'
                 · subst c; exact List.suffix_cons _ _
                 · simpa [behindMark,h] using List.suffix_refl (c::cs)

lemma base_lt_on_bom {i : String} {b e : SurfPos}
    (h : DocumentWindow i b e) (hb : i.toList.head?=some '\uFEFF') :
    b.chars.length < i.toList.length := by
  obtain ⟨cs,hcs⟩ : ∃ cs, i.toList='\uFEFF'::cs := by
    cases hh : i.toList with
    | nil => simp [hh] at hb
    | cons c cs => simp [hh] at hb; subst c; exact ⟨cs,rfl⟩
  have hlen := h.baseSuffix.length_le
  rw [hcs] at hlen ⊢
  simp [behindMark] at hlen ⊢
  omega

/-- A reached strict interior cursor belongs to the same original
forbidden-free body. We use the real scanner/source correspondence for
line-start recognition, not an assumed native scalar outcome. -/
lemma native_inside_free {i : String} {b e q f : SurfPos} {p : ScannerState}
    (h : DocumentWindow i b e) (hp : p.input=i) (hc : ScannerSurfCorr p q)
    (hq : q.chars.length < b.chars.length)
    (hf : f.chars.length < q.chars.length) (he : e.chars.length ≤ f.chars.length) :
    SForbiddenFree q f := by
  have hfree : SForbiddenFree b e := by
    obtain ⟨_,hdoc⟩ := h.body
    cases hdoc
    assumption
  have hbS := h.baseSuffix.trans (behindMark_suffix i.toList)
  have hbS₂ := hbS
  obtain ⟨pre,hpre⟩ := hbS₂
  obtain ⟨consumed,hconsumed,_⟩ := hc.input_prefix
  have hqS : q.chars <:+ i.toList := by exact ⟨consumed,by rw [←hp,hconsumed]⟩
  obtain ⟨mid,hm⟩ := List.suffix_of_suffix_length_le hqS hbS (by omega)
  have hmid : mid ≠ [] := by intro he; simp [he] at hm; simp [hm] at hq
  have hsplit : consumed=pre++mid := by
    apply List.append_cancel_right (bs:=q.chars)
    rw [←hconsumed,hp,←hpre,←hm,List.append_assoc]
  have hmark : ExactMarkerFree q := by
    intro hz
    have hk := (hc.line_col consumed hconsumed).2.2.1 (by rw [←hc.col_eq]; exact hz)
    have hline : SLineStart b mid := by
      rcases hk with hnil | hbom | ⟨c,hc',hbr⟩
      · rw [hsplit] at hnil
        simp at hnil
        exact (hmid hnil.2).elim
      · have hinput : i.toList='\uFEFF'::q.chars := by rw [←hp,hconsumed,hbom]; rfl
        have hblen := base_lt_on_bom h (by simp [hinput])
        simp [hinput] at hblen
        omega
      · refine .inr ⟨c,?_,hbr⟩
        rw [hsplit,List.getLast?_append] at hc'
        cases hm : mid.getLast? with
        | none => exact (hmid (List.getLast?_eq_none_iff.mp hm)).elim
        | some d => simpa [hm] using hc'
    exact hfree mid q.chars hm.symm (by rw [←hm]; simp only [List.length_append]; omega) hline
  exact L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree.shorten
    (hfree.restrict hm.symm hmark) he

end L4YAML.Tests.Guards.GrammarDocumentWindow
