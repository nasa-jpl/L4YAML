module
public import L4YAML.Proofs.GrammarEquivalence.PositionalStepAssembly
public import L4YAML.Proofs.GrammarEquivalence.FlowMarkerGate
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryMeasure

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCorrectness
open L4YAML.Tests.Guards.GrammarSuccessfulRecipe L4YAML.Tests.Guards.GrammarAcceptancePlan
open L4YAML.Tests.Guards.GrammarNativeLanding L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarDocumentWindow L4YAML.Tests.Guards.FlowPlainExactMarker
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.StreamMarker

def Origin (i : String) (s : ScannerState) (l : Nat) :=
  ∃ p q, ScannerSurfCorr p q ∧ p.input=i ∧ atDocumentStart p=true ∧ p.line=l ∧
    (skipSep (surf i s)).chars.length<q.chars.length

lemma origin {i : String} {s : ScannerState} (path : ScanPrefix i s)
    {l : Nat} (h : s.docStartLine=some l) : Origin i s l := by
  induction path with
  | seed =>
    unfold scanSeed at h
    split at h
    · simp only [ScannerState.consumeBOM,ScannerState.advance] at h
      repeat' split at h
      all_goals contradiction
    · contradiction
  | @step s t path hs ih =>
    obtain ⟨p,c,hp⟩ := successful_preprocess hs
    have hpre := L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine _ _ _ hp
    have had : (adOf p).docStartLine=s.docStartLine := by unfold adOf; split <;> exact hpre
    have hlt := (native_success_advance path hs).2
    have keep (he : t.docStartLine=s.docStartLine) : Origin i t l := by
      obtain ⟨u,q,hu,hi,hm,hl,hh⟩ := ih (he.symm.trans h)
      exact ⟨u,q,hu,hi,hm,hl,Nat.lt_trans hlt hh⟩
    cases recipe_of_success hs with
    | structural hp' _ hd =>
      rw [hp] at hp'; cases hp'
      rcases structural_elim hd with ⟨hf,hat,rfl⟩|he|he
      · obtain ⟨a,ha⟩ := corr_of_prefix path
        obtain ⟨q,hq,he⟩ := land_skip ha hp
        have hin := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
        refine ⟨p,q,hq,hin,hat,?_,?_⟩
        · rw [L4YAML.Proofs.StreamAccum.scanDocumentStart_docStartLine,
            docStart_line hq hat (L4YAML.Proofs.StreamAccum.preprocess_nic_false_of_noflow _ _ _ hp hf)] at h
          exact Option.some.inj h
        · rw [surf_of_corr (prefix_input path) ha,he] at hlt
          exact Nat.lt_of_lt_of_le hlt (skip_suffix false q.chars q.col).length_le
      · exact keep ((scanDocumentEnd_preserves_docStartLine _ _ he).trans hpre)
      · exact keep ((scanDirective_preserves_docStartLine _ _ he).trans hpre)
    | flow hp' _ _ _ hd =>
      rw [hp] at hp'; cases hp'
      exact keep ((FlowMarkerGate.dispatchFlow_docStart hd).trans had)
    | indicator hp' _ _ _ _ hd =>
      rw [hp] at hp'; cases hp'
      apply keep; apply Eq.trans _ had
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hd with ⟨_,hh⟩|⟨_,hh⟩|⟨_,hh⟩
      · exact scanBlockEntry_preserves_docStartLine _ _ hh
      · exact scanKey_preserves_docStartLine _ _ hh
      · exact scanValue_preserves_docStartLine _ _ hh
    | content hp' _ _ _ _ _ _ hd =>
      rw [hp] at hp'; cases hp'
      exact keep ((dispatchContent_preserves_docStartLine _ _ _ hd).trans had)

def Base (b : SurfPos) := b.chars.head?=some '-' → b.col=0

def Within (b q : SurfPos) :=
  q.col+q.chars.length < b.chars.length ∨ (q.col+q.chars.length=b.chars.length ∧ Base b)

lemma same {p t : ScannerState} {a q : SurfPos} (ha : ScannerSurfCorr p a)
    (hc : ScannerSurfCorr t q) (hi : p.input=t.input) (hm : atDocumentStart p=true)
    (hl : p.line=t.line) (hlt : q.chars.length<a.chars.length) : a.chars.length≤q.col+q.chars.length := by
  obtain ⟨pre,hpre,_⟩ := ha.input_prefix
  obtain ⟨post,hpost,_⟩ := hc.input_prefix
  have hs : q.chars <:+ a.chars := List.suffix_of_suffix_length_le
    (show q.chars <:+ p.input.toList from ⟨post,by rw [hi,hpost]⟩) ⟨pre,hpre.symm⟩ (by omega)
  obtain ⟨mid,hmid⟩ := hs
  have he : post=pre++mid := by
    apply List.append_cancel_right (bs:=q.chars)
    rw [←hpost,←hi,hpre,List.append_assoc,hmid]
  have hlen := congrArg List.length hmid
  simp only [List.length_append] at hlen
  have hn : mid≠[] := by intro hh; simp [hh] at hlen; omega
  obtain ⟨_,ha',_⟩ := atDocumentStart_chars p a ha hm
  have hd : mid.head?=some '-' := by
    have hx := congrArg List.head? hmid
    rw [ha'] at hx
    cases mid <;> simp_all
  obtain ⟨hp,_,_⟩ := (ha.line_col pre hpre).2.2.2
  obtain ⟨ht,_,htc⟩ := (hc.line_col post hpost).2.2.2
  rw [he] at htc ht
  have hnb : ∀ ch ∈ mid, (ch == '\n' || ch == '\r')=false := by
    intro ch hch
    apply Classical.byContradiction; intro hb
    have := lineBreaks_lt_of_break pre mid ⟨ch,hch,by simp at hb; unfold isLineBreakProp isLineFeedProp isCarriageReturnProp; by_cases h : ch='\n' <;> simp [h,hb]⟩ (by simp [hd])
    omega
  rw [hc.col_eq]
  rcases htc with h|⟨hh,_,hh'⟩
  · rw [colOf_append _ _ hnb] at h; omega
  · have hp : pre≠[] := by intro h; simp [h,hd] at hh
    rw [List.length_append] at hh'; have := List.length_pos_iff.mpr hp; omega

lemma off {i : String} {s p : ScannerState} {b e q : SurfPos} {c : Char}
    (path : ScanPrefix i s) (doc : DocumentWindow i b e)
    (hp : scanNextToken_preprocess s=.ok (some (p,c))) (hc : ScannerSurfCorr p q)
    (hq : q=skipSep (surf i s)) (hs : Within b q) (hend : e.chars.length≤q.chars.length) :
    p.markerOnLine=false := by
  cases h : p.markerOnLine
  · rfl
  exfalso
  simp only [ScannerState.markerOnLine,beq_iff_eq,L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine _ _ _ hp] at h
  obtain ⟨u,a,ha,hi,hm,hl,hlt⟩ := origin path h
  rw [←hq] at hlt
  have hin := (L4YAML.Proofs.TabIndentBridge.preprocess_input hp).trans (prefix_input path)
  have hw := same ha hc (hi.trans hin.symm) hm hl hlt
  have hnb : atDocumentBoundary u=true := by simp [atDocumentBoundary,hm]
  by_cases hlt' : a.chars.length<b.chars.length
  · have he := boundary_false ha (forbidden_head (native_inside_free doc hi ha hlt' hlt hend) hlt)
    simp [hnb] at he
  rcases hs with h|⟨h,hb⟩
  · omega
  have hsa : a.chars <:+ i.toList := by obtain ⟨xs,hx,_⟩ := ha.input_prefix; exact ⟨xs,by rw [←hi,hx]⟩
  have hsb := doc.baseSuffix.trans (behindMark_suffix _)
  have hab : a.chars=b.chars := by
    obtain ⟨xs,hx⟩ := List.suffix_of_suffix_length_le hsa hsb (by omega)
    have hlen := congrArg List.length hx
    rw [List.length_append] at hlen
    have hnil : xs=[] := List.length_eq_zero_iff.mp (by omega)
    simpa [hnil] using hx
  have hfree : SForbiddenFree b e := by obtain ⟨_,hd⟩ := doc.body; cases hd; assumption
  have he := forbidden_head hfree (by rw [hab] at hlt; omega) (hb (by rw [←hab]; obtain ⟨_,hx,_⟩ := atDocumentStart_chars u a ha hm; rw [hx]; rfl))
  have hh := boundary_false ha (fun _ => by rw [hab]; exact he)
  simp [hnb] at hh

end L4YAML.Tests.Guards.StreamMarker
