module
public import L4YAML.Proofs.GrammarEquivalence.RootHeadDepth

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowReplay
open L4YAML.Proofs.DirectiveRuns
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.RootAtomProducer
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.FlowPropertyTransport
namespace L4YAML.Tests.Guards.RawAliasOrigin

def isAlias : YamlToken → Bool
  | .alias _ => true
  | _ => false

lemma new_alias_producer {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (step : scanNextToken s = .ok (some q))
    {j : Nat} (hlo : p.tokens.size ≤ j) (hj : j < q.tokens.size)
    (hv : isAlias q.tokens[j].val = true) :
    scanNextToken_dispatchContent (adOf p) '*' = .ok q ∧ c = '*' ∧
      j+1 = q.tokens.size := by
  have ha : q.tokens[j].val.completesFlowValue = true := by
    cases ht : q.tokens[j].val <;> simp_all [isAlias,YamlToken.completesFlowValue]
  have hlast := new_atom_last hpre step hlo hj ha
  obtain ⟨p',c',he,harms⟩ := step_arms step
  rw [hpre] at he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj he))
  have hadt : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hlo' : (adOf p).tokens.size ≤ j := by rwa [hadt]
  obtain ⟨n,hn⟩ : ∃ n, q.tokens[j].val = .alias n := by
    cases he : q.tokens[j].val <;> simp_all [isAlias]
  have hget : (vals q).getLast? = some (.alias n) := by
    unfold vals toks
    rw [List.getLast?_map,List.getLast?_eq_getElem?,Array.length_toList,show q.tokens.size-1=j by omega,
      Array.getElem?_toList,Array.getElem?_eq_getElem hj]
    simp [hn]
  rcases harms with hstr | hflow | hblock | ⟨_,hcontent⟩
  · rw [structural_no_atom hstr hlo hj] at ha; cases ha
  · obtain ⟨t,ht,hm⟩ := flow_push_mark hflow
    have htv : t = .alias n := by simpa [ht] using hget
    rw [htv] at hm
    simp [isBracket] at hm
  · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨_,he⟩ | ⟨_,he⟩ | ⟨_,he⟩
    · rw [blockEntry_no_atom he hlo' hj] at ha; cases ha
    · rw [key_no_atom he hlo' hj] at ha; cases ha
    · rw [value_no_atom he hlo' hj] at ha; cases ha
  · have hc := content_alias_char hcontent hget
    subst c
    exact ⟨hcontent,rfl,hlast⟩

def Produced (input : String) (end_ : ScannerState) (j : Nat) (v : PT) : Prop :=
  ∃ s p q, ScanPrefix input s ∧ scanNextToken s = .ok (some q) ∧
    scanNextToken_preprocess s = .ok (some (p,'*')) ∧
    scanNextToken_dispatchContent (adOf p) '*' = .ok q ∧ j+1 = q.tokens.size ∧
    q.tokens[j]? = some v ∧ Tail q end_

def Origins (input : String) (s : ScannerState) : Prop :=
  ∀ j v, s.tokens[j]? = some v → isAlias v.val = true → Produced input s j v

lemma origins_seed (input : String) : Origins input (scanSeed input) := by
  intro j v hv ht
  have he : (scanSeed input).tokens = ((ScannerState.mk' input).emit .streamStart).tokens := by
    unfold scanSeed; split
    · exact consumeBOM_preserves_tokens _
    · rfl
  rw [he] at hv
  have hj : j < ((ScannerState.mk' input).emit .streamStart).tokens.size := by
    by_cases h : j < ((ScannerState.mk' input).emit .streamStart).tokens.size; exact h
    rw [Array.getElem?_eq_none (by omega : ((ScannerState.mk' input).emit .streamStart).tokens.size ≤ j)] at hv
    cases hv
  have e : j = 0 := by simp [ScannerState.emit,ScannerState.mk'] at hj; omega
  subst j
  simp [ScannerState.emit,ScannerState.mk'] at hv
  subst v
  simp [isAlias] at ht

lemma origins_step {input : String} {s q : ScannerState} (path : ScanPrefix input s)
    (hs : Origins input s) (step : scanNextToken s = .ok (some q)) :
    Origins input q := by
  intro j v hv ht
  have hj : j < q.tokens.size := by
    by_cases h : j < q.tokens.size; exact h
    rw [Array.getElem?_eq_none (by omega : q.tokens.size ≤ j)] at hv
    cases hv
  obtain ⟨p,c,n,hpre,hP,hD⟩ := actual_halves path step
  by_cases hold : j < p.tokens.size
  · rcases hD.old j hold with he | ⟨hp,u,he,hu⟩
    · have hprev : p.tokens[j]? = some v := he.symm.trans hv
      by_cases hjold : j < s.tokens.size
      · have hvold := (hP.old j hjold).symm.trans hprev
        obtain ⟨s0,p0,q0,hr,hstep,hprep,hvscan,hend,hv0,htail⟩ := hs j v hvold ht
        exact ⟨s0,p0,q0,hr,hstep,hprep,hvscan,hend,hv0,.step htail step⟩
      · obtain ⟨t,hget,hval,_⟩ := hP.mid (by omega) hold
        have hve := Option.some.inj (hget.symm.trans hprev)
        rw [←hve] at ht
        rcases hval with he | he <;> rw [he] at ht <;> simp [isAlias] at ht
    · have eq := Option.some.inj (hv.symm.trans he)
      rw [eq] at ht
      rcases hu with ⟨hu,_⟩ | ⟨hu,_,_,_⟩ <;> simp [hu,isAlias] at ht
  · have hv' : isAlias q.tokens[j].val = true := by
      rw [Array.getElem?_eq_getElem hj] at hv
      rw [Option.some.inj hv,ht]
    obtain ⟨he,hc,hend⟩ := new_alias_producer hpre step (by omega) hj hv'
    subst c
    exact ⟨s,p,q,path,step,hpre,he,hend,hv,.refl⟩

lemma origins_of_prefix {input : String} {s : ScannerState} (path : ScanPrefix input s) :
    Origins input s := by
  induction path with
  | seed => exact origins_seed input
  | step p h ih => exact origins_step p ih h

lemma raw_alias_origin {input : String} {ts : Array PT} (h : scan input = .ok ts)
    {j : Nat} {v : PT} (hv : ts[j]? = some v) (ht : isAlias v.val = true) :
    ∃ end_, Produced input end_ j v ∧ ScanPrefix input end_ ∧
      end_.tokens.toList <+: ts.toList ∧
      (∃ E, ts.toList = end_.tokens.toList ++ E ∧ ∀ t ∈ E, t.val = .blockEnd ∨ t.val = .streamEnd) := by
  change scanLoop (scanSeed input) ((input.utf8ByteSize+1)*4) = .ok ts at h
  obtain ⟨s,E,path,_,he,hE⟩ := scanLoop_end _ _ _ (.seed (input := input)) h
  have hp : s.tokens.toList <+: ts.toList := ⟨E,he.symm⟩
  by_cases hj : j < s.tokens.size
  · have hget : s.tokens[j]? = some v := by
      rw [←Array.getElem?_toList] at hv ⊢
      rw [he,List.getElem?_append_left (by simpa using hj)] at hv
      exact hv
    exact ⟨s,origins_of_prefix path j v hget ht,path,hp, E,he,hE⟩
  · rw [←Array.getElem?_toList,he,List.getElem?_append_right (by simpa using Nat.le_of_not_lt hj)] at hv
    rcases hE v (List.mem_of_getElem? hv) with he | he <;> rw [he] at ht <;> simp [isAlias] at ht

end L4YAML.Tests.Guards.RawAliasOrigin
