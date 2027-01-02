module
public import L4YAML.Proofs.GrammarEquivalence.BlockParserFloor
public import L4YAML.Proofs.GrammarEquivalence.FrozenKeyPrefix

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Proofs.StreamShape (df df_add df_one df_self wt)
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.TrailingFrontier
open L4YAML.Tests.Guards.BlockParserFloor
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.FrozenKeyPrefix
namespace L4YAML.Tests.Guards.BlockOwnerSpan

def R (ts : Array PT) (i : Nat) := replayL (ts.toList.take i)

lemma R_succ {ts : Array PT} {i : Nat} (hi : i < ts.size) :
    R ts (i+1) = act (R ts i) ts[i] := by
  unfold R
  rw [List.take_succ_eq_append_getElem (by simpa using hi),replayL_snoc]
  rfl

/-- Every prefix of the parsed span has the original stack as a prefix.
The relative stack length is exactly its block balance. -/
lemma preserves_owner {ts : Array PT} {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ ts.size)
    (hfloor : ∀ i, a ≤ i → i ≤ b → 0 ≤ df ts a i) :
    ∃ extra : List (Int × Bool), R ts b = R ts a ++ extra ∧
      (extra.length : Int) = df ts a b := by
  induction b generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact ⟨[], by simp, by simp⟩
  | succ b ih =>
    by_cases he : a = b+1
    · subst a
      exact ⟨[],by simp,by simp⟩
    have hab' : a ≤ b := by omega
    have hbi : b < ts.size := by omega
    obtain ⟨extra,hR,hlen⟩ := ih hab' (by omega) (fun i hi hj => hfloor i hi (by omega))
    have htok : tok ts b = some ts[b].val := by
      simp [tok,Array.getElem?_eq_getElem hbi]
    have hd := df_add ts hab' (Nat.le_succ b)
    rw [df_one] at hd
    change df ts a (b+1) = df ts a b + wt (tok ts b) at hd
    rw [htok] at hd
    have hn := hfloor (b+1) hab (Nat.le_refl _)
    rw [R_succ hbi,hR]
    cases hv : ts[b].val
    case blockSequenceStart =>
      refine ⟨extra ++ [((ts[b].pos.col : Int),true)],?_,?_⟩
      · simp [act,hv,List.append_assoc]
      · simp [hd,hv,wt,←hlen]
    case blockMappingStart =>
      refine ⟨extra ++ [((ts[b].pos.col : Int),false)],?_,?_⟩
      · simp [act,hv,List.append_assoc]
      · simp [hd,hv,wt,←hlen]
    case blockEnd =>
      have hp : extra ≠ [] := by
        intro e
        rw [e] at hlen
        simp at hlen
        rw [hv] at hd
        simp [wt] at hd
        omega
      refine ⟨extra.dropLast,?_,?_⟩
      · rw [act,hv,List.dropLast_append_of_ne_nil hp]
      · rw [List.length_dropLast,hd,hv]
        simp [wt]
        have hn' : 0 < extra.length := by cases extra <;> simp_all
        omega
    all_goals exact ⟨extra,by simp [act,hv], by rw [hd,←hlen]; simp [hv,wt]⟩

/-- A successful parsed key cannot discard its owning mapping before
the parser reaches the value marker. This holds even with arbitrary fuel. -/
lemma key_owner_survives {input : String} {ts : Array PT}
    (hs : scanFiltered input = .ok ts) {p q : ParseState} {fuel : Nat} {key : YamlValue}
    (ht : p.tokens = ts) (hp : p.peek? = some .key) (hz : flowNesting ts p.pos = 0)
    (hk : (if keyHas p then parseNode p.advance fuel else .ok (emptyNode,p.advance)) = .ok (key,q))
    (hv : q.peek? = some .value) :
    (R ts (p.pos+1)).getLast? = some (((p.peekPos?.getD {offset:=0,line:=0,col:=0}).col : Int),false) ∧
    R ts (p.pos+1) <+: R ts q.pos := by
  have hpi := pos_lt_of_peek hp
  have hpi' : p.pos < ts.size := by rwa [←ht]
  have hkey : ts[p.pos].val = .key := by simpa [←ht] using peek_val hp
  have hown := filtered_key_owner hs hpi' hkey hz
  have hspan : Span p.advance q := by
    split at hk
    · exact parseNode_floor _ _ _ _ hk
    · cases hk; exact Span.refl _
  have hqt : q.tokens = ts := hspan.1.trans ht
  have hq := pos_lt_of_peek hv
  have hq' : q.pos ≤ ts.size := by rw [hqt] at hq; omega
  have hpos : p.pos+1 ≤ q.pos := hspan.2.1
  have hfl : ∀ i, p.pos+1 ≤ i → i ≤ q.pos → 0 ≤ df ts (p.pos+1) i := by
    intro i hi hj
    simpa [ParseState.advance,ht] using hspan.2.2 i hi hj
  obtain ⟨extra,he,_⟩ := preserves_owner hpos hq' hfl
  have hcol : (p.peekPos?.getD {offset:=0,line:=0,col:=0}).col = ts[p.pos].pos.col := by
    rw [L4YAML.Tests.Guards.KeySiteCoordinateReduction.peekPos_eq hpi]; simp [ht]
  exact ⟨by rw [hcol]; exact hown, ⟨extra,he.symm⟩⟩

end L4YAML.Tests.Guards.BlockOwnerSpan
