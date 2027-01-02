module
public import L4YAML.Proofs.Coupling.TabIndentBridge

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Proofs.CouplingBridge L4YAML.Proofs.TabIndentBridge
namespace L4YAML.Tests.Guards.GrammarEntryLineTab
def EndsNonWhite (pre : List Char) : Prop :=
  pre=[] ∨ ∃ p c, pre=p++[c] ∧ c≠' ' ∧ c≠'\t'

lemma replicate_space_snoc (n : Nat) : List.replicate (n+1) ' '=List.replicate n ' '++[' '] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ' ' :: List.replicate (n+1) ' ' = ' ' :: (List.replicate n ' '++[' '])
    exact congrArg (List.cons ' ') ih

lemma lineTabLoop_spaces_false (input : String) :
    ∀ (col n : Nat) (pre tail : List Char),
      input.toList=pre++List.replicate n ' '++tail → EndsNonWhite pre →
      ScannerState.tabInLineIndentLoop input
        (listByteSize (pre++List.replicate n ' ')) col false=false := by
  intro col
  induction col with
  | zero => intros; rfl
  | succ col ih =>
    intro n pre tail hsplit hend
    cases n with
    | zero =>
      simp only [List.replicate_zero,List.append_nil] at hsplit ⊢
      rcases hend with rfl|⟨p,c,rfl,hn1,hn2⟩
      · rfl
      · have he : input.toList=p++c::tail := by simpa using hsplit
        obtain ⟨hp,hg⟩ := prev_get_at_concat he
        have hbyte : listByteSize (p++[c]) = listByteSize p+c.utf8Size := by
          rw [listByteSize_append]; simp [listByteSize]
        rw [ScannerState.tabInLineIndentLoop,hbyte]
        have hne : listByteSize p+c.utf8Size ≠ 0 := by have := Char.utf8Size_pos c; omega
        simp [hne,hp,hg,hn1,hn2]
    | succ n =>
      have he := replicate_space_snoc n
      rw [he,←List.append_assoc] at hsplit ⊢
      have hsplit' : input.toList=(pre++List.replicate n ' ')++' '::tail := by simpa using hsplit
      obtain ⟨hp,hg⟩ := prev_get_at_concat hsplit'
      rw [ScannerState.tabInLineIndentLoop,listByteSize_append]
      have hbs : listByteSize [' ']=1 := rfl
      rw [hbs]
      have hne : listByteSize (pre++List.replicate n ' ')+1≠0 := by omega
      have hp' := hp
      change String.Pos.Raw.prev input ⟨listByteSize (pre++List.replicate n ' ')+1⟩=⟨listByteSize (pre++List.replicate n ' ')⟩ at hp'
      have hg' := hg
      simp only [beq_iff_eq,if_neg hne,hp',hg',Char.reduceBEq,ite_false,ite_true]
      exact ih n pre (' '::tail) (by simpa [List.append_assoc] using hsplit') hend

lemma lineTabLoop_content_false (input : String) (pre : List Char)
    (c : Char) (hn1 : c≠' ') (hn2 : c≠'\t') :
    ∀ (mid tail : List Char) (col : Nat) (seen : Bool),
      input.toList=pre++[c]++mid++tail → mid.length < col →
      ScannerState.tabInLineIndentLoop input
        (listByteSize (pre++[c]++mid)) col seen=false := by
  intro mid
  induction mid using chars_snoc_induction with
  | h0 =>
    intro tail col seen hsplit hcol
    simp only [List.append_nil,List.length_nil] at hsplit hcol ⊢
    obtain ⟨col,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : col≠0)
    have he : input.toList=pre++c::tail := by simpa [List.append_assoc] using hsplit
    obtain ⟨hp,hg⟩ := prev_get_at_concat he
    have hb : listByteSize (pre++[c])=listByteSize pre+c.utf8Size := by
      rw [listByteSize_append]; simp [listByteSize]
    rw [ScannerState.tabInLineIndentLoop,hb]
    have hne : listByteSize pre+c.utf8Size≠0 := by have := Char.utf8Size_pos c; omega
    simp [hne,hp,hg,hn1,hn2,Nat.ne_of_gt (Char.utf8Size_pos c)]
  | hs mid d ih =>
    intro tail col seen hsplit hcol
    have hsplit' : input.toList=(pre++[c]++mid)++d::tail := by
      simpa [List.append_assoc] using hsplit
    have hmid : mid.length < col-1 := by simp at hcol; omega
    obtain ⟨col,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : col≠0)
    obtain ⟨hp,hg⟩ := prev_get_at_concat hsplit'
    rw [←List.append_assoc,ScannerState.tabInLineIndentLoop,listByteSize_append]
    have hb : listByteSize [d]=d.utf8Size := by simp [listByteSize]
    rw [hb]
    have hne : listByteSize (pre++[c]++mid)+d.utf8Size≠0 := by have := Char.utf8Size_pos d; omega
    simp only [beq_iff_eq,if_neg hne,hp,hg]
    split
    · exact ih (d::tail) col true (by simpa [List.append_assoc] using hsplit') (by omega)
    · split
      · exact ih (d::tail) col seen (by simpa [List.append_assoc] using hsplit') (by omega)
      · rfl


/-- A source-proven nonwhite byte on the prepared token's line is enough;
the exact intervening separation is irrelevant. -/
lemma source_content_no_line_tab {i : String} {p : ScannerState} {q : L4YAML.Surface.SurfPos}
    (hc : ScannerSurfCorr p q) (hin : p.input=i)
    {c : Char} {mid : List Char}
    (hsrc : (c::mid++q.chars) <:+ i.toList)
    (hcol : mid.length < p.col) (hn1 : c≠' ') (hn2 : c≠'\t') :
    p.tabInLineIndent=false := by
  obtain ⟨pre,hpre⟩ := hsrc
  obtain ⟨actual,hactual,hbytes⟩ := hc.input_prefix
  have hsplit : p.input.toList=pre++[c]++mid++q.chars := by
    rw [hin,←hpre]
    simp [List.append_assoc]
  have he : actual=pre++[c]++mid := List.append_cancel_right (hactual.symm.trans hsplit)
  unfold ScannerState.tabInLineIndent
  rw [←hbytes,he]
  exact lineTabLoop_content_false p.input pre c hn1 hn2 mid q.chars p.col false hsplit hcol


end L4YAML.Tests.Guards.GrammarEntryLineTab
