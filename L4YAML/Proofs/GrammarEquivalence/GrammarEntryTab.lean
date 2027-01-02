module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutScheduleNative
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryLineTab
public import L4YAML.Proofs.Coupling.TabIndentBridge

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan L4YAML.Proofs.TabIndentBridge
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerLicense
open L4YAML.Tests.Guards.GrammarEntryOrigin L4YAML.Tests.Guards.GrammarLayoutScheduleNative
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin
namespace L4YAML.Tests.Guards.GrammarEntryTab

/-- The exact physical indentation run is bounded by the start of a line
or by a witnessed compact producer, never by an earlier tab. -/
def EndsNonWhite (pre : List Char) : Prop :=
  pre=[] ∨ ∃ p c, pre=p++[c] ∧ c≠' ' ∧ c≠'\t'


lemma indent_chars {a q : SurfPos} {n : Nat} (h : SIndent n a q) :
    a.chars=List.replicate n ' '++q.chars := by
  induction h with
  | zero => simp
  | succ _ _ _ _ _ ih => simp only [List.replicate_succ,List.cons_append,SurfPos.chars] at ih ⊢; rw [ih]

lemma line_before_spaces {pre ws : List Char} {n : Nat}
    (hw : ws=List.replicate n ' ') (hc : ColAt n (pre++ws)) : EndsNonWhite pre := by
  have hlen : ws.length=n := by simp [hw]
  have hnb : ∀ c∈ws, (c=='\n' || c=='\r')=false := by
    intro c hm; rw [hw,List.mem_replicate] at hm; rw [hm.2]; rfl
  have hcol := colOf_append pre ws hnb
  rw [hlen] at hcol
  by_cases he : pre=[]
  · exact .inl he
  · obtain ⟨ps,c,rfl⟩ : ∃ ps c, pre=ps++[c] :=
      ⟨pre.dropLast,pre.getLast he,(List.dropLast_concat_getLast he).symm⟩
    right
    refine ⟨ps,c,rfl,?_,?_⟩
    all_goals
      intro hh; subst c
      rcases hc with h|⟨hhead,hfull,hsize⟩
      · rw [hcol,colOf_snoc] at h
        simp at h
      · simp only [List.length_append,List.length_singleton,hlen] at hsize
        have hn : ps=[] := List.eq_nil_of_length_eq_zero (by omega)
        subst ps
        simp [hw] at hhead

/-- Walk the exact all-space run backwards. At the source-proved preceding
boundary the loop either reaches byte zero or sees a real nonwhite byte. -/
lemma replicate_space_snoc (n : Nat) : List.replicate (n+1) ' '=List.replicate n ' '++[' '] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ' ' :: List.replicate (n+1) ' ' = ' ' :: (List.replicate n ' '++[' '])
    exact congrArg (List.cons ' ') ih

lemma tabLoop_spaces_false (input : String) :
    ∀ (fuel n : Nat) (pre tail : List Char),
      input.toList=pre++List.replicate n ' '++tail → EndsNonWhite pre →
      ScannerState.hasTabInPrecedingWhitespaceLoop input
        (listByteSize (pre++List.replicate n ' ')) fuel=false := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro n pre tail hsplit hend
    cases n with
    | zero =>
      simp only [List.replicate_zero,List.append_nil] at hsplit ⊢
      rcases hend with rfl|⟨p,c,rfl,hn1,hn2⟩
      · rfl
      · have he : input.toList=p++c::tail := by simpa using hsplit
        obtain ⟨hp,hg⟩ := prev_get_at_concat he
        have hbyte : listByteSize (p++[c]) = listByteSize p+c.utf8Size := by rw [listByteSize_append]; simp [listByteSize]
        rw [ScannerState.hasTabInPrecedingWhitespaceLoop,hbyte]
        have hne : listByteSize p+c.utf8Size ≠ 0 := by have := Char.utf8Size_pos c; omega
        simp [hne,hp,hg,hn1,hn2]
    | succ n =>
      have he := replicate_space_snoc n
      rw [he,←List.append_assoc] at hsplit ⊢
      have hsplit' : input.toList=(pre++List.replicate n ' ')++' '::tail := by simpa using hsplit
      obtain ⟨hp,hg⟩ := prev_get_at_concat hsplit'
      rw [ScannerState.hasTabInPrecedingWhitespaceLoop,listByteSize_append]
      have hbs : listByteSize [' ']=1 := rfl
      rw [hbs]
      have hne : listByteSize (pre++List.replicate n ' ')+1≠0 := by omega
      have hp' := hp
      change String.Pos.Raw.prev input ⟨listByteSize (pre++List.replicate n ' ')+1⟩=⟨listByteSize (pre++List.replicate n ' ')⟩ at hp'
      have hg' := hg
      simp only [beq_iff_eq,if_neg hne,hp',hg',Char.reduceBEq,ite_false,ite_true]
      exact ih n pre (' '::tail) (by simpa [List.append_assoc] using hsplit') hend

lemma source_before {i : String} {p : ScannerState} {a q : SurfPos} {n : Nat}
    (hc : ScannerSurfCorr p q) (hin : p.input=i) (ha : a.chars <:+ i.toList) (hi : SIndent n a q) :
    ∃ pre, p.input.toList=pre++List.replicate n ' '++q.chars ∧
      listByteSize (pre++List.replicate n ' ')=p.offset ∧ ColAt p.col (pre++List.replicate n ' ') := by
  obtain ⟨pre,hpre⟩ := ha
  obtain ⟨post,hpost,hbytes⟩ := hc.input_prefix
  have hsplit : p.input.toList=pre++List.replicate n ' '++q.chars := by
    rw [hin,←hpre,indent_chars hi,List.append_assoc]
  have he : post=pre++List.replicate n ' ' := List.append_cancel_right (hpost.symm.trans hsplit)
  refine ⟨pre,hsplit,he ▸ hbytes,?_⟩
  exact (hc.line_col _ hsplit).2.2.2.2.2

lemma compact_prefix {i : String} {A : Warrant} {o : Owner} {a : SurfPos}
    (henv : SourceEnv i A) (ha : A o) (ho : OwnerStart o a) (hcomp : CompactOwner o) :
    ∃ pre c, i.toList=pre++c::a.chars ∧ c≠' ' ∧ c≠'\t' := by
  have hi := henv o ha
  cases hcomp <;> cases ho
  all_goals
    rename_i hl
    cases hl
    obtain ⟨pre,hpre⟩ := hi
    exact ⟨pre,_,hpre.symm,by decide,by decide⟩

/-- An actual prepared entry with its original source origin has no tab in
the preceding whitespace. Both the physical line and compact cases use the
same exact backward native loop, not a column-only approximation. -/
lemma entry_no_tab {i : String} {A : Warrant} {p : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr p q) (hin : p.input=i)
    (hor : EntryOriginIn i A q) (hq : q.chars≠[]) : p.hasTabInPrecedingWhitespace=false := by
  obtain ⟨a,ho,ha,henv⟩ := hor
  cases ho with
  | line hline hi =>
    rename_i n
    obtain ⟨pre,hpre,hbytes,hcol⟩ := source_before hc hin ha hi
    have hz : a.col=0 := by
      rcases hline with h|h
      · exact h
      · exact (hq (by have he := indent_chars hi; rw [h] at he; simp at he; exact he.2)).elim
    have hn : p.col=n := by rw [←hc.col_eq,sindent_col hi,hz]; simp
    have hend : EndsNonWhite pre := line_before_spaces rfl (hn ▸ hcol)
    unfold ScannerState.hasTabInPrecedingWhitespace
    rw [←hbytes]
    exact tabLoop_spaces_false p.input _ _ _ _ hpre hend
  | compact hown hstart hcomp hi =>
    rename_i n
    obtain ⟨pre,hpre,hbytes,hcol⟩ := source_before hc hin ha hi
    obtain ⟨before,c,hc',hn1,hn2⟩ := compact_prefix henv hown hstart hcomp
    have hsplit : i.toList=(pre++a.chars) := by
      rw [←hin,indent_chars hi]; simpa [List.append_assoc] using hpre
    have he : pre=before++[c] := List.append_cancel_right (by rw [←hsplit,hc',List.append_assoc]; rfl)
    have hend : EndsNonWhite pre := .inr ⟨before,c,he,hn1,hn2⟩
    unfold ScannerState.hasTabInPrecedingWhitespace
    rw [←hbytes]
    exact tabLoop_spaces_false p.input _ _ _ _ hpre hend


lemma entry_no_line_tab {i : String} {A : Warrant} {p : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr p q) (hin : p.input=i)
    (hor : EntryOriginIn i A q) (hq : q.chars≠[]) : p.tabInLineIndent=false := by
  obtain ⟨a,ho,ha,henv⟩ := hor
  cases ho with
  | line hline hi =>
    rename_i n
    obtain ⟨pre,hpre,hbytes,hcol⟩ := source_before hc hin ha hi
    have hz : a.col=0 := by
      rcases hline with h|h
      · exact h
      · exact (hq (by have he := indent_chars hi; rw [h] at he; simp at he; exact he.2)).elim
    have hn : p.col=n := by rw [←hc.col_eq,sindent_col hi,hz]; simp
    have hend : EndsNonWhite pre := line_before_spaces rfl (hn ▸ hcol)
    unfold ScannerState.tabInLineIndent
    rw [←hbytes]
    exact L4YAML.Tests.Guards.GrammarEntryLineTab.lineTabLoop_spaces_false p.input _ _ _ _ hpre hend
  | compact hown hstart hcomp hi =>
    rename_i n
    obtain ⟨pre,hpre,hbytes,hcol⟩ := source_before hc hin ha hi
    obtain ⟨before,c,hc',hn1,hn2⟩ := compact_prefix henv hown hstart hcomp
    have hsplit : i.toList=(pre++a.chars) := by
      rw [←hin,indent_chars hi]; simpa [List.append_assoc] using hpre
    have he : pre=before++[c] := List.append_cancel_right (by rw [←hsplit,hc',List.append_assoc]; rfl)
    have hend : EndsNonWhite pre := .inr ⟨before,c,he,hn1,hn2⟩
    unfold ScannerState.tabInLineIndent
    rw [←hbytes]
    exact L4YAML.Tests.Guards.GrammarEntryLineTab.lineTabLoop_spaces_false p.input _ _ _ _ hpre hend



/-- A saved key is not a synthetic scanner state. Its original byte prefix
and physical column are recorded at reservation, then transported unchanged.
The same source entry witness is therefore sufficient for the exact saved
offset checked at a later colon. -/
lemma saved_origin_no_tab {i : String} {A : Warrant} {k : SimpleKeyState} {q : SurfPos}
    (h : Origin i k q) (hor : EntryOriginIn i A q) (hq : q.chars≠[]) :
    ScannerState.hasTabInPrecedingWhitespaceLoop i k.pos.offset k.pos.offset=false := by
  obtain ⟨pre,hpre,hbytes,hcol⟩ := h.sourcePrefix
  obtain ⟨a,ho,ha,henv⟩ := hor
  cases ho with
  | line hline hi =>
    rename_i n
    obtain ⟨before,hbefore⟩ := ha
    have hs : i.toList=before++List.replicate n ' '++q.chars := by
      rw [←hbefore,indent_chars hi,List.append_assoc]
    have he : pre=before++List.replicate n ' ' := List.append_cancel_right (hpre.symm.trans hs)
    have hz : a.col=0 := by
      rcases hline with h0|h0
      · exact h0
      · exact (hq (by have hh := indent_chars hi; rw [h0] at hh; simp at hh; exact hh.2)).elim
    have hn : k.pos.col=n := by rw [h.column,sindent_col hi,hz]; simp
    have hend : EndsNonWhite before := line_before_spaces rfl (by simpa [he,hn] using hcol)
    rw [←hbytes,he]
    exact tabLoop_spaces_false i _ _ _ _ hs hend
  | compact hown hstart hcomp hi =>
    rename_i n
    obtain ⟨before,hbefore⟩ := ha
    have hs : i.toList=before++List.replicate n ' '++q.chars := by
      rw [←hbefore,indent_chars hi,List.append_assoc]
    have he : pre=before++List.replicate n ' ' := List.append_cancel_right (hpre.symm.trans hs)
    obtain ⟨prior,c,hc,hn1,hn2⟩ := compact_prefix henv hown hstart hcomp
    have hbefore' : before=prior++[c] := List.append_cancel_right (by rw [hbefore,hc,List.append_assoc]; rfl)
    have hend : EndsNonWhite before := .inr ⟨prior,c,hbefore',hn1,hn2⟩
    rw [←hbytes,he]
    exact tabLoop_spaces_false i _ _ _ _ hs hend

end L4YAML.Tests.Guards.GrammarEntryTab
