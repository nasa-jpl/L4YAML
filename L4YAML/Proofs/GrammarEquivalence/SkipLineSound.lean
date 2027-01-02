module
public import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
public import L4YAML.Proofs.Coupling.CouplingBridge

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
namespace L4YAML.Tests.Guards.SkipLineSound

/-- A comment which leads to later content at column zero consumes a
full line break; collect its exact grammar span. -/
lemma comment_to_break (cs : List Char) (col : Nat)
    (hn : (skip true cs col).chars ≠ []) :
    ∃ q r : SurfPos, GStar SCommentChar ⟨cs,col⟩ q ∧ SBComment q r ∧
      r.col = 0 ∧ r.chars.length < cs.length ∧
      skipSep r = skip true cs col := by
  induction cs generalizing col with
  | nil => simp [skip] at hn
  | cons c rest ih =>
    by_cases h : c = '\n' ∨ c = '\r'
    · rcases h with rfl | rfl
      · exact ⟨_,⟨rest,0⟩,.nil _,.break _ _ (.lf _ _),rfl,by simp,rfl⟩
      · exact ⟨_,⟨rest,0⟩,.nil _,.break _ _ (.cr _ _),rfl,by simp,rfl⟩
    · have hh : isCommentTextChar c := by
        unfold isCommentTextChar isLineBreakProp isLineFeedProp isCarriageReturnProp
        simpa using h
      have hn' : (skip true rest (col+1)).chars ≠ [] := by simpa [skip,h] using hn
      obtain ⟨q,r,hg,hb,hc,hlen,he⟩ := ih (col+1) hn'
      exact ⟨q,r,.cons _ _ _ (.mk _ _ _ hh) hg,hb,hc,by simp;omega,by simpa [skip,h] using he⟩

/-- Greedy inline whitespace removal preserves the separator skip, with
a grammar proof of its prefix and an exact column/length relationship. -/
lemma split_white (cs : List Char) (col : Nat) :
    ∃ m : SurfPos, GStar SSWhite ⟨cs,col⟩ m ∧ skipSep m = skip false cs col ∧
      (∀ c ∈ m.chars.head?, c ≠ ' ' ∧ c ≠ '\t') ∧
      m.col = col + (cs.length - m.chars.length) ∧ m.chars.length ≤ cs.length := by
  induction cs generalizing col with
  | nil => exact ⟨⟨[],col⟩,.nil _,rfl,by simp,rfl,Nat.le_refl _⟩
  | cons c rest ih =>
    by_cases h : c = ' ' ∨ c = '\t'
    · obtain ⟨m,hw,he,hn,hcol,hlen⟩ := ih (col+1)
      have hstep : SSWhite ⟨c::rest,col⟩ ⟨rest,col+1⟩ := by
        rcases h with rfl | rfl
        · exact .space _ _
        · exact .tab _ _
      exact ⟨m,.cons _ _ _ hstep hw,by simpa [skip,h] using he,hn,by simp;omega,by simp;omega⟩
    · refine ⟨⟨c::rest,col⟩,.nil _,rfl,?_,by simp,Nat.le_refl _⟩
      intro d hd
      have he : c=d := by simpa using hd
      subst d
      exact ⟨fun he => h (.inl he),fun he => h (.inr he)⟩

lemma whites_at_colzero {a b : SurfPos} (h : GStar SSWhite a b) (hz : a.col = 0) :
    SSeparateInLine a b := by
  cases h with
  | nil => exact SSeparateInLine.startOfLine_of_col0 hz
  | cons a m b h1 h2 => exact .whites _ _ (.mk _ _ _ h1 h2)

/-- At a line start, greedy skipping to later content at column zero
really is a sequence of YAML comment lines (not merely a string test). -/
lemma skip_lines (cs : List Char)
    (hz : (skip false cs 0).col = 0)
    (hn : (skip false cs 0).chars ≠ []) :
    GStar SLComment ⟨cs,0⟩ (skip false cs 0) := by
  generalize hlen0 : cs.length = n
  induction n using Nat.strongRecOn generalizing cs with
  | ind n ih =>
    obtain ⟨m,hw,he,hnot,hcol,hlen⟩ := split_white cs 0
    have hsep := whites_at_colzero hw rfl
    obtain ⟨ls,mc⟩ := m
    cases ls with
    | nil => simp [skipSep,skip] at he; rw [←he] at hn; contradiction
    | cons c r =>
      have hnwhite := hnot c (by simp)
      by_cases hbreak : c = '\n' ∨ c = '\r'
      · have hb : SBComment ⟨c::r,mc⟩ ⟨r,0⟩ := by
          rcases hbreak with rfl | rfl
          · exact .break _ _ (.lf _ _)
          · exact .break _ _ (.cr _ _)
        have hline : SLComment ⟨cs,0⟩ ⟨r,0⟩ :=
          .mk _ _ _ _ hsep (.none _) hb
        have heq : skip false r 0 = skip false cs 0 := by
          simpa [skipSep,skip,hnwhite.1,hnwhite.2,hbreak] using he
        have hlen' : r.length < cs.length := by simp at hlen; omega
        rw [←heq]
        exact .cons _ _ _ hline (ih r.length (by omega) r (by rwa [heq]) (by rwa [heq]) rfl)
      · by_cases hhash : c = '#'
        · subst c
          have heq : skip true r (mc+1) = skip false cs 0 := by simpa [skipSep,skip] using he
          have hn' : (skip true r (mc+1)).chars ≠ [] := by rwa [heq]
          obtain ⟨q,z,htext,hb,hzc,hzl,hze⟩ := comment_to_break r (mc+1) hn'
          have hline : SLComment ⟨cs,0⟩ z := .mk _ _ _ _ hsep (.some _ _ (.mk _ _ _ htext)) hb
          obtain ⟨zs,zcol⟩ := z
          simp only at hzc; subst zcol
          have hlen' : zs.length < cs.length := by simp at hlen hzl; omega
          have he' : skip false zs 0 = skip false cs 0 := hze.trans heq
          rw [←he']
          exact .cons _ _ _ hline (ih zs.length (by omega) zs (by rwa [he']) (by rwa [he']) rfl)
        · have heq : (⟨c::r,mc⟩ : SurfPos) = skip false cs 0 := by
            simpa [skipSep,skip,hnwhite.1,hnwhite.2,hbreak,hhash] using he
          have hmc : mc = 0 := by rw [←heq] at hz; exact hz
          have hlen_eq : cs.length = (c::r).length := by simp [hmc] at hcol hlen; change cs.length = r.length+1; omega
          have he' : cs = c::r := by
            obtain ⟨pre,hpre⟩ := L4YAML.Proofs.SurfaceSpan.gstar_suffix
              (fun _ _ => L4YAML.Proofs.SurfaceSpan.sswhite_suffix) hw
            change pre ++ (c::r) = cs at hpre
            rw [←hpre] at hlen_eq
            have h0 : pre.length = 0 := by simp at hlen_eq; rw [hlen_eq]; rfl
            have hnil : pre = [] := List.length_eq_zero_iff.mp h0
            simpa [hnil] using hpre.symm
          rw [←heq,hmc,←he']
          exact .nil _

end L4YAML.Tests.Guards.SkipLineSound
