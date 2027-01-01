module
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryTab
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutBodyRun

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.StructureCoupling L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.GrammarEntryTab L4YAML.Tests.Guards.GrammarEntryLineTab
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Tests.Guards.GrammarLicensedKeyProgram
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.GrammarLayoutScheduleNative
namespace L4YAML.Tests.Guards.GrammarColonTab

/-- A nonempty implicit-key production puts real nonwhite content on the
colon's own source line; its whitespace is not line indentation. -/
lemma implicit_colon_line_clean {i : String} {p : ScannerState} {key q : SurfPos} {ev : List Event}
    (hk : TImplicitKey key q ev) (hc : ScannerSurfCorr p q)
    (hin : p.input=i) (hsrc : key.chars <:+ i.toList) :
    p.tabInLineIndent=false := by
  obtain ⟨pre,hpre,_,hcol⟩ := implicit_key_line hk
  obtain ⟨c,rest,col,hkey,hhead⟩ := key_head hk
  cases pre with
  | nil =>
    have hstrict := implicit_key_strict hk
    simp at hpre
    rw [hpre] at hstrict
    omega
  | cons d mid =>
    have hcd : c=d := by
      rw [hkey] at hpre
      exact (List.cons.inj hpre).1
    subst d
    have hsrc' : (c::mid++q.chars) <:+ i.toList := by simpa only [hpre,List.cons_append] using hsrc
    have hn := (nsChar_facts hhead.1).1
    have hpcol : mid.length < p.col := by
      rw [←hc.col_eq,hcol]
      simp; omega
    exact source_content_no_line_tab hc hin hsrc' hpcol (fun h => hn (.inl h)) (fun h => hn (.inr h))

/-- The cleared native reservation either remains the original exact key or
is gone. When the key is retained, its original indentation is certified. -/
lemma direct_colon_indent_clean {i : String} {p : ScannerState} {A : Warrant} {q : SurfPos}
    (hc : ScannerSurfCorr p q) (hin : p.input=i) (hor : EntryOriginIn i A q)
    (hq : q.chars≠[]) (ha : Origin i p.simpleKey q) :
    scanValueIndentTabCheck (scanValueClearKey p) = .ok () := by
  have hc' := scanValueClearKey_corr p q hc
  have hi : (scanValueClearKey p).input=i := by
    unfold scanValueClearKey
    split <;> (try split) <;> (try split) <;> exact hin
  have hline := entry_no_line_tab hc' hi hor hq
  have hprev := entry_no_tab hc' hi hor hq
  unfold scanValueIndentTabCheck
  split
  · rfl
  · rw [hline]
    simp only [Bool.false_eq_true,ite_false]
    split
    · rename_i hposs
      have hkeep := scanValueClearKey_keeps p hposs
      rw [hkeep,hi,saved_origin_no_tab ha hor hq]
      rfl
    · rw [hprev]
      rfl


/-- A same-line nonempty original key cannot be the phantom reservation
that scanValueClearKey drops.  It survives at its exact saved byte. -/
lemma implicit_colon_indent_clean {i : String} {p : ScannerState} {A : Warrant}
    {key q : SurfPos} {ev : List Event}
    (hk : TImplicitKey key q ev) (hc : ScannerSurfCorr p q)
    (hin : p.input=i) (hor : EntryOriginIn i A key)
    (hsrc : key.chars <:+ i.toList) (ha : Active p key) :
    scanValueIndentTabCheck (scanValueClearKey p)=.ok () := by
  have hspan := implicit_key_line hk
  have hstrict := implicit_key_strict hk
  have hline := reservation_line_of_oneLine ha.line hc hspan.suffix.length_le hspan.keyLine
  have hdiff : p.simpleKey.pos.offset≠p.offset := by
    intro he
    have ho := ha.offset
    rw [he] at ho
    have hsame := CharsFromOffset_unique ho hc.chars_from
    rw [hsame] at hstrict
    omega
  have hclear : scanValueClearKey p=p := by
    unfold scanValueClearKey
    split
    · simp [hdiff,hline]; intros; contradiction
    · rfl
  have ha' : Origin i p.simpleKey key := by rwa [←hin]
  have htab := saved_origin_no_tab ha' hor (key_head hk).ne_nil
  have hlineTab := implicit_colon_line_clean hk hc hin hsrc
  rw [hclear]
  unfold scanValueIndentTabCheck
  simp [hlineTab,ha.possible,hin,htab]


open L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarBlockOwnerNative
open L4YAML.Proofs.ColFloor
open L4YAML.Proofs.ScannerCorrectness

/-- The original nonempty key is strictly left of its value indicator.
The actual native same-line key invariant bounds the prepared stack by
that saved key column, not by the current colon column. -/
lemma implicit_colon_right_of_indent {i : String} {s p : ScannerState} {key q : SurfPos} {ev : List Event}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hc : ScannerSurfCorr p q) (hk : TImplicitKey key q ev) (ha : Active p key) :
    (adOf p).currentIndent < ((adOf p).col : Int) := by
  have hspan := implicit_key_line hk
  have hstrict := implicit_key_strict hk
  have hline := reservation_line_of_oneLine ha.line hc hspan.suffix.length_le hspan.keyLine
  have hdiff : p.simpleKey.pos.offset≠p.offset := by
    intro he
    have ho := ha.offset
    rw [he] at ho
    have hs := CharsFromOffset_unique ho hc.chars_from
    rw [hs] at hstrict
    omega
  have b := bundle_of_prefix path
  rcases (preprocess_LiveKeyTop hp b.lkt b.cf).1 ha.possible hline with he|⟨hfloor,_⟩
  · exact (hdiff (by rw [he]; rfl)).elim
  · have hkcol := ha.column
    rw [hkcol] at hfloor
    rw [adOf_preserves_indent,adOf_preserves_col,←hc.col_eq]
    obtain ⟨pre,hpre,_,hcol⟩ := hspan
    have hnonempty : pre.length>0 := by rw [hpre,List.length_append] at hstrict; omega
    omega

end L4YAML.Tests.Guards.GrammarColonTab
