module
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryTab

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.GrammarEntryTab L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan L4YAML.Tests.Guards.GrammarBlockOwnerWarrant
open L4YAML.Tests.Guards.GrammarBlockCustody L4YAML.Tests.Guards.GrammarEntryOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.RefusalLocal
open L4YAML.Tests.Guards.GrammarNativeSuccessAdvance
namespace L4YAML.Tests.Guards.GrammarEntryLineHistory

/-- A previous actual non-BOM source character on the same scanner line
is at most the current column's distance away.  A first-line BOM does not
count as a column, so it is explicitly excluded from the earlier head. -/
lemma earlier_same_line_length {u p : ScannerState} {a q : SurfPos} {mid : List Char}
    (hu : ScannerSurfCorr u a) (hp : ScannerSurfCorr p q)
    (hin : p.input=u.input) (hline : p.line=u.line)
    (hmid : a.chars=mid++q.chars) (hhead : a.chars.head?≠some '\uFEFF') :
    mid.length≤p.col := by
  obtain ⟨pre,hpre,_⟩ := hu.input_prefix
  have hfull : p.input.toList=(pre++mid)++q.chars := by
    rw [hin,hpre,hmid,List.append_assoc]
  have hnb : ∀ ch∈mid, (ch=='\n' || ch=='\r')=false := by
    intro ch hm
    by_cases hb : (ch=='\n' || ch=='\r')=true
    · have hbr : BreakBetween a q := ⟨mid,hmid,ch,hm,(isLineBreak_iff ch).mp (by simpa [isLineBreakBool,isLineFeedBool,isCarriageReturnBool] using hb)⟩
      exact (not_breakBetween_of_line hu hp hin (by omega) hbr).elim
    · exact Bool.eq_false_iff.mpr hb
  have hcol := (hp.line_col (pre++mid) hfull).2.2.2.2.2
  rcases hcol with hcol|⟨hbom,_,hlen⟩
  · rw [hcol,colOf_append pre mid hnb]; omega
  · simp only [List.length_append] at hlen
    by_cases h : pre=[]
    · subst pre
      simp at hbom
      rw [hmid] at hhead
      cases mid with
      | nil => simp at hlen
      | cons c cs => simp at hbom hhead; contradiction
    · have hpos : pre.length>0 := by cases pre <;> simp_all
      omega

/-- A line entry's exact indentation consists only of literal spaces.
An earlier token's nonwhite head on that same physical line is impossible. -/
lemma line_entry_no_earlier_content {i : String} {u p : ScannerState} {a b q : SurfPos} {n : Nat}
    (hu : ScannerSurfCorr u a) (hp : ScannerSurfCorr p q)
    (hiu : u.input=i) (hip : p.input=i) (hline : p.line=u.line)
    (ha : b.chars<:+i.toList) (hstart : AtLine b) (hind : SIndent n b q)
    (hstrict : q.chars.length<a.chars.length) (hq : q.chars≠[])
    {c : Char} (hc : a.chars.head?=some c) (hnw : c≠' ') (hnb : c≠'\uFEFF') : False := by
  obtain ⟨pre,hpre,hbytes,hcol⟩ := source_before hp hip ha hind
  have hz : b.col=0 := by
    rcases hstart with hz|he
    · exact hz
    · exact (hq (by have hh := indent_chars hind; rw [he] at hh; simp at hh; exact hh.2)).elim
  have hpc : p.col=n := by rw [←hp.col_eq,sindent_col hind,hz]; simp
  obtain ⟨up,hup,_⟩ := hu.input_prefix
  have ha' : a.chars<:+i.toList := ⟨up,by rw [←hiu,hup]⟩
  have hq' : q.chars<:+i.toList := (sIndent_suffix hind).trans ha
  obtain ⟨mid,hm⟩ := List.suffix_of_suffix_length_le hq' ha' (by omega)
  have hmid : a.chars=mid++q.chars := hm.symm
  have hle := earlier_same_line_length hu hp (hip.trans hiu.symm) hline hmid
    (by intro he; rw [hc] at he; exact hnb (Option.some.inj he))
  have hlen : mid.length≤n := by omega
  have ha_sub : a.chars<:+b.chars := List.suffix_of_suffix_length_le ha' ha (by
    rw [hmid,indent_chars hind,List.length_append,List.length_append,List.length_replicate]; omega)
  obtain ⟨front,hfront⟩ := ha_sub
  have he : front++mid=List.replicate n ' ' := List.append_cancel_right (by
    rw [List.append_assoc,←hmid,hfront,indent_chars hind])
  have hnonempty : mid≠[] := by intro he; rw [hmid,he] at hstrict; simp at hstrict
  cases mid with
  | nil => contradiction
  | cons d tail =>
    rw [hmid] at hc
    simp at hc; subst d
    have hm : c∈List.replicate n ' ' := by rw [←he]; simp
    exact hnw (List.mem_replicate.mp hm).2

/-- If the actual owner state and its next compact entry share a skip
landing, there was no intervening native token-producing transition. -/
lemma segment_same_landing_eq {i : String} {s t : ScannerState}
    (path : ScanPrefix i s) (h : Segment s t)
    (hal : skipSep (surf i s)=skipSep (surf i t)) : s=t := by
  cases h with
  | nil => rfl
  | cons hs ht =>
    have hlt := (native_success_advance path hs).2
    have hle := (segment_suffix (.step path hs) ht).length_le
    have he := congrArg (fun v : SurfPos => v.chars.length) hal
    omega

end L4YAML.Tests.Guards.GrammarEntryLineHistory
