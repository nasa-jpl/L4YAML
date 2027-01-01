module
public import L4YAML.Proofs.GrammarEquivalence.GrammarSequenceSibling

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.IndentStackMono L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.ColFloor
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarBlockOwnerNative L4YAML.Tests.Guards.GrammarSequenceSibling
open L4YAML.Tests.Guards.GrammarMapFrameGuard
namespace L4YAML.Tests.Guards.GrammarMapNativeKind

lemma back_of_indent {s : ScannerState} {k : Nat} (h : s.currentIndent=(k:Int)) :
    ∃ top, s.indents.back?=some top ∧ top.column=(k:Int) := by
  unfold ScannerState.currentIndent at h
  cases he : s.indents.back? with
  | none => simp [he] at h
  | some e => rw [he] at h; exact ⟨e,rfl,h⟩

lemma question_map_frame {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,'?')))
    (hf : p.inFlow=false) (hd : scanKey (adOf p)=.ok t) :
    {column := ((adOf p).col:Int), isSequence := false}∈t.indents := by
  have hle := prepared_floor path hp hf
  have hflow : (adOf p).inFlow=false := by unfold adOf; split <;> exact hf
  have hm : Mono (adOf p) := by
    have he := preprocess_mono hp (bundle_of_prefix path).mono
    unfold adOf; split <;> exact he
  apply scanKey_opens_map hflow hd hm
  rcases Int.lt_or_eq_of_le hle with h|h
  · exact .inl h
  · obtain ⟨top,ht,hcol⟩ := back_of_indent h
    exact .inr ⟨top,Array.mem_of_back? ht,hcol,scanKey_top_not_sequence hd hflow ht hcol.symm⟩

lemma no_key_explicit_map {s : ScannerState}
    (hv : scanValueValidate s=.ok ()) (hf : s.inFlow=false)
    (hposs : s.simpleKey.possible=false) (hek : s.explicitKeyLine.isSome=true) :
    (s.col:Int)=s.currentIndent ∧ atSequenceIndent s=false := by
  obtain ⟨ek,hE⟩ := Option.isSome_iff_exists.mp hek
  unfold scanValueValidate at hv
  simp [bind,Except.bind,throw,throwThe,MonadExceptOf.throw,hposs,hf,hE] at hv
  split at hv <;> try cases hv
  all_goals split at hv <;> try cases hv
  all_goals split at hv <;> try cases hv
  all_goals simp_all

/-- A successful original block value with its genuine source reservation
has a mapping top. This remains true when explicit-key handling clears
that reservation before validation. -/
lemma colon_map_top {i : String} {s p t : ScannerState}
    (path : ScanPrefix i s) (hp : scanNextToken_preprocess s=.ok (some (p,':')))
    (hf : p.inFlow=false) (hraw : p.simpleKey.possible=true)
    (hd : scanValue (adOf p)=.ok t) :
    ∃ top, t.indents.back?=some top ∧ top.isSequence=false := by
  let a := adOf p
  let k := scanValueClearKey a
  have hvalidate : scanValueValidate k=.ok () := L4YAML.Proofs.EntryBoundaryLayout.scanValue_ok_validate_ok hd
  obtain ⟨hcol,hind,hflow,hpos,hekl,hline,_⟩ := L4YAML.Proofs.PreprocessIndentStable.scanValueClearKey_fields a
  have haf : a.inFlow=false := by unfold a adOf; split <;> exact hf
  have hkf : k.inFlow=false := hflow.trans haf
  have hadKey : a.simpleKey=p.simpleKey := adOf_preserves_key p
  have hadCol : a.col=p.col := adOf_preserves_col p
  have hadInd : a.currentIndent=p.currentIndent := adOf_preserves_indent p
  have hkInd : k.currentIndent=a.currentIndent := currentIndent_of_indents_eq hind
  have hout : t.indents=(scanValuePrepare k).indents :=
    L4YAML.Proofs.StreamAccum.ValueTail.scanValue_indents_eq hd
  by_cases hkp : k.simpleKey.possible=true
  · have hkeep := scanValueClearKey_keep hkp
    have hkeyline := scanValueValidate_ok_keyLine hvalidate hkf hkp
    have hpLine : p.simpleKey.pos.line=p.line := by
      rw [hkeep,hadKey,hline] at hkeyline
      have hal : a.line=p.line := by unfold a adOf; split <;> rfl
      rwa [hal] at hkeyline
    have htop := (preprocess_LiveKeyTop hp (bundle_of_prefix path).lkt (bundle_of_prefix path).cf).1 hraw hpLine
    have hle : k.currentIndent≤(k.simpleKey.pos.col:Int) := by
      rw [hkInd,hadInd,hkeep,hadKey]
      rcases htop with he|⟨he,_⟩
      · rw [he]
        have hfloor := prepared_floor path hp hf
        rw [adOf_preserves_indent,adOf_preserves_col] at hfloor
        exact hfloor
      · exact he
    rcases Int.lt_or_eq_of_le hle with hr|he
    · rw [hout]
      unfold scanValuePrepare
      simp [hkp,hkf,hr]
    · obtain ⟨top,ht,hwidth⟩ := back_of_indent he
      have hkind := scanValue_top_not_sequence hvalidate hkp hkf ht hwidth.symm (by omega)
      refine ⟨top,?_,hkind⟩
      rw [hout]
      unfold scanValuePrepare
      simp [hkp,hkf,show ¬k.currentIndent<(k.simpleKey.pos.col:Int) by omega,ht]
  · have hkp' : k.simpleKey.possible=false := by simpa using hkp
    have hek : a.explicitKeyLine.isSome=true := by
      cases he : a.explicitKeyLine with
      | none =>
        have hsame : k=a := by unfold k scanValueClearKey; simp [he]
        rw [hsame,hadKey,hraw] at hkp'
        contradiction
      | some ek => rfl
    have hek' : k.explicitKeyLine.isSome=true := by rwa [hekl]
    obtain ⟨hwidth,hseq⟩ := no_key_explicit_map hvalidate hkf hkp' hek'
    obtain ⟨top,ht,hcol⟩ := back_of_indent hwidth.symm
    have hkind : top.isSequence=false := by
      unfold atSequenceIndent at hseq
      rw [ht] at hseq
      simpa [hcol] using hseq
    refine ⟨top,?_,hkind⟩
    rw [hout]
    unfold scanValuePrepare
    simp [hkp',hek',ht]

end L4YAML.Tests.Guards.GrammarMapNativeKind
