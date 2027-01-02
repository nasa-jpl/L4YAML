module
public import L4YAML.Proofs.GrammarEquivalence.GrammarCollectionInterior

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.FlowSync L4YAML.Proofs.IndentStackMono
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Tests.Guards.GrammarExplicitHistory
open L4YAML.Tests.Guards.GrammarCollectionInterior L4YAML.Tests.Guards.GrammarCollectionLanding
open L4YAML.Tests.Guards.GrammarFrameRetention L4YAML.Tests.Guards.PositionalStepFacts L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.GrammarSequenceJournal

lemma dash_walk {s t : ScannerState} {k : Int} (hd : scanBlockEntry s=.ok t)
    (h : sameIndentSequenceOpen s.tokens k=true) : sameIndentSequenceOpen t.tokens k=true := by
  rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ hd]
  unfold pushSequenceIndent
  split <;> try split
  all_goals simp [ScannerState.currentPos,ScannerState.emit,walk_push,h]

lemma dash_opens_walk {s t : ScannerState} (hd : scanBlockEntry s=.ok t) :
    sameIndentSequenceOpen t.tokens (s.col:Int)=true := by
  rw [L4YAML.Proofs.DirectiveRuns.scanBlockEntry_tokens _ _ hd]
  unfold pushSequenceIndent
  split <;> try split
  all_goals simp [ScannerState.currentPos,ScannerState.emit,walk_push]

lemma deeper_question_walk {s t : ScannerState} {k : Int} (hd : scanKey s=.ok t)
    (hf : s.inFlow=false) (hc : k<(s.col:Int)) :
    sameIndentSequenceOpen t.tokens k=sameIndentSequenceOpen s.tokens k := by
  rw [L4YAML.Proofs.DirectiveRuns.scanKey_tokens _ _ hd]
  simp only [hf,Bool.not_false,↓reduceIte]
  unfold pushMappingIndent
  split <;> simp [ScannerState.emit,ScannerState.currentPos,walk_push,show ¬(s.col:Int)≤k by omega]

lemma clear_key_same {s : ScannerState} (hp : (scanValueClearKey s).simpleKey.possible=true) :
    (scanValueClearKey s).simpleKey=s.simpleKey := by
  unfold scanValueClearKey at hp ⊢
  repeat' split
  all_goals first | rfl | simp_all

lemma flow_map_walk {i : String} {s t : ScannerState} {f : IndentEntry}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hf : s.inFlow=true) (hm : f∈s.indents) (hkind : f.isSequence=false) :
    sameIndentSequenceOpen t.tokens f.column=sameIndentSequenceOpen s.tokens f.column := by
  have hz : 1≤s.flowLevel := by unfold ScannerState.inFlow at hf; simp_all; omega
  have hwalk := walkKept_of_flow_step (bundle_of_prefix path) hs hz
  have hind := scanNextToken_indents_of_inFlow s t hf hs
  obtain ⟨j,hj,rfl⟩ := Array.mem_iff_getElem.mp hm
  have hj' : j<t.indents.size := by rwa [hind]
  have hh := hwalk j hj'
  rw [if_pos hj] at hh
  simp only [hind] at hh
  unfold frameOf at hh
  simp only [hkind,Bool.not_false,Bool.true_and] at hh
  cases h1 : sameIndentSequenceOpen t.tokens s.indents[j].column <;>
    cases h2 : sameIndentSequenceOpen s.tokens s.indents[j].column <;> simp_all

lemma interior_walk_keeps {i : String} {s t : ScannerState} {f : IndentEntry}
    (path : ScanPrefix i s) (hs : scanNextToken s=.ok (some t))
    (hm : f∈s.indents) (hkind : f.isSequence=false)
    (hopen : sameIndentSequenceOpen s.tokens f.column=true)
    (hi : KeyInteriorStep f.column s) : sameIndentSequenceOpen t.tokens f.column=true := by
  rcases hi with hf|⟨p,c,hp,hcol,hstr,hkey⟩
  · have h := flow_map_walk path hs hf hm hkind
    rwa [h]
  · by_cases hf : s.inFlow=true
    · have h := flow_map_walk path hs hf hm hkind
      rwa [h]
    have hpn : p.inFlow=false := by
      unfold ScannerState.inFlow at hf ⊢
      rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel _ _ _ hp]
      simpa using hf
    have had : (adOf p).inFlow=false := by unfold adOf; split <;> exact hpn
    have htok : (adOf p).tokens=p.tokens := by unfold adOf; split <;> rfl
    have hcoa : (adOf p).col=p.col := by unfold adOf; split <;> rfl
    have hka : (adOf p).simpleKey=p.simpleKey := by unfold adOf; split <;> rfl
    have hbefore : sameIndentSequenceOpen (adOf p).tokens f.column=true := by
      rw [htok,L4YAML.Proofs.StreamAccum.ValueTail.preprocess_walk hp]; exact hopen
    have hstrict : c≠'-' → f.column<(p.col:Int) := by
      intro h; rcases hcol with hcol|⟨_,hc,_⟩; exact hcol; exact (h hc).elim
    obtain ⟨p',c',hprep,harms⟩ := step_arms hs
    rw [hp] at hprep
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (Except.ok.inj hprep))
    rcases harms with hstruct|hflow|hblock|⟨_,hcontent⟩
    · rw [hstr] at hstruct; cases hstruct
    · rw [dispatchFlow_walk hflow]; exact hbefore
    · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hblock with ⟨hc,hd⟩|⟨hc,hd⟩|⟨hc,hd⟩
      · exact dash_walk hd hbefore
      · rw [deeper_question_walk hd had (by rw [hcoa]; exact hstrict (by rw [hc]; decide))]
        exact hbefore
      · have hready := (bundle_of_prefix path).saved.1.preprocess hp
        have hph := (preprocess_preserves_AllKeysPlaceholderInv _ _ _ hp (bundle_of_prefix path).akpi).1
        have hready' : SavedKey.Ready (adOf p) := by unfold adOf; split <;> exact hready
        have hph' : SimpleKeyPlaceholderInv (adOf p) := by unfold adOf; split <;> exact hph
        rw [scanValue_walk hd had hready' hph']
        have hlt : f.column<((adOf p).col:Int) := by rw [hcoa]; exact hstrict (by rw [hc]; decide)
        have hkey' : (scanValueClearKey (adOf p)).simpleKey.possible=true →
            f.column<((scanValueClearKey (adOf p)).simpleKey.pos.col:Int) := by
          intro hposs
          have hsame := clear_key_same hposs
          rw [hsame,hka] at hposs ⊢
          exact hkey t hblock hc hposs
        rw [if_neg (by omega),if_neg (by intro hh; have := hkey' hh.1; omega)]
        exact hbefore
    · rw [L4YAML.Proofs.StreamAccum.ValueTail.content_walk hcontent]; exact hbefore

lemma interior_segment_walk {i : String} {s t : ScannerState} {f : IndentEntry}
    (path : ScanPrefix i s) (h : KeyInterior f.column s t)
    (hm : f∈s.indents) (hkind : f.isSequence=false)
    (hopen : sameIndentSequenceOpen s.tokens f.column=true) :
    sameIndentSequenceOpen t.tokens f.column=true := by
  induction h with
  | nil => exact hopen
  | cons hs hi ht ih =>
    apply ih (.step path hs) _ (interior_walk_keeps path hs hm hkind hopen hi)
    exact segment_keeps_frame (.cons hs hi (.nil _)) hm

end L4YAML.Tests.Guards.GrammarSequenceJournal
