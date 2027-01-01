module
public import L4YAML.Proofs.GrammarEquivalence.LiveRootReservation

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.IndentStackBase
open L4YAML.Proofs.PendingKeySound
open L4YAML.Proofs.CloseStaleExplicitKey
open L4YAML.Proofs.EntryBoundaryLayout
open L4YAML.Proofs.PreprocessIndentStable
open L4YAML.Proofs.StreamShape
open L4YAML.Tests.Guards.LiveRootReservation
open L4YAML.Tests.Guards.RootBlockExit
open L4YAML.Tests.Guards.PreRootBlockEnd
open L4YAML.Tests.Guards.RootAtomNext
namespace L4YAML.Tests.Guards.RootAtomColon

lemma sentinel_no_explicit {p : ScannerState}
    (hb : SentinelBase p) (hs : Sound p) (hsize : p.indents.size ≤ 1)
    (hf : p.flowLevel = 0) : p.explicitKeyLine = none := by
  apply explicitKeyLine_none_of_noMarks hs hf
  intro i l h
  have hi : i < p.pendingKeys.size := by
    by_cases he : i < p.pendingKeys.size
    · exact he
    rw [Array.getElem?_eq_none (by omega)] at h
    cases h
  have hsz := hs.slots.1
  have hi0 : i = 0 := by omega
  subst i
  obtain ⟨c,hc,hge⟩ := hs.slots.2 0 l h
  have hh : p.indentColumns[0]? = some (-1) := by
    unfold ScannerState.indentColumns
    rw [Array.getElem?_map,show p.indents[0]? = some {column := -1,isSequence:=false} from hb]
    rfl
  rw [hh] at hc
  have he := Option.some.inj hc
  omega

lemma stale_root_pre_tokens {s p : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hb : s.indents.size ≤ 1) (hflag : p.simpleKeyAllowed = false) :
    p.tokens = s.tokens := by
  obtain ⟨u,skip,hsk,hsave,hcases⟩ := preprocess_save_elim hpre
  have htok := skipToContent_preserves_tokens s skip hsk
  have hind := L4YAML.Proofs.PreprocessIndentStable.skipToContent_preserves_indents s skip hsk
  have hu : u.tokens = s.tokens := by
    rcases hcases with rfl | rfl
    · exact htok
    · have he : unwindIndents skip (skip.col : Int) = skip :=
        unwindIndents_of_size_le_one (by rwa [hind])
      change (unwindIndents skip (skip.col : Int)).tokens = s.tokens
      rw [he]; exact htok
  have hual : u.simpleKeyAllowed = false := by
    rw [hsave,closeStaleExplicitKey_simpleKeyAllowed,saveSimpleKey_allowed] at hflag
    exact hflag
  rw [hsave,closeStaleExplicitKey_tokens]
  unfold saveSimpleKey
  split
  · exact hu
  · rw [ite_eq_right (by simp [hual])]
    exact hu

/-- When a completed root atom is actually followed by a value colon,
the saved key's reserved map opener is installed before that atom.
Hence the atom's old terminal cut has positive block depth afterwards:
it cannot be the root endpoint in the final token stream. -/
lemma root_atom_colon_changes_depth {input : String} {s p q : ScannerState}
    (path : ScanPrefix input s)
    (hpre : scanNextToken_preprocess s = .ok (some (p,':')))
    (hstep : scanNextToken s = .ok (some q))
    (hval : scanValue (adOf p) = .ok q)
    (hbase : s.indents.size ≤ 1) (hf : s.flowLevel = 0)
    (hnode : NodeLast s) (hd : p.directivesPresent = false)
    (hflag : p.simpleKeyAllowed = false) :
    df q.tokens 0 s.tokens.size = 1 := by
  have hpt := stale_root_pre_tokens hpre hbase hflag
  have hpi := (preprocess_lastRealTokenVal_of_indents_le_one hbase hnode.completedTail.1.1 hpre).2
  have hpbase : p.indents.size ≤ 1 := by rwa [hpi]
  have hS := scanBundle_of_prefix path
  have hpb := preprocess_base hpre hS.base
  have hsound := L4YAML.Proofs.PendingKeySound.preprocess_sound hpre hS.sound hS.mono
  have hpf : p.flowLevel = 0 := (preprocess_preserves_flowLevel s p ':' hpre).trans hf
  have hek := sentinel_no_explicit hpb hsound hpbase hpf
  have hpk := base_prepared (live_base_of_prefix path) hpre hd hpf
  have hadk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadind : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> simp [ScannerState.inFlow,hpf]
  have hadek : (adOf p).explicitKeyLine = none := by unfold adOf; split <;> exact hek
  have hclear := scanValueClearKey_id_of_ek_none hadek
  have hci : (adOf p).currentIndent = -1 := by
    rw [currentIndent_of_indents_eq hadind]
    exact hpb.currentIndent_of_size_le_one hpbase
  have hgt : ((adOf p).simpleKey.pos.col : Int) > (adOf p).currentIndent := by rw [hci]; omega
  have hposs : (adOf p).simpleKey.possible = true := by rwa [hadk]
  have hqi := L4YAML.Proofs.StreamAccum.ValueTail.scanValue_indents_eq hval
  rw [hclear] at hqi
  unfold scanValuePrepare at hqi
  simp [hposs,hadf,hgt,hadind] at hqi
  have hpsize : p.indents.size = 1 := by
    have := hpb.size_pos; omega
  have hqsz : q.indents.size = 2 := by rw [hqi,Array.size_push,hpsize]
  have hcut := actual_cut_depth (ScanPrefix.step path hstep)
  rw [hqsz] at hcut
  have hqt := L4YAML.Proofs.StreamAccum.ValueTail.scanValue_tokens _ _ hval
  rw [hclear] at hqt
  unfold scanValuePrepare at hqt
  simp [hposs,hadf,hgt,ScannerState.emit] at hqt
  have hsize : q.tokens.size = s.tokens.size+1 := by rw [hqt]; simp [hadtok,hpt]
  have hlast : (q.tokens[s.tokens.size]'(by omega)).val = .value := by
    rw [←getElem!_pos q.tokens _ (by omega),hqt]
    have he : (((adOf p).tokens.setIfInBounds (adOf p).simpleKey.tokenIndex
      ⟨(adOf p).simpleKey.pos,.blockMappingStart,(adOf p).simpleKey.pos⟩).setIfInBounds
      ((adOf p).simpleKey.tokenIndex+1) ⟨(adOf p).simpleKey.pos,.key,(adOf p).simpleKey.pos⟩).size = s.tokens.size := by simp [hadtok,hpt]
    rw [←he,push_getElem!_top]
  rw [hsize,df_step_token _ _ (by omega),hlast] at hcut
  simp [L4YAML.Proofs.StreamShape.wt] at hcut
  omega

end L4YAML.Tests.Guards.RootAtomColon
