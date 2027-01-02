module
public import L4YAML.Proofs.GrammarEquivalence.CompletedParkFacts

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.PendingKeySound
open L4YAML.Proofs.PendingKeysStable
open L4YAML.Tests.Guards.PendingLineOrigin
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.CompletedParkFacts
open L4YAML.Tests.Guards.CompletedDanglingColon
open L4YAML.Tests.Guards.DanglingStepCases
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.CrossedPropertyGuard
namespace L4YAML.Tests.Guards.CompletedGapRefutation

lemma ready_no_mark_explicit {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) {l : Nat} (h : NoMarkAt s l) :
    p.explicitKeyLine ≠ some l := by
  intro he
  have hS := scanBundle_of_prefix path
  have hsp := preprocess_sound hpre hS.sound hS.mono
  have hreg := hsp.reg ((inFlow_false_iff p).1 hf)
  have hreg' : PendingKeys.innermost p.indentColumns p.pendingKeys = (some l,p.explicitKeyCol) := by
    rw [he,innermostPendingKey_eq] at hreg; exact hreg.symm
  obtain ⟨i,hi,hmark,hc'⟩ := innermost_some_mem _ _ _ _ hreg'
  obtain ⟨col,hcolEq,hcolNN⟩ := hsp.slots.2 i l hmark
  rw [indentColumns_getElem?] at hcolEq
  obtain ⟨e,he',_⟩ := Option.map_eq_some_iff.mp hcolEq
  exact h i e (preprocess_marks hpre i e l ⟨hsp.slots.1,he',hmark⟩)

/-- The completed dangling node has no successful scan continuation
when its filled key's reserved slot remains a placeholder in the final
raw output. This holds even for multiline scalar/flow bodies. -/
lemma completed_gap_refuted {input : String} {s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (hs : scan input = .ok raw)
    (hpark : CompletedPark s) (hd : danglingNodePos? s ≠ none)
    (hkey : s.simpleKey.possible = true)
    (hoff : s.simpleKey.pos.offset < s.offset)
    (hmark : NoMarkAt s s.simpleKey.pos.line)
    (hbound : s.simpleKey.tokenIndex+1 < s.tokens.size)
    (hgap : raw[s.simpleKey.tokenIndex+1]!.val = .placeholder) : False := by
  obtain ⟨hf,hcol,hnic,hska,hr,⟨t,ht,htc⟩,hrest⟩ := hpark
  obtain ⟨p,q,c,hpre,hstep,hflag⟩ := dangling_must_continue path hs hd
  obtain ⟨hline,hc,htok,hind,hsk,hpf⟩ := dangling_stale_landing path hstep hpre hf hcol hnic hska hr hd
  obtain ⟨rfl,hval⟩ := completed_rest_stop_next_colon path hstep hpre hf hcol hnic hska hr hd ht htc hrest
  have hpm := ready_no_mark_explicit path hpre hpf hmark
  have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  have hadek : (adOf p).explicitKeyLine = p.explicitKeyLine := by unfold adOf; split <;> rfl
  have hado : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hpf
  have hposs : (adOf p).simpleKey.possible = true := by rw [hadsk,hsk]; exact hkey
  have hpo : (adOf p).simpleKey.pos.offset < (adOf p).offset := by
    rw [hadsk,hsk,hado]
    have := preprocess_offset_ge s p ':' hpre
    omega
  have hmark' : (adOf p).explicitKeyLine ≠ some (adOf p).simpleKey.pos.line := by
    rw [hadek,hadsk,hsk]
    exact hpm
  have hclear := no_mark_clear_keeps hposs hpo hmark'
  have hb : (adOf p).simpleKey.tokenIndex+1 < (adOf p).tokens.size := by
    rw [hadsk,hsk,hadtok,htok]; exact hbound
  have hqkey := resolved_key_token hval hadf hclear hb
  rw [hadsk,hsk] at hqkey
  have hqpath : ScanPrefix input q := .step path hstep
  obtain ⟨remaining,hscan⟩ := actual_scan_suffix hqpath hs
  obtain ⟨end_,E,hpath,hnstep,hraw,hE⟩ := scanLoop_end _ _ _ hqpath hscan
  -- scanLoop_end gives the final scanner state; recover its tail from
  -- determinism and the strictly increasing token/offset path.
  have hprefix : end_.tokens.toList <+: raw.toList := ⟨E,hraw.symm⟩
  have htail : L4YAML.Tests.Guards.FrozenBlockPrefix.Tail q end_ := by
    rcases L4YAML.Tests.Guards.ScannerOrder.prefix_comparable hqpath hpath with he | he
    · exact he.tail
    · cases he with
      | refl => exact .refl
      | cons he _ => rw [hnstep] at he; cases he
  have he := exact_trans (tail_exact hqpath htail).2 (prefix_exact hprefix)
  let i := s.simpleKey.tokenIndex+1
  have hi : i < q.tokens.size := by
    by_cases hh : i < q.tokens.size
    · exact hh
    · rw [Array.getElem?_eq_none (by omega : q.tokens.size ≤ s.simpleKey.tokenIndex+1)] at hqkey
      cases hqkey
  have hir : i < raw.size := by obtain ⟨hsize,_⟩ := he; omega
  have hv : q.tokens[i].val = .key := by
    change q.tokens[i]? = _ at hqkey
    rw [Array.getElem?_eq_getElem hi] at hqkey
    rw [Option.some.inj hqkey]
  change raw[i]!.val = .placeholder at hgap
  rw [getElem!_pos raw i hir] at hgap
  rcases he.2 i hi with hsame | ⟨hph,_⟩
  · rw [hsame,hv] at hgap; cases hgap
  · rw [hv] at hph; cases hph

end L4YAML.Tests.Guards.CompletedGapRefutation
