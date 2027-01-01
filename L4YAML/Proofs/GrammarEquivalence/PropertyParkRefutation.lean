module
public import L4YAML.Proofs.GrammarEquivalence.FlowGapRefutation

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.IndentReplay
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
open L4YAML.Tests.Guards.TokenLines
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.ValueProducerOrigin
open L4YAML.Tests.Guards.ImplicitValueGate
open L4YAML.Tests.Guards.CrossedPropertyGuard
open L4YAML.Tests.Guards.PropertyOrder
open L4YAML.Tests.Guards.DanglingContentRelay
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.DanglingStepCases
open L4YAML.Tests.Guards.ReservationMarks
open L4YAML.Tests.Guards.CompletedParkFacts
open L4YAML.Tests.Guards.CompletedGapRefutation
open L4YAML.Tests.Guards.FlowGapRefutation
namespace L4YAML.Tests.Guards.PropertyParkRefutation

def PropertyPark (s : ScannerState) : Prop :=
  s.inFlow = false ∧ 0 < s.col ∧ s.needIndentCheck = false ∧
  s.simpleKeyAllowed = false ∧ LastTokenReal s.tokens ∧
  PropLast s ∧ (∃ t, lastRealToken? s.tokens = some t ∧
    t.val.isNodeProperty = true ∧ t.pos.line = s.line)

lemma property_park_actual {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false) (hc : c = '&' ∨ c = '!')
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q) : PropertyPark q := by
  obtain ⟨hqf,hqn,hska,hl,hcol⟩ := property_park_flags path hstep hpre hf hc h
  obtain ⟨v,hv,htok⟩ := dispatchContent_tokens_push_prop h hc
  have hn : v ≠ .placeholder := by intro he; rw [he] at hv; cases hv
  have hr : LastTokenReal q.tokens := by rw [htok]; exact lastTokenReal_push hn
  have hprop : PropLast q := propLast_of_prop h hc
  let t : PT := ⟨(adOf p).currentPos,v,(adOf p).currentPos⟩
  have hlast : lastRealToken? q.tokens = some t := by
    rw [htok]
    unfold lastRealToken?
    simp [Array.size_push,push_getElem!_top,hn,t]
  have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  exact ⟨hqf,by omega,hqn,hska,hr,hprop,t,hlast,hv,by change (adOf p).line = q.line; rwa [hadline]⟩

/-- A live key's unresolved final slot rules out a successful continuation
from a dangling property. The finite induction is on actual scan fuel,
not on a guessed grammar derivation or bounded corpus. -/
lemma property_park_gap_refuted {input : String} {raw : Array PT} {s : ScannerState}
    (path : ScanPrefix input s) (hpark : PropertyPark s) (hd : danglingNodePos? s ≠ none)
    (hkey : s.simpleKey.possible = true) (hoff : s.simpleKey.pos.offset < s.offset)
    (hmark : NoMarkAt s s.simpleKey.pos.line)
    (hbound : s.simpleKey.tokenIndex+1 < s.tokens.size)
    (hgap : raw[s.simpleKey.tokenIndex+1]!.val = .placeholder)
    (hfull : scan input = .ok raw)
    (fuel : Nat) (hs : scanLoop s fuel = .ok raw) : False := by
  induction fuel generalizing s with
  | zero => simp [scanLoop] at hs
  | succ n ih =>
    obtain ⟨hf,hcol,hnic,hska,hr,hprop,⟨t,ht,htp,htl⟩⟩ := hpark
    cases hstep : scanNextToken s with
    | error e => simp [scanLoop,hstep] at hs
    | ok o =>
      cases o with
      | none => exact dangling_no_final_scan hd hstep hs
      | some q =>
        have htail : scanLoop q n = .ok raw := by simpa [scanLoop,hstep] using hs
        obtain ⟨p,c,hpre,_⟩ := step_arms hstep
        obtain ⟨hline,hc,htok,hind,hsk,hpf⟩ :=
          dangling_stale_landing path hstep hpre hf hcol hnic hska hr hd
        have hadsk : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
        have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
        have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
        have hadf : (adOf p).inFlow = false := by unfold adOf; split <;> exact hpf
        have hpcol : 0 < p.col := by omega
        have hqpath : ScanPrefix input q := .step path hstep
        have hpLast : lastTokenIsNodePropertyOnLine (adOf p).tokens (adOf p).line = true := by
          rw [hadtok,htok,hadline,hline]
          exact L4YAML.Proofs.PropsRunLineCoupling.lastTokenIsNodePropertyOnLine_of_last ht htp htl
        have hmarkq := hmark.transport (step_marks_without_block_key path hstep hpre (by
          intro _ r h
          have hh := scanKey_ok_sameLine_false h hadf
          simp [hpLast] at hh))
        have hposp : p.simpleKey.pos.offset < p.offset := by
          rw [hsk]; have := preprocess_offset_ge s p c hpre; omega
        rcases dangling_property_next_cases path hstep hpre hf hcol hnic hska hr hd ht htp htl with hccontent | ⟨hbr,hflow⟩ | ⟨rfl,hval⟩
        · have hprev : ∃ k, prevRealIdx? s.tokens s.tokens.size = some k ∧ s.tokens[k]!.val.isNodeProperty = true := by
            obtain ⟨v,hv,hvp⟩ := hprop
            obtain ⟨ts,v',he⟩ := Array.eq_push_of_size_ne_zero (xs:=s.tokens) (by
              intro hh; rw [Array.eq_empty_of_size_eq_zero hh] at hv; cases hv)
            rw [he,Array.back?_push] at hv
            obtain rfl := Option.some.inj hv
            have hne : v'.val ≠ .placeholder := by intro e; rw [e] at hvp; cases hvp
            exact ⟨ts.size,by rw [he,Array.size_push]; exact prevRealIdx?_push_top hne,
              by rw [he,push_getElem!_top]; exact hvp⟩
          have hdq := dangling_property_content path hstep hpre hccontent hf hcol hnic hska hprev hd
          by_cases hp : c = '&' ∨ c = '!'
          · have hqpark := property_park_actual path hstep hpre hpf hp hccontent
            have hqkey : q.simpleKey = s.simpleKey := by
              rcases hp with rfl | rfl
              · exact (dispatchContent_anchor_simpleKey hccontent).1.trans (hadsk.trans hsk)
              · exact (dispatchContent_tag_simpleKey hccontent).1.trans (hadsk.trans hsk)
            have hsz := (step_depth path hstep).1
            rw [←hqkey] at hkey hmarkq hbound hgap hoff
            have hoff' : q.simpleKey.pos.offset < q.offset := by have := scanNextToken_progress _ _ hstep; omega
            exact ih hqpath hqpark hdq hkey hoff' hmarkq (by omega) hgap htail
          · have hnicp : p.needIndentCheck = false := by
              exact L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false hf hpre
            obtain ⟨hqpark,hqpos,hqidx,hqposs⟩ :=
              body_completed_park path hstep hpre hccontent hpf hpcol hnicp
                (fun e => hp (.inl e)) (fun e => hp (.inr e)) hfull hdq
            rw [hsk] at hqpos hqidx hqposs
            have hqkey : q.simpleKey.possible = true := hqposs.trans hkey
            have hoff' : q.simpleKey.pos.offset < q.offset := by
              rw [hqpos]; have := scanNextToken_progress _ _ hstep; omega
            have hqmark : NoMarkAt q q.simpleKey.pos.line := by rw [hqpos]; exact hmarkq
            have hqbound : q.simpleKey.tokenIndex+1 < q.tokens.size := by
              rw [hqidx]; have := (step_depth path hstep).1; omega
            have hqgap : raw[q.simpleKey.tokenIndex+1]!.val = .placeholder := by rwa [hqidx]
            exact completed_gap_refuted hqpath hfull hqpark hdq hqkey hoff' hqmark hqbound hqgap
        · exact flow_gap_refuted path hstep hpre hflow hbr hf hcol hnic hska hr hprop hd hkey hoff hmark hbound hgap hfull
        · have hposs : (adOf p).simpleKey.possible = true := by rw [hadsk,hsk]; exact hkey
          have hado : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
          have hpo : (adOf p).simpleKey.pos.offset < (adOf p).offset := by rw [hadsk,hado]; exact hposp
          have hpm := ready_no_mark_explicit path hpre hpf hmark
          have hadek : (adOf p).explicitKeyLine = p.explicitKeyLine := by unfold adOf; split <;> rfl
          have hmark' : (adOf p).explicitKeyLine ≠ some (adOf p).simpleKey.pos.line := by rw [hadek,hadsk,hsk]; exact hpm
          have hclear := no_mark_clear_keeps hposs hpo hmark'
          have hb : (adOf p).simpleKey.tokenIndex+1 < (adOf p).tokens.size := by rw [hadsk,hsk,hadtok,htok]; exact hbound
          have hqkey := resolved_key_token hval hadf hclear hb
          rw [hadsk,hsk] at hqkey
          obtain ⟨end_,E,hpath,hnstep,hraw,hE⟩ := scanLoop_end _ _ _ hqpath htail
          have hprefix : end_.tokens.toList <+: raw.toList := ⟨E,hraw.symm⟩
          have ht : Tail q end_ := by
            rcases prefix_comparable hqpath hpath with he | he
            · exact he.tail
            · cases he with
              | refl => exact .refl
              | cons he _ => rw [hnstep] at he; cases he
          have he := exact_trans (tail_exact hqpath ht).2 (prefix_exact hprefix)
          let i := s.simpleKey.tokenIndex+1
          have hi : i < q.tokens.size := by
            by_cases hh : i < q.tokens.size
            · exact hh
            · rw [Array.getElem?_eq_none (by omega : q.tokens.size ≤ s.simpleKey.tokenIndex+1)] at hqkey
              cases hqkey
          have hir : i < raw.size := by obtain ⟨hsz,_⟩ := he; omega
          have hv : q.tokens[i].val = .key := by
            change q.tokens[i]? = _ at hqkey
            rw [Array.getElem?_eq_getElem hi] at hqkey
            rw [Option.some.inj hqkey]
          change raw[i]!.val = .placeholder at hgap
          rw [getElem!_pos raw i hir] at hgap
          rcases he.2 i hi with hsame | ⟨hph,_⟩
          · rw [hsame,hv] at hgap; cases hgap
          · rw [hv] at hph; cases hph

end L4YAML.Tests.Guards.PropertyParkRefutation
