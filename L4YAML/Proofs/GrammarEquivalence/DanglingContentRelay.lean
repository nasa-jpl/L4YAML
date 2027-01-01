module
public import L4YAML.Proofs.GrammarEquivalence.CrossedPropertyGuard

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.ScannerCorrectness.ScanHelpers
open L4YAML.Proofs.CursorReplay
open L4YAML.Proofs.KeySlot
open L4YAML.Tests.Guards.PropertyOrder
open L4YAML.Tests.Guards.ScannerOrder
open L4YAML.Tests.Guards.FrozenBlockPrefix
open L4YAML.Tests.Guards.AtLevelPropertyGuard
open L4YAML.Tests.Guards.PositionalStepFacts
open L4YAML.Tests.Guards.PositionalStepProofs
namespace L4YAML.Tests.Guards.DanglingContentRelay

lemma step_dangling_gate {s p q : ScannerState} {c : Char}
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hstep : scanNextToken s = .ok (some q)) :
    scanNextToken_checkDanglingNode s p = .ok () := by
  unfold scanNextToken at hstep
  simp only [hpre,bind,Except.bind] at hstep
  cases hcheck : scanNextToken_checkDanglingNode s p with
  | error e => rw [hcheck] at hstep; cases hstep
  | ok u => cases u; rfl

lemma property_park_flags {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (hf : p.inFlow = false)
    (hc : c = '&' ∨ c = '!')
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q) :
    q.inFlow = false ∧ q.needIndentCheck = false ∧ q.simpleKeyAllowed = false ∧
      p.line = q.line ∧ p.col < q.col := by
  have hflow := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hsf : s.inFlow = false := by simpa [ScannerState.inFlow,hflow] using hf
  have hpnic := L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false hsf hpre
  have hadnic : (adOf p).needIndentCheck = p.needIndentCheck := by unfold adOf; split <;> rfl
  have hadline : (adOf p).line = p.line := by unfold adOf; split <;> rfl
  have hadlev : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  have hqf : q.inFlow = false := by unfold ScannerState.inFlow at hf ⊢; rwa [dispatchContent_preserves_flowLevel _ _ _ h,hadlev]
  have hpo := property_offset hpre hc h
  have qpath := ScanPrefix.step path hstep
  obtain ⟨sp,hcorr⟩ := corr_of_prefix qpath
  have hpa := ready_at path hpre
  have hqa := at_of_corr (cursorInv_of_prefix qpath).1 hcorr (cursorInv_of_prefix qpath).2
  have hpast := At.past hpa hqa hpo
  change p.line < q.line ∨ p.line = q.line ∧ p.col < q.col at hpast
  have hpeek := preprocess_peek_eq s p c hpre
  have hpeek' : (adOf p).peek? = some c := by unfold adOf; split <;> exact hpeek
  rcases hc with rfl | rfl
  · obtain ⟨hl,hn⟩ := L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_anchor_line_nic hpeek' h
    have hd := dispatchContent_anchor_simpleKey h
    rw [hadline] at hl
    rw [hadnic,hpnic] at hn
    exact ⟨hqf,hn,hd.2,hl.symm,by omega⟩
  · obtain ⟨hl,hn⟩ := L4YAML.Proofs.PropsRunLineCoupling.dispatchContent_tag_line_nic hpeek' h
    have hd := dispatchContent_tag_simpleKey h
    rw [hadline] at hl
    rw [hadnic,hpnic] at hn
    exact ⟨hqf,hn,hd.2,hl.symm,by omega⟩

/-- A successful ordinary content continuation cannot erase a dangling
property run. The actual preprocessing/dispatch pair is the premise. -/
lemma dangling_property_content {input : String} {s p q : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hstep : scanNextToken s = .ok (some q))
    (hpre : scanNextToken_preprocess s = .ok (some (p,c)))
    (h : scanNextToken_dispatchContent (adOf p) c = .ok q)
    (hf : s.inFlow = false) (hcol : 0 < s.col)
    (hnic : s.needIndentCheck = false) (hska : s.simpleKeyAllowed = false)
    (hp : ∃ k, prevRealIdx? s.tokens s.tokens.size = some k ∧ s.tokens[k]!.val.isNodeProperty = true)
    (hd : danglingNodePos? s ≠ none) :
    danglingNodePos? q ≠ none := by
  obtain ⟨sp,hcorr⟩ := corr_of_prefix path
  have hc : 0 < sp.col := by rw [hcorr.col_eq]; exact hcol
  have hlev := L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel s p c hpre
  have hf' : p.inFlow = false := by simpa [ScannerState.inFlow,hlev] using hf
  have hgate := step_dangling_gate hpre hstep
  have hadtok : (adOf p).tokens = p.tokens := by unfold adOf; split <;> rfl
  have hadind : (adOf p).indents = p.indents := by unfold adOf; split <;> rfl
  have hadflow : (adOf p).inFlow = p.inFlow := by unfold adOf; split <;> rfl
  intro hnone
  by_cases hprop : c = '&' ∨ c = '!'
  · exact hd (propsPark_dangling_of_prop hcorr hpre hf hf' hc hnic hska hgate hp hadtok hadind hadflow hprop h hnone)
  · exact hd (propsPark_dangling_of_body hcorr hpre hf hf' hc hnic hska hgate hp hadtok hadind hadflow
      (fun he => hprop (.inl he)) (fun he => hprop (.inr he)) h hnone)

/-- A deterministic forward prefix of a successful scan leaves a
successful actual scanLoop suffix. No extra EOF or guard assumption. -/
lemma forward_scan_suffix {a b : ScannerState} (h : Forward a b)
    {fuel : Nat} {raw : Array PT} (hs : scanLoop a fuel = .ok raw) :
    ∃ remaining, scanLoop b remaining = .ok raw := by
  induction h generalizing fuel with
  | refl => exact ⟨fuel,hs⟩
  | cons hstep _ ih =>
    cases fuel with
    | zero => simp [scanLoop] at hs
    | succ n =>
      unfold scanLoop at hs
      rw [hstep] at hs
      simp at hs
      exact ih hs

lemma actual_scan_suffix {input : String} {s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (hs : scan input = .ok raw) :
    ∃ remaining, scanLoop s remaining = .ok raw :=
  forward_scan_suffix (prefix_forward path) hs

/-- A dangling property site in a successful scan must have a later
successful step. The last guard is not an optional diagnostic. -/
lemma dangling_must_continue {input : String} {s : ScannerState} {raw : Array PT}
    (path : ScanPrefix input s) (hs : scan input = .ok raw)
    (hd : danglingNodePos? s ≠ none) :
    ∃ p q c, scanNextToken_preprocess s = .ok (some (p,c)) ∧
      scanNextToken s = .ok (some q) ∧ p.simpleKeyAllowed = false := by
  obtain ⟨fuel,hf⟩ := actual_scan_suffix path hs
  cases fuel with
  | zero => simp [scanLoop] at hf
  | succ n =>
    cases hn : scanNextToken s with
    | error e => simp [scanLoop,hn] at hf
    | ok o =>
      cases o with
      | none => exact (dangling_no_final_scan hd hn hf).elim
      | some q =>
        obtain ⟨p,c,hpre,_⟩ := step_arms hn
        exact ⟨p,q,c,hpre,rfl,successful_dangling_next hd hpre hn⟩

end L4YAML.Tests.Guards.DanglingContentRelay
