module
public import L4YAML.Proofs.GrammarEquivalence.FutureKeyOrigin

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScalarWalkColFloor
open L4YAML.Proofs.PropsRunLineCoupling L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.CloseKeyRoute L4YAML.Tests.Guards.TraceIndicatorRoute
namespace L4YAML.Tests.Guards.InheritedPropertyGate

/-- The actual saved key of a nonfresh landing was already present at the
preceding scanner cursor, on its line, with the stack kept. -/
lemma inherited_prep_origin {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hPoss : p.simpleKey.possible = true) (hLine : p.simpleKey.pos.line = p.line)
    (hFresh : p.simpleKey.pos.offset ≠ p.offset)
    (hnb : ¬ (p.col = 0 ∧ atDocumentBoundary p = true)) :
    p.simpleKey = s.simpleKey ∧ p.line = s.line ∧
    p.indents = s.indents ∧ p.simpleKeyAllowed = false ∧ s.simpleKeyAllowed = false ∧
    p.currentIndent < (p.col : Int) ∧ s.simpleKey.possible = true ∧ s.simpleKey.pos.line = s.line := by
  have hnf : p.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have hk : p.simpleKey = s.simpleKey := by
    rcases preprocess_some_savedKey_shape hp with h | h
    · exact (hFresh (by rw [h.2]; rfl)).elim
    · exact h
  have hposS : s.simpleKey.possible = true := hk ▸ hPoss
  have hbehind := (bundle_of_prefix path).cf.key hposS
  unfold L4YAML.Proofs.ColFloor.Behind at hbehind
  have hle := preprocess_line_ge hp
  have hkl : s.simpleKey.pos.line = p.line := by rw [← hk]; exact hLine
  have hl : p.line = s.line := by omega
  have hflag : p.simpleKeyAllowed = false := by
    cases ha : p.simpleKeyAllowed with
    | false => rfl
    | true =>
      have hf := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hp (bundle_of_prefix path).lkt (bundle_of_prefix path).cf).2.2.2 hnf ha
      exact (hFresh (by rw [hf]; rfl)).elim
  have hflagS : s.simpleKeyAllowed = false := by
    cases hs : s.simpleKeyAllowed with
    | false => rfl
    | true =>
      have h := preprocess_simpleKeyAllowed_mono hs hp
      rw [hflag] at h; cases h
  have hr : p.currentIndent < (p.col : Int) := by
    by_cases hr : p.currentIndent < (p.col : Int)
    · exact hr
    · exact (hFresh (by rw [left_preprocess_fresh path h0 hp (by omega)]; rfl)).elim
  have hkeep := (preprocess_indents_or_underIndent (h_nb := hnb) hp).resolve_right (by omega)
  exact ⟨hk,hl,hkeep,hflag,hflagS,hr,hposS,by omega⟩

/-- The actual live-key follower, at a nonfresh landing, must be a property
on the current line or the colon itself. This is the global scanner key
invariant, not an assumption about a lexical token family. -/
lemma inherited_prep_property_or_colon {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (h0 : s.flowLevel = 0)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hPoss : p.simpleKey.possible = true) (hLine : p.simpleKey.pos.line = p.line)
    (hFresh : p.simpleKey.pos.offset ≠ p.offset)
    (hnb : ¬ (p.col = 0 ∧ atDocumentBoundary p = true))
    (hWs : isWhiteSpaceBool c = false) (hBr : isLineBreakBool c = false)
    (hHash : c ≠ '#') (hPrint : isPrintableBool c = true) (hBom : c ≠ '\uFEFF') :
    lastTokenIsNodePropertyOnLine p.tokens p.line = true ∨ c = ':' := by
  have hnf : p.inFlow = false := by unfold ScannerState.inFlow; rw [preprocess_preserves_flowLevel _ _ _ hp,h0]; rfl
  have ⟨_,_,_,hflag,_,_,_,_⟩ := inherited_prep_origin path h0 hp hPoss hLine hFresh hnb
  have hlkt := (L4YAML.Proofs.ColFloor.preprocess_LiveKeyTop hp (bundle_of_prefix path).lkt
    (bundle_of_prefix path).cf).1 hPoss hLine
  rcases hlkt with hf | ⟨_,hfollow⟩
  · exact (hFresh (by rw [hf]; rfl)).elim
  have hPeek := preprocess_some_peek hp
  have hskip := skipWhitespace_eq_of_not_ws hPeek hWs
  rcases hfollow hnf with hProp | ⟨_,_,_,_,hAllowed⟩ | hnone | ⟨d,hd,hwhy⟩
  · exact .inl hProp
  · rw [hflag] at hAllowed; cases hAllowed
  · rw [hskip,hPeek] at hnone; cases hnone
  · rw [hskip,hPeek] at hd
    obtain rfl := Option.some.inj hd
    rcases hwhy with h | h | h | h | h
    · exact .inr h
    · exact (hHash h).elim
    · rw [hBr] at h; cases h
    · rw [hPrint] at h; cases h
    · exact (hBom h).elim

/-- The bounded property reading survives a kept preprocessing. -/
lemma propLast_of_kept_property {input : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix input s) (hdp : p.directivesPresent = false)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (hkeep : p.indents = s.indents)
    (hProp : lastTokenIsNodePropertyOnLine p.tokens p.line = true) : PropLast s := by
  have hsDir : s.directivesPresent = false := by
    rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hp]
    exact hdp
  have hr := lastReal_of_prefix path hsDir
  have he : lastRealToken? p.tokens = lastRealToken? s.tokens := by
    rcases preprocess_tokens_of_indents_eq hp hkeep with he | ⟨a,ha,he⟩
    · rw [he]
    · rw [he,lastRealToken_push_two_ph_of_real ha ha hr]
  unfold lastTokenIsNodePropertyOnLine at hProp
  rw [he,lastRealToken_of_real hr] at hProp
  have hsize : 0 < s.tokens.size := hr.1
  have hb : s.tokens.back? = some s.tokens[s.tokens.size-1]! := by
    rw [Array.back?_eq_getElem?,Array.getElem?_eq_getElem (by omega),getElem!_pos _ _ (by omega)]
  simp only [Bool.and_eq_true] at hProp
  exact ⟨_,hb,hProp.1⟩

end L4YAML.Tests.Guards.InheritedPropertyGate
