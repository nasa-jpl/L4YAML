module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleGrammar
public import L4YAML.Proofs.GrammarEquivalence.GrammarAcceptancePlan

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Proofs.FlowSync
open L4YAML.Tests.Guards.GrammarRoleTape
open L4YAML.Tests.Guards.GrammarBracketReplay
namespace L4YAML.Tests.Guards.GrammarRoleNative

def tokenRole (t : YamlToken) : Role :=
  if t.opensFlowEntry then .fresh
  else if isJsonNodeToken t then .json
  else if t.completesFlowValue then .yaml
  else .mid

def nativeRole (s : ScannerState) : Role :=
  (lastRealTokenVal? s.tokens).map tokenRole |>.getD .mid

lemma tokenRole_fresh (t : YamlToken) : tokenRole t = .fresh ↔ t.opensFlowEntry = true := by
  unfold tokenRole
  split <;> simp_all
  repeat' split <;> simp_all

lemma tokenRole_json (t : YamlToken) : tokenRole t = .json ↔ isJsonNodeToken t = true := by
  cases t <;> simp [tokenRole,YamlToken.opensFlowEntry,YamlToken.completesFlowValue,isJsonNodeToken]

lemma tokenRole_complete (t : YamlToken) :
    (tokenRole t = .yaml ∨ tokenRole t = .json) ↔ t.completesFlowValue = true := by
  cases t <;> simp [tokenRole,YamlToken.opensFlowEntry,YamlToken.completesFlowValue,isJsonNodeToken]


lemma role_from_last {s : ScannerState} {t : YamlToken} (h : lastRealTokenVal? s.tokens = some t) :
    nativeRole s = tokenRole t := by simp [nativeRole,h]

lemma role_adjacency_start {s : ScannerState} {c : Char}
    (h : Can s.inFlow .starter (nativeRole s)) :
    scanNextToken_checkFlowAdjacency s c = .ok () := by
  unfold scanNextToken_checkFlowAdjacency
  split
  · rename_i hf
    split
    · rename_i t hlast
      have hr := role_from_last hlast
      rw [hr] at h
      have hn : t.completesFlowValue = false := by
        cases hbad : t.completesFlowValue
        · rfl
        · have hc := (tokenRole_complete t).mpr hbad
          simp [Can,hf] at h
          rcases h with h | h <;> simp_all
      simp [hn]
    · rfl
  · rfl

lemma role_comma_ok {s : ScannerState} (h : nativeRole s ≠ .fresh) : FlowEntryOk s.tokens := by
  intro t ht
  refine ⟨?_,?_,?_⟩ <;> intro hh <;> subst t <;> exact h (role_from_last ht)

lemma role_question_predecessor {s : ScannerState} (h : nativeRole s = .fresh) :
    flowKeyPredecessorOk s = true := by
  unfold flowKeyPredecessorOk
  cases ht : lastRealTokenVal? s.tokens with
  | none => simp [nativeRole,ht] at h
  | some t =>
    have hp := (tokenRole_fresh t).mp ((role_from_last ht).symm.trans h)
    simp [hp]

lemma ordinary_colon_candidate {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hg : GLit ':' q r)
    (hflow : s.inFlow = true) (hfollow : ColonFollow r.chars) :
    isValueCandidate s = true := by
  cases hg with
  | mk rest k =>
    have hp : s.peekAt? 1 = rest.head? := by rw [peekAt_of_corr hc 1]; cases rest <;> rfl
    unfold isValueCandidate
    rw [hp]
    simp [hflow]
    cases rest with
    | nil => simp
    | cons x xs =>
      simp [ColonFollow] at hfollow
      have hgood : isBlankBool x = true ∨ isFlowIndicatorBool x = true := by
        rcases hfollow with rfl | rfl | rfl | rfl | he
        all_goals first | decide | simp [(isFlowIndicator_iff x).mpr he]
      simp [hgood]

lemma role_prepare_preserves {s p : ScannerState} {c : Char}
    (hf : s.inFlow = true) (hr : LastTokenReal s.tokens)
    (h : scanNextToken_preprocess s = .ok (some (p,c))) :
    nativeRole p = nativeRole s := by
  unfold scanNextToken_preprocess at h
  simp only [bind,Except.bind,pure,Except.pure] at h
  split at h
  · cases h
  · rename_i w hw
    have ht := skipToContent_preserves_tokens s w hw
    have hf' : w.inFlow = true := by
      unfold ScannerState.inFlow at *
      rw [skipToContent_preserves_flowLevel s w hw]
      exact hf
    simp [hf'] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i _ hpk
        have he := Prod.mk.inj (Option.some.inj (Except.ok.inj h))
        rcases he with ⟨rfl,rfl⟩
        unfold nativeRole
        rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_tokens,saveSimpleKey_preserves_lastRealTokenVal _ (ht ▸ hr),ht]

open L4YAML.Proofs.ScannerFlowCollection

lemma role_after_push {s t : ScannerState} {tok : YamlToken}
    (h : t.tokens = s.tokens.push { pos := s.currentPos, val := tok })
    (hn : tok ≠ .placeholder) : nativeRole t = tokenRole tok := by
  unfold nativeRole
  rw [h,lastRealTokenVal_push hn]
  rfl

/-- The actual grammar's opening bracket, together with its prior role,
constructs a successful native dispatcher outcome. No successful-step
hypothesis. -/
lemma open_seq_native {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hl : GLit '[' q r)
    (hrole : Can s.inFlow .starter (nativeRole s)) :
    scanNextToken_dispatchFlowIndicators s '[' = .ok (some (scanFlowSequenceStart s)) ∧
      ScannerSurfCorr (scanFlowSequenceStart s) r ∧
      nativeRole (scanFlowSequenceStart s) = .fresh := by
  obtain ⟨hc',ht⟩ := scanFlowSequenceStart_accepts s hc hl
  refine ⟨?_,hc',role_after_push ht (by decide)⟩
  simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,
    role_adjacency_start (c:='[') hrole]

lemma open_map_native {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (hl : GLit '{' q r)
    (hrole : Can s.inFlow .starter (nativeRole s)) :
    scanNextToken_dispatchFlowIndicators s '{' = .ok (some (scanFlowMappingStart s)) ∧
      ScannerSurfCorr (scanFlowMappingStart s) r ∧
      nativeRole (scanFlowMappingStart s) = .fresh := by
  obtain ⟨hc',ht⟩ := scanFlowMappingStart_accepts s hc hl
  refine ⟨?_,hc',role_after_push ht (by decide)⟩
  simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,
    role_adjacency_start (c:='{') hrole]


lemma close_seq_native {s : ScannerState} {q r : SurfPos} {stack : List Bool}
    (hc : ScannerSurfCorr s q) (hl : GLit ']' q r)
    (hs : agrees s (true::stack)) (hf : FlowSync s)
    (hv : validateFlowClose (scanFlowSequenceEnd s) = .ok ()) :
    scanNextToken_dispatchFlowIndicators s ']' = .ok (some (scanFlowSequenceEnd s)) ∧
      ScannerSurfCorr (scanFlowSequenceEnd s) r ∧
      nativeRole (scanFlowSequenceEnd s) = .json := by
  obtain ⟨hc',ht⟩ := scanFlowSequenceEnd_accepts s hc hl
  have hlev := agreesSize hs hf
  have hne : s.flowLevel ≠ 0 := by simp_all
  have htop := agrees_top hs
  refine ⟨?_,hc',role_after_push ht (by decide)⟩
  simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,hne,htop,hv,
    checkFlowAdjacency_ok_of_sepChar (s:=s) (c:=']') (by simp)]

lemma close_map_native {s : ScannerState} {q r : SurfPos} {stack : List Bool}
    (hc : ScannerSurfCorr s q) (hl : GLit '}' q r)
    (hs : agrees s (false::stack)) (hf : FlowSync s)
    (hv : validateFlowClose (scanFlowMappingEnd s) = .ok ()) :
    scanNextToken_dispatchFlowIndicators s '}' = .ok (some (scanFlowMappingEnd s)) ∧
      ScannerSurfCorr (scanFlowMappingEnd s) r ∧
      nativeRole (scanFlowMappingEnd s) = .json := by
  obtain ⟨hc',ht⟩ := scanFlowMappingEnd_accepts s hc hl
  have hlev := agreesSize hs hf
  have hne : s.flowLevel ≠ 0 := by simp_all
  have htop := agrees_top hs
  refine ⟨?_,hc',role_after_push ht (by decide)⟩
  simp [scanNextToken_dispatchFlowIndicators,bind,Except.bind,pure,Except.pure,hne,htop,hv,
    checkFlowAdjacency_ok_of_sepChar (s:=s) (c:='}') (by simp)]



end L4YAML.Tests.Guards.GrammarRoleNative
