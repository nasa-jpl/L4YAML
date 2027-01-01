module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowFollowTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarContextTape
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeDirective
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeNext
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeAnchor
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeAlias
public import L4YAML.Proofs.GrammarEquivalence.GrammarActualStops
public import L4YAML.Proofs.GrammarEquivalence.GrammarTapeTag
public import L4YAML.Proofs.Scanner.StepFacts
public import L4YAML.Proofs.Serialization.TraceOf.BlockScalarStop
public import L4YAML.Proofs.Production.Acceptance.Plain

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.ScalarProduction
open L4YAML.Proofs.Acceptance
namespace L4YAML.Tests.Guards.GrammarPlainAcceptance

lemma safe_flow_bool {c : YamlContext} {ch : Char} (hc : FlowCtx c)
    (h : isNsPlainSafe c ch) : isPlainSafeBool ch true = true := by
  apply (isPlainSafe_iff ch true).2
  rcases hc with rfl | rfl
  all_goals exact ⟨h.1.2.1,h.1.1,h.2,h.1.2.2.1,h.1.2.2.2⟩

lemma flow_first_ok {c : YamlContext} {s m : SurfPos} (hc : FlowCtx c)
    (h : SNsPlainFirst c s m) : PlainFirstOk true s m := by
  cases h with
  | nonIndicator ch rest col hs hi =>
    exact .nonIndicator ch rest col (safe_flow_bool hc hs) (Bool.eq_false_iff.mpr
      (fun h => hi ((isIndicator_iff ch).mp h)))
  | dashSafe ch rest col hs => exact .indicator '-' ch rest col (Or.inl rfl) (safe_flow_bool hc hs)
  | colonSafe ch rest col hs => exact .indicator ':' ch rest col (Or.inr (Or.inr rfl)) (safe_flow_bool hc hs)
  | questionSafe ch rest col hs => exact .indicator '?' ch rest col (Or.inr (Or.inl rfl)) (safe_flow_bool hc hs)

lemma flow_char_ok {c : YamlContext} {b : Bool} {s m : SurfPos} (hc : FlowCtx c)
    (h : SNsPlainChar c s m) : PlainCharOk true b s m := by
  cases h with
  | safe ch rest col hs hn hh => exact .safe b ch rest col (safe_flow_bool hc hs) hn hh
  | colonSafe p ch rest col hs => exact .colonSafe b ch rest col (safe_flow_bool hc hs)

lemma flow_entry_ok {c : YamlContext} {s m : SurfPos} (hc : FlowCtx c)
    (h : SNbNsPlainInLineEntry c s m) (hcol : 1 ≤ s.col) : PlainEntryOk true s m := by
  cases h with
  | mk _ _ hw hch =>
    cases hw with
    | nil => exact .noWhite _ _ (flow_char_ok hc hch)
    | cons _ _ _ hn hr => exact .white _ _ _ (.mk _ _ _ hn hr) (flow_char_ok hc hch)
  | hash _ hl =>
    cases hl
    exact .noWhite _ _ (.hash _ _ (by simp at hcol; omega))

lemma flow_entries_ok {c : YamlContext} {s m : SurfPos} (hc : FlowCtx c)
    (h : GStar (SNbNsPlainInLineEntry c) s m) (hcol : 1 ≤ s.col) :
    GStar (PlainEntryOk true) s m := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ h1 _ ih =>
    exact .cons _ _ _ (flow_entry_ok hc h1 hcol) (ih (pstep_col (PStep.entry (n := 0) h1)))

lemma flow_one_line_ok {c : YamlContext} {s m : SurfPos} (hc : FlowCtx c)
    (h : SNsPlainOneLine c s m) : PlainOneLineOk true s m := by
  cases h with
  | mk _ _ hf hs => exact .mk _ _ _ (flow_first_ok hc hf) (flow_entries_ok hc hs (first_col hf))


lemma lit_stop_ok {p : SurfPos} (h : LitStop p) :
    PlainStopOk true false p.chars := by
  obtain ⟨xs,k⟩ := p
  cases xs with
  | nil => simp [LitStop] at h
  | cons ch r =>
    simp only [LitStop] at h
    rcases h with rfl | rfl | rfl | ⟨rfl,hf⟩
    · simp [PlainStopOk,isFlowIndicatorBool]
    · simp [PlainStopOk,isFlowIndicatorBool]
    · simp [PlainStopOk,isFlowIndicatorBool]
    · cases r with
      | nil => simp [PlainStopOk]
      | cons x xs =>
        simp only [ColonFollow] at hf
        simp only [PlainStopOk,List.head?_cons,true_and]
        refine Or.inr (Or.inl ?_)
        rcases hf with rfl | rfl | rfl | rfl | hf
        all_goals first | exact Or.inl (by decide) | exact Or.inr ((isFlowIndicator_iff x).mpr hf)



end L4YAML.Tests.Guards.GrammarPlainAcceptance
