module
public import L4YAML.Proofs.Production.Acceptance.Quoted
public import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.CouplingBridge
namespace L4YAML.Tests.Guards.GrammarOuterTrailing

def TrailingEnd (q : SurfPos) : Prop := 0 < q.col → TrailingOk q.chars

def OuterEnd (mode : Bool) (q : SurfPos) : Prop :=
  mode = false → TrailingEnd q

lemma whites_drop {s m : SurfPos} (h : GStar SSWhite s m) :
    s.chars.dropWhile (fun c => c == ' ' || c == '\t') =
      m.chars.dropWhile (fun c => c == ' ' || c == '\t') := by
  induction h with
  | nil => rfl
  | cons _ _ _ h1 _ ih => cases h1 <;> simp [List.dropWhile_cons,ih]

lemma whites_trailing {s m : SurfPos} (h : GStar SSWhite s m) :
    TrailingOk m.chars → TrailingOk s.chars := by
  unfold TrailingOk
  rw [whites_drop h]
  intro hh; exact hh

lemma inline_trailing {s m : SurfPos} (h : GOpt SSeparateInLine s m)
    (hm : TrailingEnd m) : TrailingEnd s := by
  intro hc
  have hcol := sepInLine_col h
  exact whites_trailing (GOpt_sepInLine_to_gstar h) (hm (by omega))

lemma sbcomment_trailing {s m : SurfPos} (h : SBComment s m) : TrailingOk s.chars := by
  cases h with
  | eof => simp [TrailingOk]
  | «break» => cases ‹SBBreak s m› <;> simp [TrailingOk,isLineBreakProp,isLineFeedProp,isCarriageReturnProp]

lemma ssbcomment_trailing {s m : SurfPos} (h : SSBComment s m) : TrailingOk s.chars := by
  cases h with
  | noSep _ h => exact sbcomment_trailing h
  | withSep _ _ _ hs hc hb =>
    have hw := GOpt_sepInLine_to_gstar (.some _ _ hs)
    apply whites_trailing hw
    cases hc with
    | none => exact sbcomment_trailing hb
    | some _ h => cases h; simp [TrailingOk]

lemma sslcomments_trailing {s m : SurfPos} (h : SSLComments s m) : TrailingEnd s := by
  intro hc
  cases h with
  | withComment _ _ _ hs _ => exact ssbcomment_trailing hs
  | startOfLine _ _ _ => simp at hc

lemma colon_trailing {s m : SurfPos} (h : GLit ':' s m) : TrailingEnd s := by
  intro _
  cases h
  simp [TrailingOk]

lemma keyfollow_trailing {s : SurfPos} (h : KeyFollow s) : TrailingEnd s := by
  obtain ⟨t,hs,hc⟩ := h
  obtain ⟨rest,k,rfl,_⟩ := colonAt_shape hc
  exact inline_trailing hs (colon_trailing (.mk rest k))

lemma validateFlowClose_from_trailing {s : ScannerState} {q : SurfPos}
    (hc : ScannerSurfCorr s q) (h : TrailingOk q.chars) : validateFlowClose s = .ok () := by
  by_cases hz : s.flowLevel = 0
  · obtain ⟨rest,k⟩ := q
    have ht := validateTrailingContent_accepts s rest k hc h
    unfold validateFlowClose
    simp only [hz,beq_self_eq_true,ite_true]
    exact ht
  · simp [validateFlowClose,hz,pure,Except.pure]

end L4YAML.Tests.Guards.GrammarOuterTrailing
