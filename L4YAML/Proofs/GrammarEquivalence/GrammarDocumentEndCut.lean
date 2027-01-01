module
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.FlowPlainExactMarker
public import L4YAML.Proofs.GrammarEquivalence.FlowCommentTypedStop
public import L4YAML.Proofs.GrammarEquivalence.GrammarNormalizedFold
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarSourceTapeSpan
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedFlowSeek
public import L4YAML.Proofs.GrammarEquivalence.GrammarDualFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarExplicitOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarOriginAlignment
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedQuestionAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarTrackedFlowAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarPlainDispatchAccept
public import L4YAML.Proofs.GrammarEquivalence.GrammarNativeLanding
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedColonCut
public import L4YAML.Proofs.GrammarEquivalence.GrammarOwnedFlowSeek
public import L4YAML.Proofs.GrammarEquivalence.GrammarDualFlowAccept

@[expose] public section

open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarRoleTape (Role Read Action Need)
open L4YAML.Tests.Guards.GrammarSignificant (Significant)
open L4YAML.Tests.Guards.GrammarOwnedColonTape (Tape)
open L4YAML.Tests.Guards.GrammarTrackedSpanTape (Origin)
open L4YAML.Tests.Guards.GrammarSourceTapeSpan

open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
namespace L4YAML.Tests.Guards.GrammarDocumentEndCut

lemma plain_one_strict {c : YamlContext} {q r : SurfPos}
    (h : SNsPlainOneLine c q r) : r.chars.length < q.chars.length := by
  cases h with
  | mk _ a hf hs =>
    have hle := (gstar_suffix (fun _ _ h => snbNsPlainInLineEntry_suffix h) hs).length_le
    cases hf <;> simp_all <;> omega

lemma plain_multi_strict {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SNsPlainMultiLine n c q r) : r.chars.length < q.chars.length := by
  cases h with
  | mk _ _ ho hs =>
    have hlt := plain_one_strict ho
    have hle := (gstar_suffix (fun _ _ h => ssNsPlainNextLine_suffix h) hs).length_le
    omega

lemma plain_strict_any {n : Nat} {c : YamlContext} {q r : SurfPos}
    (h : SNsPlain n c q r) : r.chars.length < q.chars.length := by
  cases c <;> first | exact plain_multi_strict h | exact plain_one_strict h

/-- At a real in-flow source fragment there is a strict source advance.
Outside-only zero-width pieces cannot be selected inside flow. -/
lemma read_flow_progress {q r : SurfPos} {u : Role} {act : Action}
    (h : Read true q r act) (hn : Need true u act) (hs : act ≠ .trivia) :
    r.chars.length < q.chars.length := by
  cases h with
  | sep _ | inlineSep _ | indent _ | comments _ | lineComment _ | emptyNode _ => exact (hs rfl).elim
  | docPrefix _ | directive _ | docStart _ | docEnd _ | literal _ _ | folded _ _ | dash _ =>
    simp [Need] at hn
  | plain h _ _ => exact plain_strict_any h
  | quotedSingle h _ _ =>
    cases h with
    | mk _ _ _ ho ht hc =>
      have h₁ := (snbSingleText_suffix ht).length_le
      have h₂ := (glit_suffix hc).length_le
      cases ho <;> simp_all <;> omega
  | quotedDouble h _ =>
    cases h with
    | mk _ _ _ ho ht hc =>
      have h₁ := (snbDoubleText_suffix ht).length_le
      have h₂ := (glit_suffix hc).length_le
      cases ho <;> simp_all <;> omega
  | tag h _ =>
    cases h with
    | verbatim _ _ _ _ _ hl hp hr _ =>
      have h₁ := (glit_suffix hl).length_le
      have h₂ := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
      have h₃ := (glit_suffix hr).length_le
      simp_all; omega
    | secondary _ _ _ hg _ _ =>
      have h₁ := (gstar_suffix (fun _ _ h => gchar_suffix h) hg).length_le
      simp_all; omega
    | named _ _ _ _ _ hp hl hg _ _ =>
      have h₁ := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
      have h₂ := (glit_suffix hl).length_le
      have h₃ := (gstar_suffix (fun _ _ h => gchar_suffix h) hg).length_le
      simp_all; omega
    | nonSpecific => simp
    | primary _ _ _ hg _ _ =>
      have h₁ := (gplus_suffix (fun _ _ h => gchar_suffix h) hg).length_le
      simp_all; omega
  | anchor h =>
    cases h with
    | mk _ _ _ hp _ =>
      have h₁ := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
      simp_all; omega
  | alias h _ =>
    cases h with
    | mk _ _ _ hp _ =>
      have h₁ := (gplus_suffix (fun _ _ h => gchar_suffix h) hp).length_le
      simp_all; omega
  | question h _ | colon h _ | gluedColon h | comma h => cases h; simp

lemma significant_flow_progress {q r : SurfPos} {a b ps rs : List Bool} {u v : Role}
    (h : Significant q r a b u v ps rs) (ha : a ≠ []) :
    r.chars.length < q.chars.length := by
  cases h with
  | neutral h hn _ hs _ =>
    have hm : (!a.isEmpty)=true := by cases a <;> simp_all
    rw [hm] at h hn
    exact read_flow_progress h hn hs
  | seqOpen h _ | seqClose h _ | mapOpen h _ | mapClose h _ => cases h; simp





end L4YAML.Tests.Guards.GrammarDocumentEndCut
