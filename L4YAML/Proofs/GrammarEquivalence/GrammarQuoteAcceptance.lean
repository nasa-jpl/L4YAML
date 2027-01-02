module
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowDirective
public import L4YAML.Proofs.GrammarEquivalence.GrammarOuterTrailing

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates L4YAML.Grammar
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Acceptance
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarRoleNative
open L4YAML.Tests.Guards.GrammarRoleTape (Role)
namespace L4YAML.Tests.Guards.GrammarQuoteAcceptance

lemma digit_bound {c : Char} (h : isNsHexDigit c) : hexDigitVal c < 16 := by
  unfold isNsHexDigit at h
  unfold hexDigitVal Char.isDigit
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  change ((48 ≤ c.toNat ∧ c.toNat ≤ 57) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 102) ∨
    (65 ≤ c.toNat ∧ c.toNat ≤ 70)) at h
  change (if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then c.toNat - 48 else
    if 97 ≤ c.toNat then c.toNat - 97 + 10 else c.toNat - 65 + 10) < 16
  split <;> (try split) <;> omega

lemma hex2_valid {a b : Char} (ha : isNsHexDigit a) (hb : isNsHexDigit b) :
    (hexVal [a,b]).isValidChar := by
  have h1 := digit_bound ha
  have h2 := digit_bound hb
  simp [hexVal,Nat.isValidChar]
  omega

lemma dq_char_ok {s m : SurfPos} (h : SNbDoubleChar s m) : DQCharOk s m := by
  cases h with
  | plain ch rest col hj hb hd => exact .plain ch rest col hj hb hd
  | escape ch rest col hv => exact .escape ch rest col hv
  | hexEscape2 rest col a b ha hb => exact .hexEscape2 rest col a b ha hb (hex2_valid ha hb)
  | hexEscape4 rest col a b c d ha hb hc hd hv => exact .hexEscape4 rest col a b c d ha hb hc hd hv
  | hexEscape8 rest col a b c d e f g h ha hb hc hd he hf hg hh hv =>
    exact .hexEscape8 rest col a b c d e f g h ha hb hc hd he hf hg hh hv

lemma sq_char_ok {s m : SurfPos} (h : SNbSingleChar s m) : SQCharOk s m := by
  cases h with
  | plain ch rest col hj hn => exact .plain ch rest col hj hn
  | escapedQuote rest col => exact .escapedQuote rest col

lemma dq_one_line_ok {s a b m : SurfPos} (hl : GLit '"' s a)
    (h : SNbDoubleOneLine a b) (hr : GLit '"' b m) : SCDoubleQuotedOk s m :=
  .mk _ _ _ _ hl (L4YAML.Proofs.Acceptance.GStar_mono (fun _ _ h => dq_char_ok h) h) hr
lemma sq_one_line_ok {s a b m : SurfPos} (hl : GLit '\'' s a)
    (h : SNbSingleOneLine a b) (hr : GLit '\'' b m) : SCSingleQuotedOk s m :=
  .mk _ _ _ _ hl (L4YAML.Proofs.Acceptance.GStar_mono (fun _ _ h => sq_char_ok h) h) hr

lemma dq_key_ok {n : Nat} {c : YamlContext} {s m : SurfPos}
    (hc : c = .flowKey ∨ c = .blockKey) (h : SCDoubleQuoted n c s m) : SCDoubleQuotedOk s m := by
  rcases hc with rfl | rfl
  all_goals cases h; exact dq_one_line_ok ‹_› ‹_› ‹_›
lemma sq_key_ok {n : Nat} {c : YamlContext} {s m : SurfPos}
    (hc : c = .flowKey ∨ c = .blockKey) (h : SCSingleQuoted n c s m) : SCSingleQuotedOk s m := by
  rcases hc with rfl | rfl
  all_goals cases h; exact sq_one_line_ok ‹_› ‹_› ‹_›

lemma notQuote_head {m : SurfPos} (h : NotQuote m) : m.chars.head? ≠ some '\'' := by
  intro he
  obtain ⟨cs,k⟩ := m
  cases cs with
  | nil => cases he
  | cons c r =>
    simp at he; subst c
    exact h r k rfl

/-- Native double-quote content dispatch follows the original, legal one-line
grammar including its determined closing position. -/
lemma native_dq_dispatch {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (h : SCDoubleQuotedOk q r)
    (ht : s.inFlow = true ∨ TrailingOk r.chars) :
    ∃ t, scanNextToken_dispatchContent s '"' = .ok t ∧
      ScannerSurfCorr t r ∧ nativeRole t = .json ∧ LastTokenReal t.tokens := by
  obtain ⟨t,content,hscan,hcorr,htoks⟩ := scanDoubleQuoted_accepts s hc h ht
  let u := if t.simpleKey.possible then {t with simpleKey := {t.simpleKey with endLine := t.line}} else t
  have hu : u.tokens = t.tokens := by unfold u; split <;> rfl
  have hcu : ScannerSurfCorr u r := by unfold u; split <;> exact ⟨hcorr.1,hcorr.2,hcorr.3,hcorr.4,hcorr.5,hcorr.6⟩
  have hn : YamlToken.scalar content .doubleQuoted ≠ .placeholder := by simp
  refine ⟨u,?_,hcu,?_,?_⟩
  · simp [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,hscan,u]
  · unfold nativeRole
    rw [hu,htoks,lastRealTokenVal_push hn]
    rfl
  · rw [hu,htoks]
    exact lastTokenReal_push (by simp)

lemma native_sq_dispatch {s : ScannerState} {q r : SurfPos}
    (hc : ScannerSurfCorr s q) (h : SCSingleQuotedOk q r)
    (hnq : NotQuote r) (ht : s.inFlow = true ∨ TrailingOk r.chars) :
    ∃ t, scanNextToken_dispatchContent s '\'' = .ok t ∧
      ScannerSurfCorr t r ∧ nativeRole t = .json ∧ LastTokenReal t.tokens := by
  obtain ⟨t,content,hscan,hcorr,htoks⟩ := scanSingleQuoted_accepts s hc h (notQuote_head hnq) ht
  let u := if t.simpleKey.possible then {t with simpleKey := {t.simpleKey with endLine := t.line}} else t
  have hu : u.tokens = t.tokens := by unfold u; split <;> rfl
  have hcu : ScannerSurfCorr u r := by unfold u; split <;> exact ⟨hcorr.1,hcorr.2,hcorr.3,hcorr.4,hcorr.5,hcorr.6⟩
  have hn : YamlToken.scalar content .singleQuoted ≠ .placeholder := by simp
  refine ⟨u,?_,hcu,?_,?_⟩
  · simp [scanNextToken_dispatchContent,bind,Except.bind,pure,Except.pure,hscan,u]
  · unfold nativeRole
    rw [hu,htoks,lastRealTokenVal_push hn]
    rfl
  · rw [hu,htoks]
    exact lastTokenReal_push (by simp)

end L4YAML.Tests.Guards.GrammarQuoteAcceptance
