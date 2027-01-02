module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRoleIndicators
public import L4YAML.Proofs.GrammarEquivalence.GrammarEntryPhaseCut

@[expose] public section
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.ScannerCorrectness
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.FlowAdjacency
open L4YAML.Tests.Guards.GrammarRoleIndicators
namespace L4YAML.Tests.Guards.GrammarNativeEntryMark

/-- The entry phase is readable from the native reservation itself; no
invented token or abstract lexer is used. A reservation behind a prior
value has a true mark, a fresh entry reservation has a false mark. -/
def valueAt (ts : Array (Positioned YamlToken)) (j : Nat) : Bool :=
  match ts[j]? with
  | some t => t.val == .value
  | none => false

def keyMark (ts : Array (Positioned YamlToken)) (key : SimpleKeyState) : Bool :=
  key.possible && valueAt ts (key.tokenIndex-1)

def activeMark (s : ScannerState) : Bool :=
  if s.simpleKeyAllowed && !s.explicitKeyLine.isSome then valueAt s.tokens (s.tokens.size-1)
  else keyMark s.tokens s.simpleKey

lemma keyMark_false {ts : Array (Positioned YamlToken)} {key : SimpleKeyState}
    (h : keyMark ts key = false) (hk : key.possible = true)
    (t : Positioned YamlToken) (ht : ts[key.tokenIndex-1]? = some t) : t.val ≠ .value := by
  simp [keyMark,hk,valueAt,ht] at h
  exact h

lemma valueAt_push_before {ts : Array (Positioned YamlToken)} {j : Nat}
    (h : j < ts.size) (t : Positioned YamlToken) :
    valueAt (ts.push t) j = valueAt ts j := by
  unfold valueAt
  rw [Array.getElem?_push,ite_eq_right (by omega)]

lemma valueAt_push_nonvalue {ts : Array (Positioned YamlToken)} {j : Nat}
    {a : Positioned YamlToken} (ha : a.val ≠ .value) :
    valueAt (ts.push a) j = valueAt ts j := by
  by_cases hj : j < ts.size
  · exact valueAt_push_before hj a
  · have hn : ts[j]? = none := Array.getElem?_eq_none (by omega)
    unfold valueAt
    rw [Array.getElem?_push,hn]
    by_cases he : j = ts.size <;> simp [he,ha]

lemma valueAt_append_placeholders {ts : Array (Positioned YamlToken)} {j : Nat}
    {a b : Positioned YamlToken} (ha : a.val = .placeholder) (hb : b.val = .placeholder) :
    valueAt ((ts.push a).push b) j = valueAt ts j := by
  rw [valueAt_push_nonvalue (by simp [hb]),valueAt_push_nonvalue (by simp [ha])]

/-- An actual preparatory whitespace pass followed by saveSimpleKey converts
the native active phase to the mark of the saved reservation. This is the
precise slot needed by scanValueValidate. -/
lemma prepared_mark_of_active {i : String} {s p : ScannerState} {c : Char}
    (_path : ScanPrefix i s) (hf : s.inFlow = true)
    (_hreal : LastTokenReal s.tokens)
    (hp : scanNextToken_preprocess s = .ok (some (p,c))) :
    keyMark p.tokens p.simpleKey = activeMark s := by
  have hflow : 0 < s.flowLevel := by simpa [ScannerState.inFlow] using hf
  obtain ⟨w,hw,hp'⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_inFlow_elim hflow hp
  have hwt := skipToContent_preserves_tokens s w hw
  have hwk := skipToContent_preserves_simpleKey s w hw
  have hwa := L4YAML.Proofs.EntryBoundaryLayout.skipToContent_preserves_simpleKeyAllowed_inFlow _ _ hflow hw
  have hwe := L4YAML.Proofs.ExplicitKeyCoupling.skipToContent_preserves_explicitKeyLine _ _ hw
  have hwf : w.inFlow = true := by
    unfold ScannerState.inFlow at *
    rw [skipToContent_preserves_flowLevel _ _ hw]
    exact hf
  rw [hp']
  unfold saveSimpleKey activeMark
  by_cases he : s.explicitKeyLine.isSome = true
  · have hew : w.explicitKeyLine.isSome = true := by rwa [hwe]
    simp [hwf,hew,he,hwt,hwk]
  · have he0 : s.explicitKeyLine.isSome = false := by simpa using he
    have hew : w.explicitKeyLine.isSome = false := by rwa [hwe]
    by_cases ha : s.simpleKeyAllowed = true
    · have haw : w.simpleKeyAllowed = true := by rwa [hwa]
      simp only [hwf,hew,Bool.and_false,ite_false,haw,ite_true,ha,he0,Bool.not_false,Bool.true_and,keyMark]
      rw [hwt]
      simp only [Bool.false_eq_true,ite_false,Bool.true_and]
      rw [valueAt_append_placeholders rfl rfl]
    · have ha0 : s.simpleKeyAllowed = false := by simpa using ha
      have haw : w.simpleKeyAllowed = false := by rwa [hwa]
      simp [hwf,hew,haw,ha0,hwt,hwk]

/-- In the key phase the second native value validation gate is paid at the
actual preprocessed state. The sequence key line gate is independent. -/
lemma prepared_predecessor_not_value {i : String} {s p : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hf : s.inFlow = true) (hr : LastTokenReal s.tokens)
    (hp : scanNextToken_preprocess s = .ok (some (p,c)))
    (phase : activeMark s = false) (hk : p.simpleKey.possible = true)
    (t : Positioned YamlToken) (ht : p.tokens[p.simpleKey.tokenIndex-1]? = some t) :
    t.val ≠ .value :=
  keyMark_false ((prepared_mark_of_active path hf hr hp).trans phase) hk t ht

end L4YAML.Tests.Guards.GrammarNativeEntryMark
