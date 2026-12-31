module

public import Tests.AdversarialInstantiation.StartBehindScanRows
public meta import Tests.AdversarialInstantiation.StartBehindScanRows

/-!
# Item 1051 — rows for the key's `:` behind a finished node, and `last_real` as priced REFUTED

Rows read before the proofs of `Tests/Guards/Proofs/StartBehindColon.lean`.  Membership is
`Tests.TraceEnum.traces`, a search over the grammar's mirror not proved against `TraceOf`.  The refutation at the
end is a compiled `Prop`.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P1051
open L4YAML L4YAML.Scanner
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (scanSeed adOf)
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1040

/-- Item 1042's rows, and a `:` behind every kind of finished node, on its line and on the next. -/
def colonRows : List String := [
  "%YAML 1.2\n---\na", "%FOO bar\n---\na", "%FOO bar\na", "%YAML 1.2\na: b", "%TAG !e! tag:e,2000:\n--- !e!x a",
  "a: b\n...\n%YAML 1.2\n---\nc", "a: b\n...\nc", "[a: b]", "[a, :b]", "[:b]", "{a: :b}", "[\"a\":b]", "{\"a\":b}",
  "[a,:]", "a: :", ":", ": a", ":a", "- :a", "a: ,b", "- ]a", "- }a", "a: b: c", "[a ,b]", "[ :a]", "{:}", "{: a}",
  "[\"a\" :b]", "? :a", "a:\n :b", "\"a\":b", "'a':b", "[a]:b", "a: [b]\n:c: d", "a: 'b'\n:c: d\n", "[a\n:b]",
  "{a\n:b}", "- a\n- b\nc", "a:\n  - b\nc: d", "a: |\n b\nc: d", "\"a\": b", "a: [b]\n:c: d\n",
  "a: \"b\"\n:c: d\n", "a: b :c", "\"a\" :b", "a: \"b\" :c", "a: [b] :c\n", "a:\n  b\n:c", "- a\n:b: c",
  "a: b\n  :c", "\"a\"\t: b", "a: \"b\"  \t:c"]

/-- Over the states of members (`mem`) or of the others whose last token is a finished node outside flow:
0 states; 1 a key is allowed; 2 a key is saved on the line; 3 both.  Where preprocessing answers there: 4 states;
5 it stays on the line; on the line: 6 it pushed tokens, 7 it changed the key flag, 8 the last real token is no
longer the node; 9 across a break, the same; on the line: 10 the character is `:`, 11 with a key saved on the line,
12 and the step is a plain scalar; 13 an indent check is owed; with a key saved on the line: 14 it pushed tokens,
15 an indent check is owed.  Over content steps there behind a scalar or an alias: 16 on the line, 17 across a
break. -/
def colonRow (mem : Bool) (rows : List String) : List Nat := Id.run do
  let mut t : Array Nat := Array.replicate 18 0
  for i in rows do
    if (Tests.TraceEnum.traces i).isEmpty != mem then
      for (s, _) in (steps i).1 do
        if let some v := s.tokens.toList.getLast? then
          if finished v.val && s.flowLevel == 0 then
            let b (x : Bool) (k : Nat) (t : Array Nat) := t.modify k (· + x.toNat)
            let ko := keyOk s
            t := b true 0 t |> b s.simpleKeyAllowed 1 |> b ko 2 |> b (ko && s.simpleKeyAllowed) 3
            if let .ok (some (p, c)) := scanNextToken_preprocess s then
              let nb := p.line == s.line
              let lr := lastRealTokenVal? (adOf p).tokens != some v.val
              let ca := match armOf s with
                | some a => L4YAML.Tests.Guards.OwedStart.content.contains a
                | none => false
              let grew := p.tokens.size != s.tokens.size
              t := b true 4 t |> b nb 5 |> b (nb && grew) 6
                |> b (nb && (adOf p).simpleKeyAllowed != s.simpleKeyAllowed) 7 |> b (nb && lr) 8 |> b (!nb && lr) 9
                |> b (nb && c == ':') 10 |> b (nb && c == ':' && ko) 11
                |> b (nb && c == ':' && ko && armOf s == some Arm.plain) 12 |> b (nb && s.needIndentCheck) 13
                |> b (nb && ko && grew) 14 |> b (nb && ko && s.needIndentCheck) 15
                |> b (ca && v.val.isNodeBody && nb) 16 |> b (ca && v.val.isNodeBody && !nb) 17
  return t.toList

/-! **W1, W3, W4 HELD; W2 REFUTED in part**: behind a finished node outside flow a key saved on the line is never
with a key allowed (3) and preprocessing then pushes nothing (14, 15); a plain scalar never starts at the saved
key's `:` (12).  Staying on the line alone does not keep the tokens (6: behind a block scalar, which ends at a line
start), and across a break the node stops being the last real token (9). -/
#guard colonRow true colonRows == [27, 1, 26, 0, 27, 20, 1, 0, 0, 1, 19, 19, 0, 1, 0, 0, 1, 3]
#guard colonRow false colonRows == [11, 0, 11, 0, 11, 7, 0, 0, 0, 0, 7, 7, 0, 0, 0, 0, 0, 3]

/-! ## `last_real` as item 1042 priced it, REFUTED -/

abbrev PT := Positioned YamlToken

/-- The scan state `n` steps in. -/
def stateAt (i : String) : Nat → ScannerState
  | 0 => scanSeed i
  | n + 1 => match scanNextToken (stateAt i n) with
    | .ok (some t) => t
    | _ => stateAt i n

/-- `last_real` as item 1042's pricing stated it: preprocessing keeps a finished last token the last real one. -/
def LastRealPriced : Prop := ∀ (s p : ScannerState) (c : Char) (L₀ : List PT) (v : PT),
  scanNextToken_preprocess s = .ok (some (p, c)) → s.tokens.toList = L₀ ++ [v] → finished v.val = true →
  lastRealTokenVal? (adOf p).tokens = some v.val

def fin? : Option YamlToken → Bool
  | some t => finished t
  | none => false

/-- What the refutation reads at a state: preprocessing answers, the last token is finished, and the last real
token behind preprocessing is not. -/
def refutes (s : ScannerState) : Bool :=
  match scanNextToken_preprocess s with
  | .ok (some (p, _)) => fin? (s.tokens.toList.getLast?.map (·.val)) && !fin? (lastRealTokenVal? (adOf p).tokens)
  | _ => false

lemma not_priced_of {s : ScannerState} (h : refutes s = true) : ¬ LastRealPriced := fun hP => by
  unfold refutes at h
  split at h
  · rename_i p c hpre
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨h1, h2⟩ := h
    cases hl : s.tokens.toList.getLast? with
    | none => rw [hl] at h1; cases h1
    | some v =>
      rw [hl] at h1
      obtain ⟨L₀, hL⟩ : ∃ L₀, s.tokens.toList = L₀ ++ [v] := by
        rcases List.eq_nil_or_concat s.tokens.toList with h3 | ⟨L₀, w, h3⟩
        · rw [h3] at hl; cases hl
        · rw [h3] at hl ⊢; simp only [List.concat_eq_append, List.getLast?_concat, Option.some.injEq] at hl
          exact ⟨L₀, by simp [hl]⟩
      have h1 : finished v.val = true := h1
      rw [hP s p c L₀ v hpre hL h1] at h2
      exact absurd (h1.symm.trans h2) (by decide)
  · cases h


/-- **REFUTED**: across a break, behind `b` of `a:⏎  - b⏎c: d` preprocessing pushes a block end. -/
lemma not_lastRealPriced : ¬ LastRealPriced := not_priced_of (s := stateAt "a:\n  - b\nc: d" 4) (by native_decide)
/-- **REFUTED on the same line**: behind the block scalar of `- - |⏎...`, which ends at the next line's start. -/
lemma not_lastRealPriced_line : ¬ LastRealPriced := not_priced_of (s := stateAt "- - |\n..." 3) (by native_decide)

end Tests.AdversarialInstantiation.P1051
