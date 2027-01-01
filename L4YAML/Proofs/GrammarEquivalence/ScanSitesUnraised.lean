module
public import L4YAML.Proofs.GrammarEquivalence.ScanRaised
public import L4YAML.Proofs.Scanner.ScalarWalkColFloor
public import L4YAML.Proofs.Coupling.CouplingBridge

@[expose] public section

/-!
# Raise sites of the scanner that no scan raises (item 893)

Item 889 found eight raise sites that no input of its sweeps reaches.  Four are proved here to be dead
at every state, with the fuel the scanner passes: the fuel arms of the two quoted loops (a loop given
more fuel than the input has bytes left returns what it returns with any larger fuel),
`processEscape`'s end of input (its caller has peeked a character), and `scanTagDirective`'s glued `#`
(the prefix run takes a `#`).  The two end-of-input raises of `scanLoopFull` are not on `scan`'s path
(`scan_eq_scanLoop`).  The other two sites are not here: one is reached, one is open.
-/

namespace L4YAML.Tests.Guards.ScanSitesUnraised
open L4YAML L4YAML.Scanner
open L4YAML.Proofs.ScalarWalkColFloor L4YAML.CharPredicates

/-- Site `Scalar.lean` 129: `processEscape` raises `unterminatedEscape` at the end of input only. -/
lemma processEscape_unterminated {s : ScannerState} {l : Nat}
    (h : processEscape s = .error (.unterminatedEscape l)) : s.peek? = none := by
  unfold processEscape at h
  split at h
  · assumption
  · exfalso
    dsimp only at h
    split at h
    all_goals first
      | exact absurd h (by simp)
      | (unfold parseHexEscape at h; dsimp only at h; split at h <;> (try split at h) <;> simp at h)

/-- The loop's call: behind a peeked character the site is not raised. -/
lemma processEscape_site_unraised {s : ScannerState} {c : Char} (hpk : s.peek? = some c) (l : Nat) :
    processEscape s ≠ .error (.unterminatedEscape l) :=
  fun h => by simp [processEscape_unterminated h] at hpk

/-- The prefix run stops on a character that is not `ns-uri-char`, given the bytes left as fuel. -/
lemma collectTagPrefixLoop_stop (fuel : Nat) : ∀ (s : ScannerState) (pfx : String) (c : Char),
    s.inputEnd - s.offset ≤ fuel → (collectTagPrefixLoop s pfx fuel).2.peek? = some c →
    isUriCharBool c = false := by
  induction fuel with
  | zero =>
    intro s pfx c hf hpk
    unfold collectTagPrefixLoop at hpk
    have := peek_some_lt (s := s) hpk
    omega
  | succ n ih =>
    intro s pfx c hf hpk
    unfold collectTagPrefixLoop at hpk
    split at hpk
    · rename_i d hd
      split at hpk
      · have := advance_offset_gt_of_peek hd
        exact ih _ _ _ (by rw [advance_inputEnd]; omega) hpk
      · rename_i hnu; rw [hd] at hpk; cases hpk; simpa using hnu
    · simp_all

/-- `skipWhitespace` that leaves the column leaves the state. -/
lemma skipWhitespace_eq_of_col {t : ScannerState} (h : (skipWhitespace t).col = t.col) :
    skipWhitespace t = t := by
  rcases hpk : t.peek? with _ | c
  · exact L4YAML.Proofs.ColFloor.skipWhitespace_eq_of_peek_none hpk
  · by_cases hws : isWhiteSpaceBool c = true
    · exfalso
      have hlt := peek_some_lt hpk
      have hget : String.Pos.Raw.get t.input ⟨t.offset⟩ = c := by
        unfold ScannerState.peek? at hpk; simpa [hlt] using hpk
      have hc : c = ' ' ∨ c = '\t' := by simpa [isWhiteSpaceBool, isSpaceBool, isTabBool] using hws
      have hadv : t.advance.col = t.col + 1 :=
        L4YAML.Proofs.CouplingBridge.advance_col_non_newline t hlt
          (by rcases hc with rfl | rfl <;> simp [hget]) (by rcases hc with rfl | rfl <;> simp [hget])
      have hge : t.advance.col ≤ (skipWhitespace t).col := by
        have hfu : t.inputEnd - t.offset = (t.inputEnd - t.offset - 1) + 1 := by omega
        unfold skipWhitespace; rw [hfu]; unfold skipWhitespaceLoop
        simp only [hpk, hws, ite_true]; exact skipWhitespaceLoop_col_ge _ _
      omega
    · exact skipWhitespace_eq_of_not_ws hpk (by simpa using hws)

/-- Site `Document.lean` 242: behind the prefix run, with the bytes left as fuel, no glued `#`. -/
lemma tagPrefix_glued_hash_unraised (s : ScannerState) (pfx : String) (fuel : Nat)
    (hf : s.inputEnd - s.offset ≤ fuel) :
    ¬ ((skipWhitespace (collectTagPrefixLoop s pfx fuel).2).peek? = some '#' ∧
       (skipWhitespace (collectTagPrefixLoop s pfx fuel).2).col = (collectTagPrefixLoop s pfx fuel).2.col) := by
  rintro ⟨hpk, hcol⟩
  rw [skipWhitespace_eq_of_col hcol] at hpk
  exact absurd (collectTagPrefixLoop_stop fuel s pfx '#' hf hpk) (by decide)

/-- Sites `Scanner.lean` 1359, 1361: `scan` runs `scanLoop`; `scanLoopFull` is `scanWithComments`'s. -/
lemma scan_eq_scanLoop (input : String) :
    scan input = scanLoop (match ((ScannerState.mk' input).emit .streamStart).peek? with
      | some '\uFEFF' => ((ScannerState.mk' input).emit .streamStart).consumeBOM
      | _ => (ScannerState.mk' input).emit .streamStart) ((input.utf8ByteSize + 1) * 4) := rfl

/-- A fold from a line break moves the offset. -/
lemma foldQuotedNewlines_offset_gt {s : ScannerState} {c : Char} {x : String × ScannerState}
    (hpk : s.peek? = some c) (hbr : isLineBreakBool c = true) (h : foldQuotedNewlines s = .ok x) :
    s.offset < x.2.offset := by
  open L4YAML.Proofs.ScannerCorrectness in
  unfold foldQuotedNewlines at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h <;> try split at h
  all_goals (try contradiction)
  all_goals (try split at h) <;> try contradiction
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals (
    have h1 := consumeNewline_offset_gt hpk hbr
    have h2 := foldQuotedNewlinesLoop_offset_ge (consumeNewline s) 0
      (s.inputEnd - (consumeNewline s).offset + 1)
    have h3 := skipSpaces_offset_ge (foldQuotedNewlinesLoop (consumeNewline s) 0
      (s.inputEnd - (consumeNewline s).offset + 1)).fst
    have h4 := skipWhitespace_offset_ge (skipSpaces (foldQuotedNewlinesLoop (consumeNewline s) 0
      (s.inputEnd - (consumeNewline s).offset + 1)).fst)
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))

lemma collectHexDigitsLoop_inputEnd (n : Nat) : ∀ (s : ScannerState) (hex : String),
    (collectHexDigitsLoop s hex n).2.inputEnd = s.inputEnd := by
  induction n with
  | zero => intro s hex; rfl
  | succ n ih =>
    intro s hex
    unfold collectHexDigitsLoop
    split
    · split
      · rw [ih, advance_inputEnd]
      · rfl
    · rfl

lemma processEscape_inputEnd {s : ScannerState} {x : Char × ScannerState}
    (h : processEscape s = .ok x) : x.2.inputEnd = s.inputEnd := by
  unfold processEscape at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    all_goals first
      | (cases h; exact advance_inputEnd s)
      | cases h
      | (unfold parseHexEscape at h; dsimp only at h; split at h <;> (try split at h) <;> cases h
         rw [collectHexDigitsLoop_inputEnd, advance_inputEnd])

/-- Site `Scalar.lean` 291: with more fuel than bytes left, the double-quoted loop's result is that of
    any larger fuel, so its fuel arm is not what the scanner's call (`inputEnd - offset + 1`) returns. -/
lemma collectDoubleQuotedLoop_fuel_stable (fuel : Nat) : ∀ (s : ScannerState) (content : String)
    (startPos : YamlPos) (inFlow : Bool) (ci : Int) (ie p : Nat), s.inputEnd - s.offset < fuel →
    collectDoubleQuotedLoop s content (fuel + 1) startPos inFlow ci ie p =
      collectDoubleQuotedLoop s content fuel startPos inFlow ci ie p := by
  induction fuel with
  | zero => intro s _ _ _ _ _ _ h; omega
  | succ n ih =>
    intro s content startPos inFlow ci ie p hf
    rw [collectDoubleQuotedLoop, collectDoubleQuotedLoop.eq_def s content (n + 1)]
    dsimp only
    rcases hpk : s.peek? with _ | c
    · rfl
    · have hadv := advance_offset_gt_of_peek hpk
      have hlt := peek_some_lt hpk
      have hrec : ∀ (t : ScannerState), t.inputEnd = s.inputEnd → s.offset < t.offset →
          ∀ content p, collectDoubleQuotedLoop t content (n + 1) startPos inFlow ci ie p =
            collectDoubleQuotedLoop t content n startPos inFlow ci ie p :=
        fun t h1 h2 content p => ih t content startPos inFlow ci ie p (by omega)
      have hA := hrec s.advance (advance_inputEnd s) hadv
      split
      · rfl
      · rfl
      · split
        · split
          · rcases hx : foldQuotedNewlines s.advance with e | x
            · rfl
            · have hB := hrec x.2 ((L4YAML.Proofs.ScalarCoupling.foldQuotedNewlines_inputEnd (s' := x.2) (folded := x.1) hx).trans (advance_inputEnd s))
                (Nat.lt_of_lt_of_le hadv
                  (L4YAML.Proofs.ScannerCorrectness.foldQuotedNewlines_offset_ge _ x.1 x.2 hx))
              simp only [bind, Except.bind, hB]
          · rcases hx : processEscape s.advance with e | x
            · rfl
            · have hB := hrec x.2 ((processEscape_inputEnd hx).trans (advance_inputEnd s))
                (Nat.lt_of_lt_of_le hadv
                  (L4YAML.Proofs.ScannerCorrectness.processEscape_offset_ge _ x.1 x.2 hx))
              simp only [bind, Except.bind, hB]
        · rfl
      · split
        · rename_i heq hbr; cases heq
          rcases hx : foldQuotedNewlines s with e | x
          · rfl
          · have hB := hrec x.2 (L4YAML.Proofs.ScalarCoupling.foldQuotedNewlines_inputEnd (s' := x.2) (folded := x.1) hx)
              (foldQuotedNewlines_offset_gt hpk hbr hx)
            simp only [bind, Except.bind, hB]
        · simp only [hA]

/-- Site `Scalar.lean` 407: the same for the single-quoted loop. -/
lemma collectSingleQuotedLoop_fuel_stable (fuel : Nat) : ∀ (s : ScannerState) (content : String)
    (startPos : YamlPos) (inFlow : Bool) (ci : Int) (ie : Nat), s.inputEnd - s.offset < fuel →
    collectSingleQuotedLoop s content (fuel + 1) startPos inFlow ci ie =
      collectSingleQuotedLoop s content fuel startPos inFlow ci ie := by
  induction fuel with
  | zero => intro s _ _ _ _ _ h; omega
  | succ n ih =>
    intro s content startPos inFlow ci ie hf
    rw [collectSingleQuotedLoop, collectSingleQuotedLoop.eq_def s content (n + 1)]
    dsimp only
    rcases hpk : s.peek? with _ | c
    · rfl
    · have hadv := advance_offset_gt_of_peek hpk
      have hlt := peek_some_lt hpk
      have hrec : ∀ (t : ScannerState), t.inputEnd = s.inputEnd → s.offset < t.offset →
          ∀ content, collectSingleQuotedLoop t content (n + 1) startPos inFlow ci ie =
            collectSingleQuotedLoop t content n startPos inFlow ci ie :=
        fun t h1 h2 content => ih t content startPos inFlow ci ie (by omega)
      have hA := hrec s.advance (advance_inputEnd s) hadv
      split
      · rfl
      · split
        · rename_i hq
          have hB := hrec s.advance.advance ((advance_inputEnd _).trans (advance_inputEnd s))
            (Nat.lt_trans hadv (advance_offset_gt_of_peek hq))
          simp only [hB]
        · rfl
      · split
        · rename_i heq hbr; cases heq
          rcases hx : foldQuotedNewlines s with e | x
          · rfl
          · have hB := hrec x.2 (L4YAML.Proofs.ScalarCoupling.foldQuotedNewlines_inputEnd (s' := x.2) (folded := x.1) hx)
              (foldQuotedNewlines_offset_gt hpk hbr hx)
            simp only [bind, Except.bind, hB]
        · simp only [hA]

/-- The fuel `scanDoubleQuoted` and `scanSingleQuoted` pass meets the bound of the two lemmas above. -/
lemma quoted_fuel (s : ScannerState) :
    s.advance.inputEnd - s.advance.offset < s.inputEnd - s.advance.offset + 1 := by
  rw [advance_inputEnd]; omega

end L4YAML.Tests.Guards.ScanSitesUnraised

/-! ## The raise sites on `scan`'s path, off the environment (item 904)

Every constant of the library that `scan`'s definition reaches, and the occurrences of each constructor of
`ScanError` in its value: a count of raise sites that no search of the source makes.  `scanLoopFull` is not
reached, so its two raises are not counted; the type's own instances are left out. -/

namespace L4YAML.Tests.Guards.ScanSiteCensus
open Lean

/-- the occurrences of each constant in a term -/
partial def occ (e : Expr) (acc : Std.HashMap Name Nat) : Std.HashMap Name Nat :=
  match e with
  | .const n _ => acc.insert n (acc.getD n 0 + 1)
  | .app f a => occ a (occ f acc)
  | .lam _ t b _ | .forallE _ t b _ => occ b (occ t acc)
  | .letE _ t v b _ => occ b (occ v (occ t acc))
  | .mdata _ b | .proj _ _ b => occ b acc
  | _ => acc

/-- the constants of `L4YAML` that `root` reaches, each with the constants of its value -/
def reach (env : Environment) (root : Name) : Array (Name × Std.HashMap Name Nat) := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  let mut out := #[]
  for _ in [0 : env.constants.fold (fun n _ _ => n + 1) 0] do
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n || (`L4YAML.ScanError).isPrefixOf n then continue
    seen := seen.insert n
    let some v := (env.find? n).bind (·.value? (allowOpaque := true)) | continue
    let m := occ v {}
    out := out.push (n, m)
    todo := todo ++ (m.toList.map (·.1)).filter fun c => (`L4YAML).isPrefixOf c && !seen.contains c
  return out

/-- per constructor index with a site, the number of sites; then their sum and the functions that hold one -/
def expectedScanSites : String :=
  "0:11 1:1 2:4 3:2 4:1 5:1 6:1 7:1 8:1 9:5 10:1 12:1 13:3 14:3 15:1 16:3 17:2 18:1 19:3 20:4 21:1 22:3 23:2 24:2 " ++
  "25:2 26:1 30:6 32:1 33:1 34:3 35:2 36:5 37:1 38:2 40:1 41:1 42:1 43:1 44:1 45:1 46:1 sites=89 functions=41"

run_cmd do
  let env ← getEnv
  let some (.inductInfo ii) := env.find? ``ScanError | throwError "ScanSiteCensus: no `ScanError`"
  let r := reach env ``L4YAML.Scanner.scan
  let per := ii.ctors.map fun c => (r.map fun (_, m) => m.getD c 0).foldl (· + ·) 0
  let fns := (r.filter fun (_, m) => ii.ctors.any fun c => m.getD c 0 > 0).size
  let got := " ".intercalate ((per.zipIdx.filter (·.1 > 0)).map fun (n, k) => s!"{k}:{n}") ++
    s!" sites={per.sum} functions={fns}"
  if got != expectedScanSites then
    throwError "ScanSiteCensus moved.\nexpected: {expectedScanSites}\ngot:      {got}"

end L4YAML.Tests.Guards.ScanSiteCensus
