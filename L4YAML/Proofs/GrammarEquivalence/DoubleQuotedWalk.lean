module
public import L4YAML.Proofs.GrammarEquivalence.QuotedSites
public import L4YAML.Proofs.Production.Acceptance.Quoted

@[expose] public section

/-!
# The double-quoted loop walked once, for every lexical site behind `QuoteReading` (item 923)

Item 913 walked `collectDoubleQuotedLoop` for one site (`site_4`).  Here the walk is stated once over a lexical reading
`Lex` of the text behind the opening quote, with what the grammar needs of it (`Lex.Reads`) and what a raise needs of
it (`Lex.Raises k`); a site is a `Lex` and its two facts.  `QuoteReading` stays the named open premise and `Owed` a
hypothesis: nothing here pays a leaf.  The raises of the continuation line (14, 20) are outside it (`Lex.Raises.off`).
-/

namespace L4YAML.Tests.Guards.DoubleQuotedWalk
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix corr_of_prefix adOf)
open L4YAML.Proofs.ScalarProduction (peek_some_sp peek_some_has_more parseHexEscape_prod foldQuotedNewlines_prod)
open L4YAML.Proofs.Acceptance (peek_of_corr fuel_of_corr flowLinePrefix_length SIndent_length_le
  collectHexDigitsLoop_accepts)
open L4YAML.Tests.Guards.OwedStatement (Owed)
open L4YAML.Tests.Guards.QuotedSites (QuoteReading break_cases)

/-! ## The shared walk -/

/-- A lexical reading of the text behind an opening `"`: what it says at the end of the text, at a `\` that ends it,
at the character behind a `\` (with the text behind it), and at any other character. -/
structure Lex where
  eof : Bool
  dangling : Bool
  esc : Char → List Char → Bool
  ch : Char → Bool

namespace Lex

/-- The reading of the text to its closing quote: the conjunction of the local readings. -/
def scan (L : Lex) : List Char → Bool
  | [] => L.eof
  | '"' :: _ => true
  | '\\' :: [] => L.dangling
  | '\\' :: c :: cs => L.esc c cs && scan L cs
  | c :: cs => L.ch c && scan L cs

/-- `scan` as a position, for `WsInv`'s lemmas. -/
def pos (L : Lex) (s : SurfPos) : SurfPos := ⟨[], (L.scan s.chars).toNat⟩

/-- What the grammar's characters need: the reading holds at every character and escape the grammar takes. -/
structure Reads (L : Lex) : Prop where
  ch : ∀ c, isNbJsonProp c ∨ isNsHexDigit c ∨ c = '\n' ∨ c = '\r' → L.ch c = true
  esc : ∀ c cs, L4YAML.Grammar.isNamedEscapeChar c ∨ c = '\n' ∨ c = '\r' → L.esc c cs = true
  hex : ∀ c ds cs, (c = 'x' ∧ ds.length = 2) ∨
    ((c = 'u' ∧ ds.length = 4 ∨ c = 'U' ∧ ds.length = 8) ∧ (L4YAML.Grammar.hexVal ds).isValidChar) →
    (∀ d ∈ ds, isNsHexDigit d) → L.esc c (ds ++ cs) = true

/-- What a raise of constructor `k` needs: the reading fails where the loop raises it.  `off`: `k` is not the fold's
(0), the continuation line's (14, 20) or the trailing content's (30). -/
structure Raises (L : Lex) (k : Nat) : Prop where
  eof : k = 2 → L.eof = false
  dangling : k = 3 → L.dangling = false
  esc : ∀ {s : ScannerState} {c : Char} {rest : List Char} {col : Nat} {e : ScanError},
    ScannerSurfCorr s ⟨c :: rest, col⟩ → s.peek? = some c → processEscape s = .error e → e.ctorIdx = k →
    L.esc c rest = false
  ch : ∀ c, k = 23 → isLineBreakBool c = false → isNbJsonBool c = false → L.ch c = false
  off : k ≠ 0 ∧ k ≠ 14 ∧ k ≠ 20 ∧ k ≠ 30

variable {L : Lex}

lemma scan_cons {c : Char} (h1 : c ≠ '"') (h2 : c ≠ '\\') (cs : List Char) :
    L.scan (c :: cs) = (L.ch c && L.scan cs) := by
  simp [scan, h2]

lemma pos_eq {a m : SurfPos} (h : L.pos a = L.pos m) : L.scan a.chars = L.scan m.chars := by
  have h' := congrArg SurfPos.col h
  simp only [pos] at h'
  cases ha : L.scan a.chars <;> cases hm : L.scan m.chars <;> simp_all

lemma pos_ws (R : L.Reads) : WsInv L.pos := by
  constructor <;> intro cs col <;> simp [pos, scan, R.ch ' ' (.inl (by decide)), R.ch '\t' (.inl (by decide)),
    R.ch '\n' (.inr (.inr (.inl rfl))), R.ch '\r' (.inr (.inr (.inr rfl)))]

lemma scan_run (R : L.Reads) {rest : List Char} : ∀ ds : List Char, (∀ d ∈ ds, isNsHexDigit d) →
    L.scan (ds ++ rest) = L.scan rest
  | [], _ => rfl
  | d :: ds, h => by
    obtain ⟨h1, h2, -, -⟩ := hex_facts (h d (by simp))
    rw [List.cons_append, scan_cons h1 h2, R.ch d (.inr (.inl (h d (by simp)))),
      scan_run R ds fun x hx => h x (by simp [hx])]
    rfl

/-- a `\` the loop walked past: the reading fails in front of it when it fails behind the escape -/
lemma scan_false_run {rest : List Char} : ∀ ds : List Char, (∀ d ∈ ds, isNsHexDigit d) → L.scan rest = false →
    L.scan (ds ++ rest) = false
  | [], _, h => h
  | d :: ds, h, hf => by
    obtain ⟨h1, h2, -, -⟩ := hex_facts (h d (by simp))
    rw [List.cons_append, scan_cons h1 h2, scan_false_run ds (fun x hx => h x (by simp [hx])) hf, Bool.and_false]

/-! ### The grammar's side -/

lemma hex_pos (R : L.Reads) (c : Char) (ds rest : List Char) (col col' : Nat)
    (hc : (c = 'x' ∧ ds.length = 2) ∨
      ((c = 'u' ∧ ds.length = 4 ∨ c = 'U' ∧ ds.length = 8) ∧ (L4YAML.Grammar.hexVal ds).isValidChar))
    (hd : ∀ d ∈ ds, isNsHexDigit d) : L.pos ⟨'\\' :: c :: (ds ++ rest), col⟩ = L.pos ⟨rest, col'⟩ := by
  simp [pos, scan, R.hex c ds rest hc hd, scan_run R ds hd]

lemma char_pos (R : L.Reads) {a m : SurfPos} (h : SNbDoubleChar a m) : L.pos a = L.pos m := by
  cases h with
  | plain c rest col hb hbs hdq => simp [pos, scan_cons hdq hbs, R.ch c (.inl hb)]
  | escape ec rest col hv => simp [pos, scan, R.esc ec rest (.inl hv)]
  | hexEscape2 rest col h1 h2 hh1 hh2 =>
    exact hex_pos R 'x' [h1, h2] rest _ _ (.inl ⟨rfl, rfl⟩) (by simp [hh1, hh2])
  | hexEscape4 rest col h1 h2 h3 h4 hh1 hh2 hh3 hh4 hv =>
    exact hex_pos R 'u' [h1, h2, h3, h4] rest _ _ (.inr ⟨.inl ⟨rfl, rfl⟩, hv⟩) (by simp [hh1, hh2, hh3, hh4])
  | hexEscape8 rest col h1 h2 h3 h4 h5 h6 h7 h8 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8 hv =>
    exact hex_pos R 'U' [h1, h2, h3, h4, h5, h6, h7, h8] rest _ _ (.inr ⟨.inr ⟨rfl, rfl⟩, hv⟩)
      (by simp [hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8])

lemma line_pos (R : L.Reads) {a m : SurfPos} (h : SNbDoubleOneLine a m) : L.pos a = L.pos m := by
  induction h with
  | nil => rfl
  | cons => rename_i h₁ _ ih; exact (char_pos R h₁).trans ih

lemma break_pos (R : L.Reads) {n : Nat} {a m : SurfPos} (h : SSDoubleBreak n a m) : L.pos a = L.pos m := by
  have hw := pos_ws R
  cases h with
  | escaped =>
    cases ‹SSDoubleEscaped n _ _› with
    | mk =>
      refine (hw.gstar_sswhite ‹GStar SSWhite _ _›).trans ?_
      refine Eq.trans ?_ ((hw.gstar_slEmpty ‹GStar (SLEmpty n .flowIn) _ _›).trans
        (hw.flowLinePrefix ‹SFlowLinePrefix n _ _›))
      cases ‹GLit '\\' _ _›
      cases ‹SBNonContent _ _› <;> simp [pos, scan, R.esc _ _ (.inr (.inl rfl)), R.esc _ _ (.inr (.inr rfl)),
        R.ch _ (.inr (.inr (.inl rfl)))]
  | flowFold =>
    exact (hw.sbbreak ‹SBBreak _ _›).trans
      ((hw.gstar_slEmpty ‹GStar (SLEmpty n .flowIn) _ _›).trans (hw.flowLinePrefix ‹SFlowLinePrefix n _ _›))

lemma text_pos (R : L.Reads) {n : Nat} {c : YamlContext} {a m : SurfPos} (h : SNbDoubleText n c a m) :
    L.pos a = L.pos m := by
  have multi : ∀ {a m : SurfPos}, SNbDoubleMultiLine n a m → L.pos a = L.pos m := by
    intro a m h
    induction h with
    | single => exact line_pos R ‹SNbDoubleOneLine _ _›
    | multi =>
      rename_i ih; exact (line_pos R ‹SNbDoubleOneLine _ _›).trans ((break_pos R ‹SSDoubleBreak n _ _›).trans ih)
  cases c <;> simp only [SNbDoubleText] at h
  all_goals first | exact multi h | exact line_pos R h

/-- **The grammar's reading**: the text behind the opening quote of a `c-double-quoted` has the reading. -/
lemma dq_reads (R : L.Reads) {n : Nat} {c : YamlContext} {rest : List Char} {col : Nat} {m : SurfPos}
    (h : SCDoubleQuoted n c ⟨'"' :: rest, col⟩ m) : L.scan rest = true := by
  cases h with
  | mk =>
    cases ‹GLit '"' ⟨'"' :: rest, col⟩ _›
    have h1 := pos_eq (text_pos R ‹SNbDoubleText n c _ _›)
    cases ‹GLit '"' _ m›
    simpa [scan] using h1

end Lex

/-! ### The scanner's side -/

lemma fold_ctors {s : ScannerState} {e : ScanError} (h : foldQuotedNewlines s = .error e) : e.ctorIdx = 0 := by
  unfold foldQuotedNewlines at h
  simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind, Except.bind] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

lemma trailing_ctors {s : ScannerState} {ie : Nat} {e : ScanError} (h : validateTrailingContent s ie = .error e) :
    e.ctorIdx = 30 := by
  unfold validateTrailingContent at h
  simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; rfl)

lemma chars_nil {s : ScannerState} {sp : SurfPos} (hc : ScannerSurfCorr s sp) (h : s.peek? = none) : sp.chars = [] := by
  obtain ⟨_ | ⟨c, r⟩, col⟩ := sp
  · rfl
  · rw [(peek_of_corr hc).1] at h; cases h

/-- a fold consumes: the fuel's arm (C291) is behind every character of the text -/
lemma fold_lt {a b c d : SurfPos} (hb : SBBreak a b) (he : GStar (SLEmpty 0 .flowIn) b c)
    (hp : SFlowLinePrefix 0 c d) : d.chars.length < a.chars.length := by
  have brk : ∀ {x y : SurfPos}, SBBreak x y → y.chars.length < x.chars.length := by
    intro x y h; cases h <;> simp <;> omega
  have emp : ∀ {x y : SurfPos}, GStar (SLEmpty 0 .flowIn) x y → y.chars.length ≤ x.chars.length := by
    intro x y h
    induction h with
    | nil => exact Nat.le_refl _
    | cons _ _ _ h₁ _ ih =>
      have stp : ∀ {u v w : SurfPos}, u.chars.length ≥ v.chars.length → SBBreak v w → w.chars.length ≤ u.chars.length :=
        fun h1 h2 => by have := brk h2; omega
      cases h₁ with
      | block _ _ _ _ _ ho hbr =>
        refine Nat.le_trans ih (stp ?_ hbr)
        cases ho with
        | none => exact Nat.le_refl _
        | some _ hi => obtain ⟨_, _, hi⟩ := hi; have := SIndent_length_le hi; omega
      | flow _ _ _ _ _ ho hbr =>
        refine Nat.le_trans ih (stp ?_ hbr)
        cases ho with
        | none => exact Nat.le_refl _
        | some _ hi => exact flowLinePrefix_length hi
      | flowLt _ _ _ _ _ hi hbr =>
        obtain ⟨_, _, hi⟩ := hi
        have := SIndent_length_le hi
        exact Nat.le_trans ih (stp (by omega) hbr)
  have := brk hb; have := emp he; have := flowLinePrefix_length hp
  omega

/-- An escape the scanner takes lands behind the escape's character and a run of hex digits. -/
lemma escape_land {s s' : ScannerState} {c ch : Char} {rest : List Char} {col : Nat}
    (hc : ScannerSurfCorr s ⟨c :: rest, col⟩) (hpk : s.peek? = some c) (h : processEscape s = .ok (ch, s')) :
    ∃ ds rest' col', rest = ds ++ rest' ∧ (∀ d ∈ ds, isNsHexDigit d) ∧ ScannerSurfCorr s' ⟨rest', col'⟩ := by
  obtain rfl : col = s.col := hc.col_eq
  have hex : ∀ {n : Nat}, c ≠ '\n' → c ≠ '\r' → parseHexEscape s.advance n = .ok (ch, s') →
      ∃ ds rest' col', rest = ds ++ rest' ∧ (∀ d ∈ ds, isNsHexDigit d) ∧ ScannerSurfCorr s' ⟨rest', col'⟩ := by
    intro n h1 h2 h
    obtain ⟨ds, r, hch, -, hhex, hc', -⟩ := parseHexEscape_prod s.advance rest _ n
      (advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) h1 h2) h
    exact ⟨ds, r, _, hch, hhex, hc'⟩
  unfold processEscape at h
  split at h
  · simp at h
  · rename_i c' hpk'
    obtain rfl : c' = c := Option.some.inj (hpk'.symm.trans hpk)
    dsimp only [] at h
    split at h <;> first
      | exact hex (by decide) (by decide) h
      | (obtain ⟨-, rfl⟩ := h
         exact ⟨[], rest, _, rfl, by simp,
           advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) (by decide) (by decide)⟩)
      | (simp at h)

/-- **The scanner's reading**: with fuel past the text, the double-quoted loop raises constructor `k` only where the
reading of the text behind the opening quote fails. -/
lemma loop_walk {L : Lex} {k : Nat} (hw : WsInv L.pos) (hr : L.Raises k) (fuel : Nat) :
    ∀ (sc : ScannerState) (sp : SurfPos) (content : String) (startPos : YamlPos) (inFlow : Bool) (ci : Int)
      (ie pl : Nat) (e : ScanError), ScannerSurfCorr sc sp → sp.chars.length < fuel →
    collectDoubleQuotedLoop sc content fuel startPos inFlow ci ie pl = .error e → e.ctorIdx = k →
    L.scan sp.chars = false := by
  have brk : ∀ {c : Char} {rest : List Char} {col : Nat}, isLineBreakBool c = true →
      L.scan (c :: rest) = L.scan rest := by
    intro c rest col hlb
    rcases break_cases hlb with rfl | rfl
    · exact Lex.pos_eq (hw.lf rest col)
    · exact Lex.pos_eq (hw.cr rest col)
  induction fuel with
  | zero => intro sc sp content startPos inFlow ci ie pl e _ hl; exact absurd hl (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro sc sp content startPos inFlow ci ie pl e hcorr hl h h4
    unfold collectDoubleQuotedLoop at h
    split at h
    · rename_i hpeek; cases h; rw [chars_nil hcorr hpeek]; exact hr.eof h4.symm
    · cases h
    · rename_i hpeek
      obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
      have hc₁ := advance_non_newline_corr sc _ rest hcorr (peek_some_has_more hpeek) (by decide) (by decide)
      dsimp only [] at h
      split at h
      · rename_i c2 hpeek2
        obtain ⟨rest2, hr2⟩ := peek_some_sp hc₁ hpeek2
        obtain rfl : rest = c2 :: rest2 := congrArg SurfPos.chars hr2
        simp only [List.length_cons] at hl
        split at h
        · rename_i hlb
          simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
          split at h
          · rename_i hfold; cases h; exact absurd ((fold_ctors hfold).symm.trans h4).symm hr.off.1
          · rename_i fold_result hfold
            obtain ⟨folded, s_fold⟩ := fold_result
            obtain ⟨_, _, sp₃, hbr, hem, hpre, hc₃⟩ := foldQuotedNewlines_prod sc.advance _ c2 hc₁ hpeek2 hlb hfold
            have hinv := (hw.sbbreak hbr).trans ((hw.gstar_slEmpty hem).trans (hw.flowLinePrefix hpre))
            have hlt := fold_lt hbr hem hpre
            split at h
            · cases h; exact absurd h4.symm hr.off.2.1
            · split at h
              · cases h; exact absurd h4.symm hr.off.2.2.1
              · have h3 := (Lex.pos_eq hinv).trans
                  (ih _ sp₃ _ _ _ _ _ _ e hc₃ (by simp only [List.length_cons] at hlt; omega) h h4)
                rw [brk (col := 0) hlb] at h3
                simp [Lex.scan, h3]
        · simp only [bind, Except.bind] at h
          split at h
          · rename_i hproc; cases h
            simp [Lex.scan, hr.esc hc₁ hpeek2 hproc h4]
          · rename_i esc_result hproc
            obtain ⟨ch, s2⟩ := esc_result
            obtain ⟨ds, rest', col', rfl, hds, hc₂⟩ := escape_land hc₁ hpeek2 hproc
            have h3 := Lex.scan_false_run ds hds
              (ih _ _ _ _ _ _ _ _ e hc₂ (by simp only [List.length_append] at hl; simp only []; omega) h h4)
            simp [Lex.scan, h3]
      · rename_i hpeek2; cases h
        obtain rfl : rest = [] := chars_nil hc₁ hpeek2
        exact hr.dangling h4.symm
    · rename_i c hne_dq hne_bs hpeek
      obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
      have hq : c ≠ '"' := by rintro rfl; exact hne_dq rfl
      have hb : c ≠ '\\' := by rintro rfl; exact hne_bs rfl
      simp only [List.length_cons] at hl
      split at h
      · rename_i hlb
        simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · rename_i hfold; cases h; exact absurd ((fold_ctors hfold).symm.trans h4).symm hr.off.1
        · rename_i fold_result hfold
          obtain ⟨folded, s_fold⟩ := fold_result
          obtain ⟨_, _, sp₃, hbr, hem, hpre, hc₃⟩ := foldQuotedNewlines_prod sc _ c hcorr hpeek hlb hfold
          have hinv := (hw.sbbreak hbr).trans ((hw.gstar_slEmpty hem).trans (hw.flowLinePrefix hpre))
          have hlt := fold_lt hbr hem hpre
          split at h
          · cases h; exact absurd h4.symm hr.off.2.1
          · split at h
            · cases h; exact absurd h4.symm hr.off.2.2.1
            · exact (Lex.pos_eq hinv).trans
                (ih _ sp₃ _ _ _ _ _ _ e hc₃ (by simp only [List.length_cons] at hlt; omega) h h4)
      · rename_i hlb
        split at h
        · rename_i hctl; cases h
          rw [Lex.scan_cons hq hb, hr.ch c h4.symm (by simpa using hlb) (by simpa using hctl), Bool.false_and]
        · have hc₁ := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek)
            (by rintro rfl; exact hlb (by decide)) (by rintro rfl; exact hlb (by decide))
          rw [Lex.scan_cons hq hb, ih _ _ _ _ _ _ _ _ e hc₁ (by simp only []; omega) h h4, Bool.and_false]

/-- The content dispatch at a `"` raises constructor `k` only off the reading of the text behind the quote. -/
lemma dispatch_walk {L : Lex} {k : Nat} (hw : WsInv L.pos) (hr : L.Raises k) {p : ScannerState} {q : SurfPos}
    {e : ScanError} (hq : ScannerSurfCorr p q) (hpk : p.peek? = some '"')
    (h : scanNextToken_dispatchContent p '"' = .error e) (h4 : e.ctorIdx = k) :
    ∃ rest, q = ⟨'"' :: rest, p.col⟩ ∧ L.scan rest = false := by
  obtain ⟨rest, rfl⟩ := peek_some_sp hq hpk
  refine ⟨rest, rfl, ?_⟩
  have hc₁ := advance_non_newline_corr p _ rest hq (peek_some_has_more hpk) (by decide) (by decide)
  cases hs : scanDoubleQuoted p with
  | ok s' => simp [scanNextToken_dispatchContent, hs, bind, Except.bind, pure, Except.pure] at h
  | error e' =>
    obtain rfl : e' = e := by
      simpa [scanNextToken_dispatchContent, hs, bind, Except.bind, pure, Except.pure] using h
    unfold scanDoubleQuoted at hs
    simp only [bind, Except.bind] at hs
    split at hs
    · rename_i hloop; cases hs
      exact loop_walk hw hr _ _ _ _ _ _ _ _ _ _ hc₁ (advance_inputEnd p ▸ fuel_of_corr hc₁) hloop h4
    · repeat' split at hs
      all_goals first
        | (cases hs; done)
        | (rename_i ht; cases hs; exact absurd ((trailing_ctors ht).symm.trans h4).symm hr.off.2.2.2)

/-- **A site of the double-quoted loop, once**: constructor `k` is not raised at a `"` of a member's scan, for any
reading the grammar's characters have (`Reads`) and the raise lacks (`Raises k`); behind `Owed i s`, a HYPOTHESIS,
and behind `QuoteReading`, which is OPEN. -/
lemma site_walk {L : Lex} {k : Nat} (hR : L.Reads) (hr : L.Raises k) (R : QuoteReading) {i : String}
    {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) (hO : Owed i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '"')))
    (h : scanNextToken_dispatchContent (adOf p) '"' = .error e) : e.ctorIdx ≠ k := by
  intro h4
  obtain ⟨sp, hs⟩ := corr_of_prefix path
  obtain ⟨q, hq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hs p _ hpre
  obtain ⟨n, c, y, hdq⟩ := (R i s p '"' q m path hO hpre hq).1 rfl
  have hpk : (adOf p).peek? = some '"' := by
    have := L4YAML.Proofs.StreamAccum.preprocess_some_peek hpre
    unfold adOf; split <;> exact this
  obtain ⟨rest, rfl, hf⟩ := dispatch_walk (Lex.pos_ws hR) hr
    (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq) hpk h h4
  exact absurd (Lex.dq_reads hR hdq) (by simp [hf])

/-- the constructors `processEscape` raises at a character -/
lemma escape_ctors {s : ScannerState} {c : Char} {e : ScanError} (hpk : s.peek? = some c)
    (h : processEscape s = .error e) : e.ctorIdx = 4 ∨ e.ctorIdx = 5 ∨ e.ctorIdx = 6 := by
  have hex : ∀ {s : ScannerState} {n : Nat}, parseHexEscape s n = .error e → e.ctorIdx = 5 ∨ e.ctorIdx = 6 := by
    intro s n h
    unfold parseHexEscape at h
    dsimp only [] at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; first | exact .inl rfl | exact .inr rfl)
  unfold processEscape at h
  split at h
  · rename_i hn; rw [hpk] at hn; cases hn
  · dsimp only [] at h
    split at h <;> first | (cases h; done) | (have := hex h; omega) | (cases h; exact .inl rfl)

/-! ## Site C294, leaf 2: `unterminatedScalar` -/

/-- the text has a closing quote -/
def closes : Lex := ⟨false, true, fun _ _ => true, fun _ => true⟩

/-- **`unterminatedScalar` (2) is not raised at a `"` of a member's scan** (the end of the text, C294, and the fuel's
arm, C291), behind `Owed i s` (a HYPOTHESIS) and `QuoteReading` (OPEN). -/
lemma site_2 (R : QuoteReading) {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev)
    (path : ScanPrefix i s) (hO : Owed i s) (hpre : scanNextToken_preprocess s = .ok (some (p, '"')))
    (h : scanNextToken_dispatchContent (adOf p) '"' = .error e) : e.ctorIdx ≠ 2 :=
  site_walk (L := closes) ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    ⟨fun _ => rfl, fun h => (by cases h), fun _ hpk hp h4 => (by have := escape_ctors hpk hp; omega),
      fun _ h => (by cases h), by decide⟩ R m path hO hpre h

/-! ## Site C81, leaf 5: `invalidHexEscape` -/

/-- the hex digits an escape's character asks for -/
def hexN (c : Char) : Nat := if c = 'x' then 2 else if c = 'u' then 4 else if c = 'U' then 8 else 0

lemma hexN_plain {c : Char} (h : L4YAML.Grammar.isNamedEscapeChar c ∨ c = '\n' ∨ c = '\r') : hexN c = 0 := by
  unfold hexN; repeat' split
  all_goals first | rfl | (subst_vars; exact absurd h (by decide))

instance : DecidablePred isNsHexDigit := fun c => by unfold isNsHexDigit; infer_instance

/-- behind `\x`, `\u`, `\U` the text has the escape's 2, 4, 8 hex digits -/
def hexRun : Lex := ⟨true, true,
  fun c cs => decide (hexN c ≤ cs.length) && (cs.take (hexN c)).all fun d => decide (isNsHexDigit d), fun _ => true⟩

/-- `parseHexEscape` raises `invalidHexEscape` only short of its `n` hex digits. -/
lemma hex_short {s : ScannerState} {rest : List Char} {col n : Nat} {e : ScanError}
    (hc : ScannerSurfCorr s ⟨rest, col⟩) (h : parseHexEscape s n = .error e) (h5 : e.ctorIdx = 5) :
    (decide (n ≤ rest.length) && (rest.take n).all fun d => decide (isNsHexDigit d)) = false := by
  rw [Bool.eq_false_iff]; intro hne
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hne
  obtain ⟨hn, hd⟩ := hne
  have hlen : (rest.take n).length = n := by simp [hn]
  have hcl := (collectHexDigitsLoop_accepts (rest.take n) s "" (rest.drop n) col (fun c hc => hd c hc)
    (by rw [List.take_append_drop]; exact hc)).1
  rw [hlen] at hcl
  have hl : (collectHexDigitsLoop s "" n).1.length = n := by
    rw [← String.length_toList, hcl]; simpa using hlen
  unfold parseHexEscape at h
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
  split at h <;> cases h
  cases h5

lemma hexRun_reads : hexRun.Reads := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · rintro c cs h
    simp [hexRun, hexN_plain h]
  · rintro c ds cs (⟨rfl, hl⟩ | ⟨⟨rfl, hl⟩ | ⟨rfl, hl⟩, -⟩) hd <;>
      simpa [hexRun, hexN, ← hl] using hd

lemma hexRun_raises : hexRun.Raises 5 := by
  refine ⟨fun h => (by cases h), fun h => (by cases h), ?_, fun _ h => (by cases h), by decide⟩
  intro s c rest col e hc hpk h h5
  obtain rfl : col = s.col := hc.col_eq
  unfold processEscape at h
  split at h
  · rename_i hn; rw [hpk] at hn; cases hn
  · rename_i c' hpk'
    obtain rfl : c' = c := Option.some.inj (hpk'.symm.trans hpk)
    dsimp only [] at h
    split at h <;> first
      | (cases h; done)
      | exact hex_short (advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) (by decide) (by decide)) h h5
      | (cases h; cases h5)

/-- **`invalidHexEscape` (5) is not raised at a `"` of a member's scan** (C81), behind `Owed i s` (a HYPOTHESIS) and
`QuoteReading` (OPEN). -/
lemma site_5 (R : QuoteReading) {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev)
    (path : ScanPrefix i s) (hO : Owed i s) (hpre : scanNextToken_preprocess s = .ok (some (p, '"')))
    (h : scanNextToken_dispatchContent (adOf p) '"' = .error e) : e.ctorIdx ≠ 5 :=
  site_walk hexRun_reads hexRun_raises R m path hO hpre h

/-! ## Site C331, leaf 3: `unterminatedEscape` -/

/-- no `\` ends the text -/
def escapes : Lex := ⟨true, false, fun _ _ => true, fun _ => true⟩

/-- **`unterminatedEscape` (3) is not raised at a `"` of a member's scan** (C331), behind `Owed i s` (a HYPOTHESIS)
and `QuoteReading` (OPEN). -/
lemma site_3 (R : QuoteReading) {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev)
    (path : ScanPrefix i s) (hO : Owed i s) (hpre : scanNextToken_preprocess s = .ok (some (p, '"')))
    (h : scanNextToken_dispatchContent (adOf p) '"' = .error e) : e.ctorIdx ≠ 3 :=
  site_walk (L := escapes) ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    ⟨fun h => (by cases h), fun _ => rfl, fun _ hpk hp h4 => (by have := escape_ctors hpk hp; omega),
      fun _ h => (by cases h), by decide⟩ R m path hO hpre h

/-! ## Site C100, leaf 6: `unicodeOutOfRange` -/

/-- behind `\x`, `\u`, `\U` the escape's hex digits are there and their value is a Unicode scalar value -/
def scalarRun : Lex := ⟨true, true, fun c cs => hexRun.esc c cs &&
  decide (L4YAML.Grammar.hexVal (cs.take (hexN c))).isValidChar, fun _ => true⟩

lemma hexDigit_lt {c : Char} (h : isNsHexDigit c) : L4YAML.Grammar.hexDigitVal c < 16 := by
  simp only [isNsHexDigit, ge_iff_le, Char.le_def, UInt32.le_iff_toNat_le] at h
  simp only [L4YAML.Grammar.hexDigitVal, Char.isDigit, Char.toNat, ge_iff_le, Char.le_def, UInt32.le_iff_toNat_le,
    Bool.and_eq_true, decide_eq_true_eq]
  have e1 : ('0' : Char).val.toNat = 48 := rfl
  have e2 : ('9' : Char).val.toNat = 57 := rfl
  have e3 : ('a' : Char).val.toNat = 97 := rfl
  have e4 : ('f' : Char).val.toNat = 102 := rfl
  have e5 : ('A' : Char).val.toNat = 65 := rfl
  have e6 : ('F' : Char).val.toNat = 70 := rfl
  simp only [e1, e2, e3, e4, e5, e6] at h ⊢
  split
  · omega
  · split <;> omega

lemma scalarRun_reads : scalarRun.Reads := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · rintro c cs h
    simp [scalarRun, hexRun_reads.esc c cs h, hexN_plain h, L4YAML.Grammar.hexVal]
  · intro c ds cs hc hd
    have hr := hexRun_reads.hex c ds cs hc hd
    rcases hc with ⟨rfl, hl⟩ | ⟨⟨rfl, hl⟩ | ⟨rfl, hl⟩, hv⟩
    · obtain ⟨a, b, rfl⟩ : ∃ a b, ds = [a, b] := by
        match ds, hl with
        | [a, b], _ => exact ⟨a, b, rfl⟩
      have := hexDigit_lt (hd a (by simp)); have := hexDigit_lt (hd b (by simp))
      simp only [scalarRun, hr, hexN, Bool.true_and, decide_eq_true_eq]
      simp only [↓reduceIte, List.cons_append, List.nil_append, List.take, L4YAML.Grammar.hexVal, List.foldl,
        Nat.isValidChar]
      omega
    all_goals simpa [scalarRun, hr, hexN, ← hl] using hv

lemma scalarRun_raises : scalarRun.Raises 6 := by
  refine ⟨fun h => (by cases h), fun h => (by cases h), ?_, fun _ h => (by cases h), by decide⟩
  intro s c rest col e hc hpk h h6
  obtain rfl : col = s.col := hc.col_eq
  have hex : ∀ {n : Nat}, c ≠ '\n' → c ≠ '\r' → hexN c = n → parseHexEscape s.advance n = .error e →
      scalarRun.esc c rest = false := by
    intro n h1 h2 hn h
    rw [Bool.eq_false_iff]; intro hne
    simp only [scalarRun, hexRun, hn, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hne
    obtain ⟨⟨hl, hd⟩, hv⟩ := hne
    obtain ⟨s', hok, -⟩ := L4YAML.Proofs.Acceptance.parseHexEscape_accepts (rest.take n) (rest.drop n) s.advance _ n
      (by simp [hl]) hd hv (by
        rw [List.take_append_drop]
        exact advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) h1 h2)
    rw [hok] at h; cases h
  unfold processEscape at h
  split at h
  · rename_i hn; rw [hpk] at hn; cases hn
  · rename_i c' hpk'
    obtain rfl : c' = c := Option.some.inj (hpk'.symm.trans hpk)
    dsimp only [] at h
    split at h <;> first | (cases h; done) | exact hex (by decide) (by decide) rfl h | (cases h; cases h6)

/-- **`unicodeOutOfRange` (6) is not raised at a `"` of a member's scan** (C100), behind `Owed i s` (a HYPOTHESIS)
and `QuoteReading` (OPEN). -/
lemma site_6 (R : QuoteReading) {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev)
    (path : ScanPrefix i s) (hO : Owed i s) (hpre : scanNextToken_preprocess s = .ok (some (p, '"')))
    (h : scanNextToken_dispatchContent (adOf p) '"' = .error e) : e.ctorIdx ≠ 6 :=
  site_walk scalarRun_reads scalarRun_raises R m path hO hpre h

/-! ## Site C351, leaf 23: `invalidControlChar` -/

/-- every character of the text is an `nb-json` or a break -/
def printable : Lex := ⟨true, true, fun _ _ => true, fun c => isNbJsonBool c || isLineBreakBool c⟩

lemma printable_reads : printable.Reads := by
  refine ⟨?_, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  rintro c (h | h | rfl | rfl)
  · simp [printable, (isNbJson_iff c).2 h]
  · have hv := c.valid
    simp only [isNsHexDigit, ge_iff_le, Char.le_def, UInt32.le_iff_toNat_le] at h
    have e1 : ('0' : Char).val.toNat = 48 := rfl
    have e3 : ('a' : Char).val.toNat = 97 := rfl
    have e5 : ('A' : Char).val.toNat = 65 := rfl
    simp only [e1, e3, e5] at h
    have : isNbJsonProp c := .inr ⟨UInt32.le_iff_toNat_le.2 (by
      show (0x20 : UInt32).toNat ≤ _; have : (0x20 : UInt32).toNat = 32 := rfl; omega),
      UInt32.le_iff_toNat_le.2 (by
        have : (0x10FFFF : UInt32).toNat = 1114111 := rfl
        simp only [UInt32.isValidChar, Nat.isValidChar] at hv; omega)⟩
    simp [printable, (isNbJson_iff c).2 this]
  · decide
  · decide

/-- **`invalidControlChar` (23) is not raised at a `"` of a member's scan** (C351), behind `Owed i s` (a HYPOTHESIS)
and `QuoteReading` (OPEN). -/
lemma site_23 (R : QuoteReading) {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev)
    (path : ScanPrefix i s) (hO : Owed i s) (hpre : scanNextToken_preprocess s = .ok (some (p, '"')))
    (h : scanNextToken_dispatchContent (adOf p) '"' = .error e) : e.ctorIdx ≠ 23 :=
  site_walk printable_reads
    ⟨fun h => (by cases h), fun h => (by cases h), fun _ hpk hp h4 => (by have := escape_ctors hpk hp; omega),
      fun c _ h1 h2 => (by simp [printable, h1, h2]), by decide⟩ R m path hO hpre h

/-! ## The continuation line's four sites (C315, C340 of leaf 14; C317, C343 of leaf 20): NAMED, not proved

A reading of the scalar does not exclude these raises (rows `P923`): what each would take beside the walk, stated;
tested by its text in rows `P923 N`, both sides.  Nothing below is proved, used, or paid. -/

/-- `QuoteReading` with the double-quoted reading's indentation pinned to `currentIndent + 1`. -/
def QuoteReadingAt : Prop := ∀ (i : String) (s p : ScannerState) (c : Char) (q : SurfPos),
  (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s → scanNextToken_preprocess s = .ok (some (p, c)) →
  ScannerSurfCorr p q →
  (c = '"' → ∃ k y, SCDoubleQuoted (p.currentIndent + 1).toNat k q y) ∧ (c = '\'' → ∃ n k y, SCSingleQuoted n k q y)

/-- the pinned reading is a strengthening: one premise in `QuoteReading`'s place serves every site behind it -/
lemma QuoteReadingAt.reading (R : QuoteReadingAt) : QuoteReading := fun i s p c q m path hO hpre hq =>
  ⟨fun hc => ⟨_, (R i s p c q m path hO hpre hq).1 hc⟩, (R i s p c q m path hO hpre hq).2⟩

/-- a document marker at the head of a line -/
def marker (cs : List Char) : Bool :=
  (cs.take 3 == ['-', '-', '-'] || cs.take 3 == ['.', '.', '.']) &&
    match cs.drop 3 with | [] => true | c :: _ => c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- No double-quoted reading from a member's landing on `"` has a break in front of a document marker inside it. -/
def NoMarkerInQuote : Prop := ∀ (i : String) (s p : ScannerState) (q y : SurfPos) (n : Nat) (k : YamlContext),
  (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s → scanNextToken_preprocess s = .ok (some (p, '"')) →
  ScannerSurfCorr p q → SCDoubleQuoted n k q y →
  ∀ j, j < q.chars.length - y.chars.length → (q.chars[j]? = some '\n' ∨ q.chars[j]? = some '\r') →
  marker (q.chars.drop (j + 1)) = false

/-- the statement of a site: constructor `k` is not raised at a `"` of a member's scan where `Owed` holds -/
def SiteUnraised (k : Nat) : Prop := ∀ {i : String} {s p : ScannerState} {e : ScanError},
  (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s → scanNextToken_preprocess s = .ok (some (p, '"')) →
  scanNextToken_dispatchContent (adOf p) '"' = .error e → e.ctorIdx ≠ k

/-- sites C317 and C343, behind the pinned reading: STATED, not proved -/
def Site20 : Prop := QuoteReadingAt → SiteUnraised 20

/-- sites C315 and C340, behind `QuoteReading` and the member's fact: STATED, not proved -/
def Site14 : Prop := QuoteReading → NoMarkerInQuote → SiteUnraised 14

end L4YAML.Tests.Guards.DoubleQuotedWalk
