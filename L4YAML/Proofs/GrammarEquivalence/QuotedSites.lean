module
public import L4YAML.Proofs.GrammarEquivalence.DirectiveLine
public import L4YAML.Proofs.GrammarEquivalence.OwedStatement

@[expose] public section

/-!
# The quoted-scalar sites behind the cursor's reading at a quote (item 913)

A double-quoted scalar read from its opening quote, on both sides, by one lexical function of the text behind the
quote: `escScan` says every `\` in front of the closing quote stands in front of a character `processEscape` takes
or a break.  The grammar's `c-double-quoted` holds it (`dq_escapes`); the scanner's loop refutes it where it raises
`unknownEscape` (`loop_escapes`).  The site (`site_4`) takes `Owed i s` and reads its cursor through `QuoteReading`,
which is OPEN: no lemma here derives it from `Owed`.  Capstone 7.7, the `scans` leaves of the quoted scalars; no leaf
is paid.
-/

namespace L4YAML.Tests.Guards.QuotedSites
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix corr_of_prefix adOf)
open L4YAML.Proofs.ScalarProduction (peek_some_sp peek_some_has_more parseHexEscape_prod foldQuotedNewlines_prod)
open L4YAML.Tests.Guards.OwedStatement (Owed)

/-! ## The lexical reading -/

/-- a character `processEscape` takes behind a `\` -/
def escChar (c : Char) : Bool := decide (L4YAML.Grammar.isNamedEscapeChar c) || c == 'x' || c == 'u' || c == 'U'

/-- The text behind an opening `"`, to the closing one: each `\` is in front of an escape's character or a break. -/
def escScan : List Char → Bool
  | [] => true
  | '"' :: _ => true
  | '\\' :: [] => true
  | '\\' :: c :: cs => (escChar c || c == '\n' || c == '\r') && escScan cs
  | _ :: cs => escScan cs

/-- `escScan` as a position, for `WsInv`'s lemmas. -/
def escP (s : SurfPos) : SurfPos := ⟨[], (escScan s.chars).toNat⟩

lemma escP_ws : WsInv escP := by
  constructor <;> intro cs col <;> simp [escP, escScan]

lemma escP_false {a m : SurfPos} (h : escP a = escP m) (hm : escScan m.chars = false) : escScan a.chars = false := by
  have h' := congrArg SurfPos.col h
  simp only [escP, hm] at h'
  cases ha : escScan a.chars <;> simp_all

lemma escScan_hex {c : Char} (h : isNsHexDigit c) (cs : List Char) : escScan (c :: cs) = escScan cs := by
  obtain ⟨h1, h2, -, -⟩ := hex_facts h
  simp [escScan, h2]

lemma escScan_other {c : Char} (h1 : c ≠ '"') (h2 : c ≠ '\\') (cs : List Char) : escScan (c :: cs) = escScan cs := by
  simp [escScan, h2]

lemma escScan_run {rest : List Char} : ∀ consumed : List Char, (∀ c ∈ consumed, isNsHexDigit c) →
    escScan (consumed ++ rest) = escScan rest
  | [], _ => rfl
  | c :: cs, h => (escScan_hex (h c (by simp)) _).trans (escScan_run cs fun d hd => h d (by simp [hd]))

/-! ## The grammar's side -/

lemma char_esc {a m : SurfPos} (h : SNbDoubleChar a m) : escP a = escP m := by
  cases h with
  | plain c rest col hb hbs hdq => simp [escP, escScan, hbs]
  | escape ec rest col hv => simp [escP, escScan, escChar, hv]
  | hexEscape2 rest col h1 h2 hh1 hh2 =>
    simp only [escP, escScan, escScan_hex hh1, escScan_hex hh2]
    simp [escChar]
  | hexEscape4 rest col h1 h2 h3 h4 hh1 hh2 hh3 hh4 _ =>
    simp only [escP, escScan, escScan_hex hh1, escScan_hex hh2, escScan_hex hh3, escScan_hex hh4]
    simp [escChar]
  | hexEscape8 rest col h1 h2 h3 h4 h5 h6 h7 h8 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8 _ =>
    simp only [escP, escScan, escScan_hex hh1, escScan_hex hh2, escScan_hex hh3, escScan_hex hh4,
      escScan_hex hh5, escScan_hex hh6, escScan_hex hh7, escScan_hex hh8]
    simp [escChar]

lemma line_esc {a m : SurfPos} (h : SNbDoubleOneLine a m) : escP a = escP m := by
  induction h with
  | nil => rfl
  | cons => rename_i h₁ _ ih; exact (char_esc h₁).trans ih

lemma break_esc {n : Nat} {a m : SurfPos} (h : SSDoubleBreak n a m) : escP a = escP m := by
  cases h with
  | escaped =>
    cases ‹SSDoubleEscaped n _ _› with
    | mk =>
      refine (escP_ws.gstar_sswhite ‹GStar SSWhite _ _›).trans ?_
      refine Eq.trans ?_ ((escP_ws.gstar_slEmpty ‹GStar (SLEmpty n .flowIn) _ _›).trans
        (escP_ws.flowLinePrefix ‹SFlowLinePrefix n _ _›))
      cases ‹GLit '\\' _ _›
      cases ‹SBNonContent _ _› <;> simp [escP, escScan]
  | flowFold =>
    exact (escP_ws.sbbreak ‹SBBreak _ _›).trans
      ((escP_ws.gstar_slEmpty ‹GStar (SLEmpty n .flowIn) _ _›).trans
        (escP_ws.flowLinePrefix ‹SFlowLinePrefix n _ _›))

lemma text_esc {n : Nat} {c : YamlContext} {a m : SurfPos} (h : SNbDoubleText n c a m) : escP a = escP m := by
  have multi : ∀ {a m : SurfPos}, SNbDoubleMultiLine n a m → escP a = escP m := by
    intro a m h
    induction h with
    | single => exact line_esc ‹SNbDoubleOneLine _ _›
    | multi => rename_i ih; exact (line_esc ‹SNbDoubleOneLine _ _›).trans ((break_esc ‹SSDoubleBreak n _ _›).trans ih)
  cases c <;> simp only [SNbDoubleText] at h
  all_goals first | exact multi h | exact line_esc h

/-- **The grammar's reading**: behind the opening quote of a `c-double-quoted`, every `\` is an escape's. -/
lemma dq_escapes {n : Nat} {c : YamlContext} {rest : List Char} {col : Nat} {m : SurfPos}
    (h : SCDoubleQuoted n c ⟨'"' :: rest, col⟩ m) : escScan rest = true := by
  cases h with
  | mk =>
    cases ‹GLit '"' ⟨'"' :: rest, col⟩ _›
    have h1 := congrArg SurfPos.col (text_esc ‹SNbDoubleText n c _ _›)
    cases ‹GLit '"' _ m›
    simp only [escP, escScan] at h1
    cases hr : escScan rest <;> simp_all

/-! ## The scanner's side -/

lemma fold_ctor {s : ScannerState} {e : ScanError} (h : foldQuotedNewlines s = .error e) : e.ctorIdx ≠ 4 := by
  unfold foldQuotedNewlines at h
  simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure, bind, Except.bind] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact Nat.ne_of_beq_eq_false rfl)

lemma hex_ctor {s : ScannerState} {n : Nat} {e : ScanError} (h : parseHexEscape s n = .error e) : e.ctorIdx ≠ 4 := by
  unfold parseHexEscape at h
  dsimp only [] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact Nat.ne_of_beq_eq_false rfl)

lemma trailing_ctor {s : ScannerState} {ie : Nat} {e : ScanError} (h : validateTrailingContent s ie = .error e) :
    e.ctorIdx ≠ 4 := by
  unfold validateTrailingContent at h
  simp only [throw, throwThe, MonadExceptOf.throw, pure, Except.pure] at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases h; exact Nat.ne_of_beq_eq_false rfl)

/-- `processEscape` raises `unknownEscape` at a character that is no escape's. -/
lemma escape_ctor {s : ScannerState} {c : Char} {e : ScanError} (hpk : s.peek? = some c)
    (h : processEscape s = .error e) (h4 : e.ctorIdx = 4) : escChar c = false := by
  unfold processEscape at h
  split at h
  · rename_i hn; rw [hpk] at hn; cases hn
  · rename_i c' hpk'
    obtain rfl : c' = c := Option.some.inj (hpk'.symm.trans hpk)
    dsimp only [] at h
    split at h <;> first
      | (cases h; done)
      | exact absurd h4 (hex_ctor h)
      | (unfold escChar L4YAML.Grammar.isNamedEscapeChar L4YAML.Grammar.resolveNamedEscape; split <;> simp_all)

lemma hex_land {s s' : ScannerState} {c ch : Char} {rest : List Char} {n : Nat}
    (hc : ScannerSurfCorr s ⟨c :: rest, s.col⟩) (hpk : s.peek? = some c) (hnl : c ≠ '\n') (hcr : c ≠ '\r')
    (h : parseHexEscape s.advance n = .ok (ch, s')) : ∃ sp, ScannerSurfCorr s' sp ∧ escScan sp.chars = escScan rest := by
  obtain ⟨consumed, rest', hch, -, hhex, hc', -⟩ := parseHexEscape_prod s.advance rest _ n
    (advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) hnl hcr) h
  exact ⟨_, hc', by rw [hch]; exact (escScan_run consumed hhex).symm⟩

/-- An escape the scanner takes: where it lands, the reading is what it was behind the escape's character. -/
lemma escape_land {s s' : ScannerState} {c ch : Char} {rest : List Char} {col : Nat}
    (hc : ScannerSurfCorr s ⟨c :: rest, col⟩) (hpk : s.peek? = some c) (h : processEscape s = .ok (ch, s')) :
    ∃ sp, ScannerSurfCorr s' sp ∧ escScan sp.chars = escScan rest := by
  obtain rfl : col = s.col := hc.col_eq
  unfold processEscape at h
  split at h
  · simp at h
  · rename_i c' hpk'
    obtain rfl : c' = c := Option.some.inj (hpk'.symm.trans hpk)
    dsimp only [] at h
    split at h <;> first
      | exact hex_land hc hpk (by decide) (by decide) h
      | (obtain ⟨-, rfl⟩ := h
         exact ⟨_, advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) (by decide) (by decide), rfl⟩)
      | (simp at h)

lemma break_cases {c : Char} (h : isLineBreakBool c = true) : c = '\n' ∨ c = '\r' := by
  simpa [isLineBreakBool, isLineFeedBool, isCarriageReturnBool] using h

/-- **The scanner's reading**: the double-quoted loop raises `unknownEscape` only where the text behind the opening
quote has a `\` that is no escape's. -/
lemma loop_escapes (fuel : Nat) : ∀ (sc : ScannerState) (sp : SurfPos) (content : String) (startPos : YamlPos)
    (inFlow : Bool) (ci : Int) (ie pl : Nat) (e : ScanError), ScannerSurfCorr sc sp →
    collectDoubleQuotedLoop sc content fuel startPos inFlow ci ie pl = .error e → e.ctorIdx = 4 →
    escScan sp.chars = false := by
  induction fuel with
  | zero => intro sc sp content startPos inFlow ci ie pl e _ h h4; simp [collectDoubleQuotedLoop] at h; subst h; cases h4
  | succ fuel ih =>
    intro sc sp content startPos inFlow ci ie pl e hcorr h h4
    unfold collectDoubleQuotedLoop at h
    split at h
    · cases h; cases h4
    · cases h
    · rename_i hpeek
      obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
      have hc₁ := advance_non_newline_corr sc _ rest hcorr (peek_some_has_more hpeek) (by decide) (by decide)
      dsimp only [] at h
      split at h
      · rename_i c2 hpeek2
        obtain ⟨rest2, hr2⟩ := peek_some_sp hc₁ hpeek2
        obtain rfl : rest = c2 :: rest2 := congrArg SurfPos.chars hr2
        split at h
        · rename_i hlb
          simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
          split at h
          · rename_i hfold; cases h; exact absurd h4 (fold_ctor hfold)
          · rename_i fold_result hfold
            obtain ⟨folded, s_fold⟩ := fold_result
            obtain ⟨_, _, sp₃, hbr, hem, hpre, hc₃⟩ := foldQuotedNewlines_prod sc.advance _ c2 hc₁ hpeek2 hlb hfold
            have hinv := (escP_ws.sbbreak hbr).trans ((escP_ws.gstar_slEmpty hem).trans (escP_ws.flowLinePrefix hpre))
            split at h
            · cases h; exact absurd h4 (Nat.ne_of_beq_eq_false rfl)
            · split at h
              · cases h; exact absurd h4 (Nat.ne_of_beq_eq_false rfl)
              · have h3 := escP_false hinv (ih _ sp₃ _ _ _ _ _ _ e hc₃ h h4)
                rcases break_cases hlb with rfl | rfl <;> simpa [escScan] using h3
        · rename_i hlb
          simp only [bind, Except.bind] at h
          split at h
          · rename_i hproc; cases h
            have hx := escape_ctor hpeek2 hproc h4
            have hb : c2 ≠ '\n' ∧ c2 ≠ '\r' := ⟨by rintro rfl; exact hlb (by decide), by rintro rfl; exact hlb (by decide)⟩
            simp [escScan, hx, hb.1, hb.2]
          · rename_i esc_result hproc
            obtain ⟨ch, s2⟩ := esc_result
            obtain ⟨sp₂, hc₂, he₂⟩ := escape_land hc₁ hpeek2 hproc
            have h3 := ih _ sp₂ _ _ _ _ _ _ e hc₂ h h4
            rw [he₂] at h3
            simp [escScan, h3]
      · cases h; exact absurd h4 (Nat.ne_of_beq_eq_false rfl)
    · rename_i c hne_dq hne_bs hpeek
      obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
      split at h
      · rename_i hlb
        simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
        split at h
        · rename_i hfold; cases h; exact absurd h4 (fold_ctor hfold)
        · rename_i fold_result hfold
          obtain ⟨folded, s_fold⟩ := fold_result
          obtain ⟨_, _, sp₃, hbr, hem, hpre, hc₃⟩ := foldQuotedNewlines_prod sc _ c hcorr hpeek hlb hfold
          have hinv := (escP_ws.sbbreak hbr).trans ((escP_ws.gstar_slEmpty hem).trans (escP_ws.flowLinePrefix hpre))
          split at h
          · cases h; exact absurd h4 (Nat.ne_of_beq_eq_false rfl)
          · split at h
            · cases h; exact absurd h4 (Nat.ne_of_beq_eq_false rfl)
            · exact escP_false hinv (ih _ sp₃ _ _ _ _ _ _ e hc₃ h h4)
      · rename_i hlb
        split at h
        · cases h; exact absurd h4 (Nat.ne_of_beq_eq_false rfl)
        · have hc₁ := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek)
            (by rintro rfl; exact hlb (by decide)) (by rintro rfl; exact hlb (by decide))
          have h3 := ih _ _ _ _ _ _ _ _ e hc₁ h h4
          exact (escScan_other (by rintro rfl; exact hne_dq rfl) (by rintro rfl; exact hne_bs rfl) rest).trans h3

/-- The content dispatch at a `"` raises `unknownEscape` only off the reading of the text behind the quote. -/
lemma dispatch_escapes {p : ScannerState} {q : SurfPos} {e : ScanError} (hq : ScannerSurfCorr p q)
    (hpk : p.peek? = some '"') (h : scanNextToken_dispatchContent p '"' = .error e) (h4 : e.ctorIdx = 4) :
    ∃ rest, q = ⟨'"' :: rest, p.col⟩ ∧ escScan rest = false := by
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
      exact loop_escapes _ _ _ _ _ _ _ _ _ _ hc₁ hloop h4
    · repeat' split at hs
      all_goals first | (cases hs; done) | (rename_i ht; cases hs; exact absurd h4 (trailing_ctor ht))

/-! ## The site -/

/-- **The cursor's reading at a quote: OPEN.**  Where the preprocess of a state of a member's scan with `Owed` lands on
a quote, the grammar reads a quoted scalar from the landing.  It is the first-character reading of `Owed.here`'s head,
tails and rest at a quote, the one the two quoted `here` arms of `OwedStepSplit` need; nothing here proves it. -/
def QuoteReading : Prop := ∀ (i : String) (s p : ScannerState) (c : Char) (q : SurfPos), (∃ ev, TraceOf i ev) →
  ScanPrefix i s → Owed i s → scanNextToken_preprocess s = .ok (some (p, c)) → ScannerSurfCorr p q →
  (c = '"' → ∃ n k y, SCDoubleQuoted n k q y) ∧ (c = '\'' → ∃ n k y, SCSingleQuoted n k q y)

/-- **`unknownEscape` (4) is not raised at a `"` of a member's scan**, behind `Owed i s`, which is a HYPOTHESIS (the
interface the step split pays), and behind `QuoteReading`, which is OPEN: the cursor is used through it alone. -/
lemma site_4 (R : QuoteReading) {i : String} {s p : ScannerState} {e : ScanError} (m : ∃ ev, TraceOf i ev)
    (path : ScanPrefix i s) (hO : Owed i s) (hpre : scanNextToken_preprocess s = .ok (some (p, '"')))
    (h : scanNextToken_dispatchContent (adOf p) '"' = .error e) : e.ctorIdx ≠ 4 := by
  intro h4
  obtain ⟨sp, hs⟩ := corr_of_prefix path
  obtain ⟨q, hq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hs p _ hpre
  obtain ⟨n, k, y, hdq⟩ := (R i s p '"' q m path hO hpre hq).1 rfl
  have hpk : (adOf p).peek? = some '"' := by
    have := L4YAML.Proofs.StreamAccum.preprocess_some_peek hpre
    unfold adOf; split <;> exact this
  obtain ⟨rest, rfl, hf⟩ := dispatch_escapes (L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hq) hpk h h4
  exact absurd (dq_escapes hdq) (by simp [hf])

end L4YAML.Tests.Guards.QuotedSites
