module
public import L4YAML.Proofs.GrammarEquivalence.GrammarQuoteFloor
public import L4YAML.Proofs.GrammarEquivalence.QuotedMarkerWalk

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
namespace L4YAML.Tests.Guards.QuotedSentinel

/-- Append a non-whitespace nonquote sentinel. A raw scan of an unterminated
quote consumes the sentinel; a closed quote preserves it in its suffix. -/
def tail (s : SurfPos) : SurfPos := ⟨s.chars++['x'],s.col⟩
def dqSent (s : SurfPos) : SurfPos := dqScan (tail s).chars s.col
def sqSent (s : SurfPos) : SurfPos := sqScan (tail s).chars s.col
lemma dqSent_ws : WsInv dqSent := by
  constructor <;> intro cs col <;> simp [dqSent,tail,dqScan]
lemma sqSent_ws : WsInv sqSent := by
  constructor <;> intro cs col <;> simp [sqSent,tail,sqScan]

lemma dqChar_scan_sent {a m : SurfPos} (h : SNbDoubleChar a m) : dqSent a = dqSent m := by
  cases h with
  | plain c rest col hb hbs hdq =>
    have hb' := not_break_iff.mp (not_lineBreak_of_nbJson hb)
    simp [dqSent, tail, dqScan, hbs, hb']
  | escape ec rest col hv =>
    have := namedEscape_not_break hv
    simp [dqSent, tail, dqScan, this]
  | hexEscape2 rest col h1 h2 hh1 hh2 =>
    simp only [dqSent, tail, List.cons_append, dqScan, dqScan_hex hh1, dqScan_hex hh2]
    simp
  | hexEscape4 rest col h1 h2 h3 h4 hh1 hh2 hh3 hh4 _ =>
    simp only [dqSent, tail, List.cons_append, dqScan, dqScan_hex hh1, dqScan_hex hh2, dqScan_hex hh3, dqScan_hex hh4]
    simp
  | hexEscape8 rest col h1 h2 h3 h4 h5 h6 h7 h8 hh1 hh2 hh3 hh4 hh5 hh6 hh7 hh8 _ =>
    simp only [dqSent, tail, List.cons_append, dqScan, dqScan_hex hh1, dqScan_hex hh2, dqScan_hex hh3, dqScan_hex hh4,
      dqScan_hex hh5, dqScan_hex hh6, dqScan_hex hh7, dqScan_hex hh8]
    simp

lemma dqOneLine_scan_sent {a m : SurfPos} (h : SNbDoubleOneLine a m) : dqSent a = dqSent m := by
  induction h with
  | nil => rfl
  | cons => rename_i h₁ _ ih; exact (dqChar_scan_sent h₁).trans ih

lemma dqEscaped_scan_sent {n : Nat} {a m : SurfPos} (h : SSDoubleEscaped n a m) :
    dqSent a = dqSent m := by
  cases h with
  | mk =>
    refine (dqSent_ws.gstar_sswhite ‹GStar SSWhite _ _›).trans ?_
    refine Eq.trans ?_ ((dqSent_ws.gstar_slEmpty ‹GStar (SLEmpty n .flowIn) _ _›).trans
      (dqSent_ws.flowLinePrefix ‹SFlowLinePrefix n _ _›))
    cases ‹GLit '\\' _ _›
    cases ‹SBNonContent _ _› <;> simp [dqSent, tail, dqScan]

lemma dqBreak_scan_sent {n : Nat} {a m : SurfPos} (h : SSDoubleBreak n a m) : dqSent a = dqSent m := by
  cases h with
  | escaped => exact dqEscaped_scan_sent ‹SSDoubleEscaped n _ _›
  | flowFold =>
    exact (dqSent_ws.sbbreak ‹SBBreak _ _›).trans
      ((dqSent_ws.gstar_slEmpty ‹GStar (SLEmpty n .flowIn) _ _›).trans
        (dqSent_ws.flowLinePrefix ‹SFlowLinePrefix n _ _›))

lemma dqMulti_scan_sent {n : Nat} {a m : SurfPos} (h : SNbDoubleMultiLine n a m) :
    dqSent a = dqSent m := by
  induction h with
  | single => exact dqOneLine_scan_sent ‹SNbDoubleOneLine _ _›
  | multi =>
    rename_i ih
    have e1 := dqOneLine_scan_sent ‹SNbDoubleOneLine _ _›
    have e2 := dqBreak_scan_sent ‹SSDoubleBreak n _ _›
    exact e1.trans (e2.trans ih)

lemma dqText_scan_sent {n : Nat} {c : YamlContext} {a m : SurfPos} (h : SNbDoubleText n c a m) :
    dqSent a = dqSent m := by
  cases c <;> simp only [SNbDoubleText] at h
  all_goals first | exact dqMulti_scan_sent h | exact dqOneLine_scan_sent h

lemma dq_end_sent {n : Nat} {c : YamlContext} {rest : List Char} {col : Nat} {m : SurfPos}
    (h : SCDoubleQuoted n c ⟨'"' :: rest, col⟩ m) : tail m = dqScan (rest++['x']) (col + 1) := by
  cases h with
  | mk =>
    cases ‹GLit '"' ⟨'"' :: rest, col⟩ _›
    have h1 := dqText_scan_sent ‹SNbDoubleText n c _ _›
    cases ‹GLit '"' _ m›
    simp [dqSent, tail, dqScan] at h1
    simp [tail]
    exact h1.symm

lemma sqChar_scan_sent {a m : SurfPos} (h : SNbSingleChar a m) : sqSent a = sqSent m := by
  cases h with
  | plain c rest col hb hsq =>
    have hb' := not_break_iff.mp (not_lineBreak_of_nbJson hb)
    simp [sqSent, tail, sqScan, hsq, hb']
  | escapedQuote rest col => simp [sqSent, tail, sqScan]

lemma sqOneLine_scan_sent {a m : SurfPos} (h : SNbSingleOneLine a m) : sqSent a = sqSent m := by
  induction h with
  | nil => rfl
  | cons => rename_i h₁ _ ih; exact (sqChar_scan_sent h₁).trans ih

lemma sqMulti_scan_sent {n : Nat} {a m : SurfPos} (h : SNbSingleMultiLine n a m) :
    sqSent a = sqSent m := by
  induction h with
  | single => exact sqOneLine_scan_sent ‹SNbSingleOneLine _ _›
  | multi =>
    rename_i ih
    have e1 := sqOneLine_scan_sent ‹SNbSingleOneLine _ _›
    have e2 := sqSent_ws.sbbreak ‹SBBreak _ _›
    have e3 := sqSent_ws.gstar_slEmpty ‹GStar (SLEmpty n .flowIn) _ _›
    have e4 := sqSent_ws.flowLinePrefix ‹SFlowLinePrefix n _ _›
    exact e1.trans (e2.trans (e3.trans (e4.trans ih)))

lemma sqText_scan_sent {n : Nat} {c : YamlContext} {a m : SurfPos} (h : SNbSingleText n c a m) :
    sqSent a = sqSent m := by
  cases c <;> simp only [SNbSingleText] at h
  all_goals first | exact sqMulti_scan_sent h | exact sqOneLine_scan_sent h

lemma sqScan_close_sent {rest : List Char} {col : Nat} (hm : NotQuote ⟨rest, col + 1⟩) :
    sqScan (('\'' :: rest)++['x']) col = tail ⟨rest, col + 1⟩ := by
  cases rest with
  | nil => simp [sqScan,tail]
  | cons d ds =>
    have hd : d ≠ '\'' := fun hd => hm ds (col + 1) (by subst hd; rfl)
    simp [sqScan, hd,tail]

lemma sq_end_sent {n : Nat} {c : YamlContext} {rest : List Char} {col : Nat} {m : SurfPos}
    (h : SCSingleQuoted n c ⟨'\'' :: rest, col⟩ m) (hm : NotQuote m) :
    tail m = sqScan (rest++['x']) (col + 1) := by
  cases h with
  | mk =>
    cases ‹GLit '\'' ⟨'\'' :: rest, col⟩ _›
    have h1 := sqText_scan_sent ‹SNbSingleText n c _ _›
    cases ‹GLit '\'' _ m›
    simp only [sqSent,tail,List.cons_append] at h1
    simp [tail]
    have hh := sqScan_close_sent hm
    simp only [List.cons_append,tail] at hh
    rw [hh] at h1
    exact h1.symm


end L4YAML.Tests.Guards.QuotedSentinel
