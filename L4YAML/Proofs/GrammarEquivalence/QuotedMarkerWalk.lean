module
public import L4YAML.Proofs.GrammarEquivalence.GrammarRenewalQuote
public import L4YAML.Proofs.GrammarEquivalence.GrammarDocumentWindow

@[expose] public section
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.ScalarProduction (peek_some_sp peek_some_has_more foldQuotedNewlines_prod parseHexEscape_prod)
open L4YAML.Tests.Guards.DoubleQuotedWalk (fold_lt fold_ctors trailing_ctors chars_nil)
open L4YAML.Tests.Guards.FlowPlainExactMarker
namespace L4YAML.Tests.Guards.QuotedMarkerWalk

lemma dq_le (cs : List Char) (col : Nat) : (dqScan cs col).chars.length≤cs.length := by
  fun_induction dqScan cs col <;> simp_all <;> omega
lemma sq_le (cs : List Char) (col : Nat) : (sqScan cs col).chars.length≤cs.length := by
  fun_induction sqScan cs col <;> simp_all <;> omega
lemma dq_short (cs : List Char) (col : Nat) : cs≠[] → (dqScan cs col).chars.length<cs.length := by
  fun_induction dqScan cs col <;> simp_all
  · rename_i c cs col ih
    have hh := dq_le cs (if c='\n' ∨ c='\r' then 0 else col+2)
    omega
  · rename_i c cs col h1 h2 h3 ih
    have hh := dq_le cs (if c='\n' ∨ c='\r' then 0 else col+1)
    omega
lemma sq_short (cs : List Char) (col : Nat) : cs≠[] → (sqScan cs col).chars.length<cs.length := by
  fun_induction sqScan cs col <;> simp_all
  · rename_i cs col ih
    have hh := sq_le cs (col+2)
    omega
  · rename_i c cs col h1 ih
    have hh := sq_le cs (if c='\n' ∨ c='\r' then 0 else col+1)
    omega




lemma escape_land_col {s s' : ScannerState} {c ch : Char} {rest : List Char} {col : Nat}
    (hc : ScannerSurfCorr s ⟨c :: rest, col⟩) (hpk : s.peek? = some c) (h : processEscape s = .ok (ch, s')) :
    ∃ ds rest', rest = ds ++ rest' ∧ (∀ d ∈ ds, isNsHexDigit d) ∧
        ScannerSurfCorr s' ⟨rest',col+1+ds.length⟩ := by
  obtain rfl : col = s.col := hc.col_eq
  have hex : ∀ {n : Nat}, c ≠ '\n' → c ≠ '\r' → parseHexEscape s.advance n = .ok (ch, s') →
      ∃ ds rest', rest = ds ++ rest' ∧ (∀ d ∈ ds, isNsHexDigit d) ∧ ScannerSurfCorr s' ⟨rest',s.col+1+ds.length⟩ := by
    intro n h1 h2 h
    obtain ⟨ds,r,hch,hl,hhex,hc',_⟩ := parseHexEscape_prod s.advance rest _ n
      (advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) h1 h2) h
    exact ⟨ds,r,hch,hhex,by rw [hl]; exact hc'⟩
  unfold processEscape at h
  split at h
  · simp at h
  · rename_i c' hpk'
    obtain rfl : c'=c := Option.some.inj (hpk'.symm.trans hpk)
    dsimp only [] at h
    split at h <;> first
      | exact hex (by decide) (by decide) h
      | (obtain ⟨_,rfl⟩ := h
         exact ⟨[],rest,rfl,by simp,by simpa using advance_non_newline_corr s _ rest hc (peek_some_has_more hpk) (by decide) (by decide)⟩)
      | simp at h

lemma dq_hex_run {rest : List Char} : ∀ ds : List Char, (∀ d ∈ ds, isNsHexDigit d) → ∀ col,
    dqScan (ds++rest) col=dqScan rest (col+ds.length)
  | [],_,_ => by simp
  | d::ds,h,col => by
    rw [List.cons_append,dqScan_hex (h d (by simp)),dq_hex_run ds (fun x hx => h x (by simp [hx]))]
    congr 1; simp; omega




end L4YAML.Tests.Guards.QuotedMarkerWalk
