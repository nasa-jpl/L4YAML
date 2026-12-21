module

public import L4YAML.Proofs.Parser.StreamShapeDoc
public import L4YAML.Proofs.Serialization.ScannerShape
public import L4YAML.Proofs.Scanner.BlockBalance
public import L4YAML.Proofs.Scanner.PropsAdjacent

@[expose] public section

/-! # Parser acceptance gives the token grammar on the scanner's output

7.7 `parse_iff_grammar`, leg `shape`, accepted side: from two facts about `scanFiltered`'s
output, `PropsShaped` (`scanFiltered_PropsShaped`) and `BlocksClosed` (`scanFiltered_BlocksClosed`). -/

namespace L4YAML.Proofs.StreamShape

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.ScannerShape

/-- The scanner's filtered output ends with its only `.streamEnd`. -/
lemma scanFiltered_StreamEndLast (input : String) (ts : Toks)
    (h : scanFiltered input = .ok ts) : StreamEndLast ts :=
  ⟨(scanFiltered_streamEnd_last input ts h).2, scanFiltered_streamEnd_index input ts h⟩

open L4YAML.Proofs.DirectiveRuns in
lemma toks_getElem? (ts : Toks) (i : Nat) : (toks ts)[i]? = tok ts i := by
  simp [toks, tok]

open L4YAML.Proofs.DirectiveRuns in
/-- The parser-side balance of `[i, i + d)` is a difference of the scanner-side prefix depths. -/
lemma df_eq_dep (ts : Toks) (i : Nat) : ∀ d,
    df ts i (i + d) = BlockBalance.dep ((toks ts).take (i + d)) - BlockBalance.dep ((toks ts).take i)
  | 0 => by simp
  | d + 1 => by
    have ih := df_eq_dep ts i d
    rw [← Nat.add_assoc, df_add ts (Nat.le_add_right i d) (Nat.le_succ _), ih, df_one,
      List.take_succ, BlockBalance.dep_append, toks_getElem?]
    cases h : tok ts (i + d) with
    | none => simp [wt, BlockBalance.dep]
    | some t => cases t <;> simp [wt, BlockBalance.dep, BlockBalance.wt] <;> omega

open L4YAML.Proofs.DirectiveRuns in
/-- The scanner closes every block collection in front of a document boundary. -/
lemma scanFiltered_BlocksClosed (input : String) (ts : Toks)
    (h : scanFiltered input = .ok ts) : BlocksClosed ts := by
  obtain ⟨hG, hd⟩ := BlockBalance.scanFiltered_closed_blocks input ts h
  intro i j hij hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [df_eq_dep]
  have hi := (hG i).1
  have hj : BlockBalance.dep ((toks ts).take (i + d)) = 0 := by
    cases ht : tok ts (i + d) with
    | none =>
      have : (toks ts).length ≤ i + d := by
        have := toks_getElem? ts (i + d); rw [ht] at this; simpa using this
      rw [List.take_of_length_le this]; exact hd
    | some t =>
      refine (hG (i + d)).2 t (by rw [toks_getElem?, ht]) ?_
      rw [ht] at hb
      cases t <;> simp_all [isBoundary, BlockBalance.bnd]
  omega

lemma kind_of_isAnchor {o : Option YamlToken} (h : isAnchor o = true) :
    ∃ a, o = some a ∧ PropsAdjacent.kind a = 1 := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, by cases a <;> simp_all [isAnchor, PropsAdjacent.kind]⟩

lemma kind_of_isTag {o : Option YamlToken} (h : isTag o = true) :
    ∃ a, o = some a ∧ PropsAdjacent.kind a = 2 := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, by cases a <;> simp_all [isTag, PropsAdjacent.kind]⟩

open L4YAML.Proofs.DirectiveRuns in
/-- The scanner's output has no two adjacent anchors and no two adjacent tags. -/
lemma scanFiltered_PropsShaped (input : String) (ts : Toks)
    (h : scanFiltered input = .ok ts) : PropsShaped ts := by
  intro i
  have key := PropsAdjacent.scanFiltered_noRepeat input ts h i
  rw [toks_getElem?, toks_getElem?] at key
  constructor
  · rintro ⟨ha, hb⟩
    obtain ⟨a, h1, ka⟩ := kind_of_isAnchor ha
    obtain ⟨b, h2, kb⟩ := kind_of_isAnchor hb
    have := key a b h1 h2
    omega
  · rintro ⟨ha, hb⟩
    obtain ⟨a, h1, ka⟩ := kind_of_isTag ha
    obtain ⟨b, h2, kb⟩ := kind_of_isTag hb
    have := key a b h1 h2
    omega

/-- Scanned tokens the parser accepts have the grammar's shape. -/
lemma tokenGrammar_of_scan_accepted {input : String} {ts : Toks} {docs : Array YamlDocument}
    (hs : scanFiltered input = .ok ts) (hp : parseStream ts = .ok docs) : TokenGrammar ts :=
  tokenGrammar_of_parseStream (scanFiltered_PropsShaped input ts hs)
    (scanFiltered_DirectivesClosed input ts hs)
    (scanFiltered_BlocksClosed input ts hs) (scanFiltered_StreamEndLast input ts hs) hp

end L4YAML.Proofs.StreamShape
