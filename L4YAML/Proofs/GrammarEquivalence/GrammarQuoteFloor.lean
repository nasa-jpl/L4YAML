module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockKeySource
public import L4YAML.Proofs.GrammarEquivalence.GrammarFlowLayout

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarFlowLayout
namespace L4YAML.Tests.Guards.GrammarQuoteFloor

/-- The source retains every consequential column distinction, including
blank lines and split CRLF. Below the source floor only a literal indentation space
or a line break may occur. No maximal whitespace choice is assumed. -/
def walk (n col : Nat) : List Char → Option Nat
  | [] => some col
  | c::cs =>
    if isLineBreakBool c then walk n 0 cs
    else if c=' ' ∨ n≤col then walk n (col+1) cs
    else none

def Span (n : Nat) (a b : SurfPos) : Prop :=
  ∃ pre, a.chars=pre++b.chars ∧ walk n a.col pre=some b.col

lemma walk_append (n col : Nat) (p q : List Char) :
    walk n col (p++q) = (walk n col p).bind (fun c => walk n c q) := by
  induction p generalizing col with
  | nil => rfl
  | cons a p ih =>
    simp only [List.cons_append, walk]
    split
    · rw [ih]
    · split <;> simp [ih]

lemma Span.refl (n : Nat) (a : SurfPos) : Span n a a := ⟨[],by simp,rfl⟩
lemma Span.trans {n : Nat} {a b c : SurfPos} (h : Span n a b) (h' : Span n b c) : Span n a c := by
  obtain ⟨p,hp,hw⟩ := h
  obtain ⟨q,hq,hw'⟩ := h'
  exact ⟨p++q,by rw [hp,hq,List.append_assoc],by rw [walk_append,hw]; exact hw'⟩

lemma walk_line {n col : Nat} {p : List Char} (hn : n≤col)
    (hp : p.all (fun c => !isLineBreakBool c)=true) :
    walk n col p=some (col+p.length) := by
  induction p generalizing col with
  | nil => rfl
  | cons c p ih =>
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true'] at hp
    rw [walk,if_neg (by simp [hp.1]),if_pos (.inr hn),ih (by omega) hp.2]
    congr 1; simp; omega

lemma of_line {n : Nat} {a b : SurfPos} (h : LineSpan a b) (hn : n≤a.col) : Span n a b := by
  obtain ⟨p,hp,hw,hcol⟩ := h
  exact ⟨p,hp,by rw [hcol]; exact walk_line hn hw⟩

lemma atom {n : Nat} {P : SurfPos → SurfPos → Prop} {a b : SurfPos} (h : GStar P a b)
    (H : ∀ x y, P x y → Span n x y) : Span n a b := by
  induction h with
  | nil => exact .refl _ _
  | cons _ _ _ h1 _ ih => exact (H _ _ h1).trans ih

lemma indent (floor : Nat) {n : Nat} {a b : SurfPos} (h : SIndent n a b) : Span floor a b := by
  induction h with
  | zero => exact .refl _ _
  | succ _ _ _ _ _ ih => exact (show Span floor _ _ from ⟨[' '],rfl,rfl⟩).trans ih

lemma inline (n : Nat) {a b : SurfPos} (h : SSeparateInLine a b) (hn : n≤a.col) : Span n a b :=
  of_line (L4YAML.Tests.Guards.GrammarBlockKeySource.inline h) hn

lemma linePrefix (floor : Nat) {n : Nat} {a b : SurfPos} (h : SFlowLinePrefix n a b)
    (hf : floor≤n) : Span floor a b := by
  cases h with | mk _ _ hi hs =>
    cases hs with
    | none => exact indent floor hi
    | some _ hs =>
      exact (indent floor hi).trans (inline floor hs (by have hc := L4YAML.Proofs.Serialization.TraceOf.sindent_col hi; omega))
lemma br (n : Nat) {a b : SurfPos} (h : SBBreak a b) : Span n a b := by
  cases h with
  | crLf => exact ⟨['\r','\n'],rfl,rfl⟩
  | cr => exact ⟨['\r'],rfl,rfl⟩
  | lf => exact ⟨['\n'],rfl,rfl⟩

lemma empty (floor : Nat) {n : Nat} {a b : SurfPos} (h : SLEmpty n .flowIn a b) (hf : floor≤n) : Span floor a b := by
  cases h with
  | block _ _ _ hc _ _ => contradiction
  | flow _ _ _ _ _ hopt hb =>
    cases hopt with
    | none => exact br floor hb
    | some _ hs => exact (linePrefix floor hs hf).trans (br floor hb)
  | flowLt _ _ _ _ _ hi hb =>
    obtain ⟨_,_,hi⟩ := hi
    exact (indent floor hi).trans (br floor hb)

lemma dq_one {n : Nat} {a b : SurfPos} (h : SNbDoubleOneLine a b) (hn : n≤a.col) : Span n a b :=
  of_line (L4YAML.Tests.Guards.GrammarBlockKeySource.star h (fun _ _ => L4YAML.Tests.Guards.GrammarBlockKeySource.double_char)) hn

lemma sq_one {n : Nat} {a b : SurfPos} (h : SNbSingleOneLine a b) (hn : n≤a.col) : Span n a b :=
  of_line (L4YAML.Tests.Guards.GrammarBlockKeySource.star h (fun _ _ => L4YAML.Tests.Guards.GrammarBlockKeySource.single_char)) hn

lemma dq_break {n : Nat} {a b : SurfPos} (h : SSDoubleBreak n a b) (hn : n≤a.col) : Span n a b := by
  cases h with
  | flowFold _ _ _ hb he hp => exact ((br n hb).trans (atom he fun _ _ h => empty n h (by omega))).trans (linePrefix n hp (by omega))
  | escaped _ he =>
    cases he with | mk _ _ _ _ _ hw hl hb hem hp =>
      have hline := L4YAML.Tests.Guards.GrammarBlockKeySource.star hw (fun _ _ => L4YAML.Tests.Guards.GrammarBlockKeySource.white)
      exact ((((of_line hline hn).trans (of_line (L4YAML.Tests.Guards.GrammarBlockKeySource.literal hl rfl) (by have := hline.col; omega))).trans (br n hb)).trans (atom hem fun _ _ h => empty n h (by omega))).trans (linePrefix n hp (by omega))

lemma dq_multi {n : Nat} {a b : SurfPos} (h : SNbDoubleMultiLine n a b) (hn : n≤a.col) : Span n a b := by
  induction h with
  | single _ _ h => exact dq_one h hn
  | multi _ _ _ _ _ h1 hb h2 ih =>
    exact ((dq_one h1 hn).trans (dq_break hb (dq_one_ge h1 hn))).trans (ih (dq_break_ge hb))

lemma sq_multi {n : Nat} {a b : SurfPos} (h : SNbSingleMultiLine n a b) (hn : n≤a.col) : Span n a b := by
  induction h with
  | single _ _ h => exact sq_one h hn
  | multi _ _ _ _ _ _ h1 hb he hp h2 ih =>
    exact ((((sq_one h1 hn).trans (br n hb)).trans (atom he fun _ _ h => empty n h (by omega))).trans (linePrefix n hp (by omega))).trans
      (ih (by have := L4YAML.Proofs.Serialization.TraceOf.flowLinePrefix_col hp; omega))



lemma dq_span {n : Nat} {ctx : YamlContext} {a b : SurfPos}
    (hg : SCDoubleQuoted n ctx a b) (hn : n≤a.col) : Span n a b := by
  cases hg with | mk _ _ _ ha hm hb =>
    rename_i a1 a2
    have hh := of_line (L4YAML.Tests.Guards.GrammarBlockKeySource.literal ha rfl) hn
    have hcol := lit_ge ha hn
    have ht : Span n a1 a2 := by
      cases ctx <;> first | exact dq_multi hm hcol | exact dq_one hm hcol
    exact (hh.trans ht).trans (of_line (L4YAML.Tests.Guards.GrammarBlockKeySource.literal hb rfl) (by
      cases ctx <;> first | exact dq_multi_ge hm hcol | exact dq_one_ge hm hcol))

lemma sq_span {n : Nat} {ctx : YamlContext} {a b : SurfPos}
    (hg : SCSingleQuoted n ctx a b) (hn : n≤a.col) : Span n a b := by
  cases hg with | mk _ _ _ ha hm hb =>
    rename_i a1 a2
    have hh := of_line (L4YAML.Tests.Guards.GrammarBlockKeySource.literal ha rfl) hn
    have hcol := lit_ge ha hn
    have ht : Span n a1 a2 := by
      cases ctx <;> first | exact sq_multi hm hcol | exact sq_one hm hcol
    exact (hh.trans ht).trans (of_line (L4YAML.Tests.Guards.GrammarBlockKeySource.literal hb rfl) (by
      cases ctx <;> first | exact sq_multi_ge hm hcol | exact sq_one_ge hm hcol))

lemma walk_unique {n m col k l : Nat} {p : List Char} (h : walk n col p=some k)
    (h' : walk m col p=some l) : k=l := by
  induction p generalizing col with
  | nil => exact (Option.some.inj h).symm.trans (Option.some.inj h')
  | cons c p ih =>
    simp only [walk] at h h'
    split at h <;> rename_i hb
    · simp [hb] at h'; exact ih h h'
    · simp only [hb, if_false] at h'
      split at h <;> try contradiction
      by_cases hm : c=' ' ∨ m ≤ col
      · rw [if_pos hm] at h'; exact ih h h'
      · simp [hm] at h'

lemma prefix_split {p q r s : List Char} (he : p++r=q++s)
    (hl : q.length≤p.length) : ∃ t, p=q++t ∧ s=t++r := by
  induction q generalizing p with
  | nil => exact ⟨p,rfl,he.symm⟩
  | cons c q ih =>
    cases p with
    | nil => simp at hl
    | cons d p =>
      simp only [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨t,ht,hs⟩ := ih he (by simp at hl; omega)
      exact ⟨t,by simp [ht],hs⟩

/-- A native prefix receipt at floor zero is enough to cut the original
source span at the same suffix. The raw walk fixes the landing column. -/
lemma Span.drop {n : Nat} {a b z : SurfPos} (h : Span n a z)
    (hp : Span 0 a b) (hl : z.chars.length≤b.chars.length) : Span n b z := by
  obtain ⟨p,he,hw⟩ := h
  obtain ⟨q,he',hq⟩ := hp
  have ht : p++z.chars=q++b.chars := he.symm.trans he'
  have hlen := congrArg List.length ht
  simp only [List.length_append] at hlen
  obtain ⟨t,rfl,ht'⟩ := prefix_split ht (by omega)
  rw [walk_append] at hw
  cases hx : walk n a.col q with
  | none => simp [hx] at hw
  | some k =>
    have hk := walk_unique hx hq
    subst k
    exact ⟨t,ht',by simpa [hx] using hw⟩

lemma Span.head_nonspace_floor {n : Nat} {a z : SurfPos} {c : Char} (h : Span n a z)
    (hl : z.chars.length<a.chars.length) (hh : a.chars.head?=some c)
    (hw : c≠' ') (hb : isLineBreakBool c=false) : n≤a.col := by
  obtain ⟨p,he,hwalk⟩ := h
  cases p with
  | nil => simp [he] at hl
  | cons ch p =>
    rw [he] at hh
    simp only [List.cons_append,List.head?_cons,Option.some.injEq] at hh
    subst ch
    simp only [walk,hb,Bool.false_eq_true,if_false,hw,false_or] at hwalk
    split at hwalk <;> simp_all

lemma Span.head_floor {n : Nat} {a z : SurfPos} {c : Char} (h : Span n a z)
    (hl : z.chars.length<a.chars.length) (hh : a.chars.head?=some c)
    (hw : isWhiteSpaceBool c=false) (hb : isLineBreakBool c=false) : n≤a.col :=
  h.head_nonspace_floor hl hh (by intro he; subst c; contradiction) hb

lemma Span.head_tab_floor {n : Nat} {a z : SurfPos} (h : Span n a z)
    (hl : z.chars.length<a.chars.length) (hh : a.chars.head?=some '\t') : n≤a.col :=
  h.head_nonspace_floor hl hh (by decide) (by decide)

lemma fold_span {a b c d : SurfPos} (hb : SBBreak a b)
    (he : GStar (SLEmpty 0 .flowIn) b c) (hp : SFlowLinePrefix 0 c d) : Span 0 a d :=
  ((br 0 hb).trans (atom he fun _ _ h => empty 0 h (by omega))).trans (linePrefix 0 hp (by omega))

end L4YAML.Tests.Guards.GrammarQuoteFloor
