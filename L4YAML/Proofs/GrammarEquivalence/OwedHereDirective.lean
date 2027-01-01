/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.GrammarEquivalence.OwedHereBlock
public import L4YAML.Proofs.GrammarEquivalence.PrologReading
public import L4YAML.Proofs.Scanner.StepFacts

/-!
# The cursor behind a directive's step (item 952)

The `here` leaf of the directive arm.  Capstone 7.7 (`parse_iff_grammar`), through `OwedStepFree`.

A directive is scanned only while directives are allowed: at the stream's start, behind a document's end or
behind another directive, with no property, no flow level and no block level open.  There the cursor relation
is the park's production and the rest of the stream, and the scanner stands at a `%`:

* `park_pct` — the park's production reads nothing there, or a directive document (`Dir`);
* `rest_pct` — the rest of the stream does not read a `%`;
* `tail_line` — the directive the grammar reads and the line the scanner cuts end at the same break.

Rule 8: `i` is the input, `s`, `p`, `s'` scanner states, the rest surface positions.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedHere
open L4YAML L4YAML.Surface L4YAML.CharPredicates L4YAML.Scanner
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf ScanPrefix)
open L4YAML.Tests.Guards.OwedStatement

/-- A directive's first character. -/
def Pct (ch : Char) (_ : List Char) : Prop := ch = '%'

/-- No flow node starts at a `%`. -/
lemma flowNode_pct {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (h : TFlowNode n c s m ev)
    (hq : Hd Pct s) : False := by
  have hp : ∀ {P : SurfPos}, Hd PropP P → P = s → False := fun hp e =>
    hq.clash (e ▸ hp) fun _ _ p q => by rcases q with rfl | rfl <;> cases p
  cases h with
  | alias _ _ _ _ _ ha =>
    obtain ⟨r, cl, rfl⟩ := alias_head ha.1
    obtain ⟨_, _, _, e, p⟩ := hq; cases e; cases p
  | content _ _ _ _ _ hc =>
    have hh := content_head hc
    obtain ⟨_, _, _, rfl, rfl⟩ := hq
    simp [ContentHead, isIndicatorProp] at hh
  | propsContent _ _ _ _ _ _ _ _ hp' _ _ => exact hp (props_hd hp') rfl
  | propsEmpty _ _ _ _ _ hp' => exact hp (props_hd hp') rfl

/-- A block node whose separations end at a `%` is empty. -/
lemma node_pct {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hn : n ≤ a.col)
    (h : TBlockNode n c a b e) (hq : Hd Pct (skipSep a)) : SSLComments a b ∧ e = [] := by
  rcases node_shape hn h with hc | ⟨-, m₀, hf, -⟩ | hb | ⟨-, P, e₁, e₂, hp, -⟩
  · exact hc
  · exact (flowNode_pct hf hq).elim
  · rcases hb with ⟨-, hs, -⟩ | ⟨k, s₂, c₂, -, hi, he⟩ | ⟨k, s₂, c₂, -, hi, he⟩
    · exact (hq.clash (scl_head hs) fun _ _ p q => by rcases q with rfl | rfl <;> cases p).elim
    · exact (hq.clash (seq_head_at hi he) fun _ _ p q => by cases q.1; cases p).elim
    · obtain ⟨m', ev', hent⟩ := map_entry_at hi he
      obtain ⟨ch, r, col, hx, rfl⟩ := hq
      rw [hx] at hent
      cases hent with
      | explicit _ _ _ _ _ _ _ _ _ hl => cases hl
      | explicitEmpty _ _ _ _ _ hl => cases hl
      | implicitKeyNode _ _ _ _ _ _ _ hk _ _ =>
        obtain ⟨_, hf, -⟩ := key_flowNode (n := 0) hk
        exact (flowNode_pct hf ⟨_, _, _, rfl, rfl⟩).elim
      | implicitKeyEmpty _ _ _ _ _ _ hk _ _ =>
        obtain ⟨_, hf, -⟩ := key_flowNode (n := 0) hk
        exact (flowNode_pct hf ⟨_, _, _, rfl, rfl⟩).elim
      | emptyKeyNode _ _ _ _ _ hl => cases hl
      | emptyKeyEmpty _ _ _ _ hl => cases hl
  · exact (hq.clash (props_hd hp) fun _ _ p q => by rcases q with rfl | rfl <;> cases p).elim

/-- A directive document read from `q`: its first directive, the others, `---` and the body. -/
def Dir (q x : SurfPos) : Prop :=
  ∃ b a₂ a₃ e₁ e₂ e₃, TLDirective q b e₁ ∧ TStar TLDirective b a₂ e₂ ∧ SCDirectivesEnd a₂ a₃ ∧ TLExplicitBody a₃ x e₃

/-- An optional document where the separations end at a `%`: nothing read, or a directive document. -/
lemma optAny_pct {a b : SurfPos} {e : List Event} (h : TOpt TLAnyDocument a b e) (hq : Hd Pct (skipSep a)) :
    skipSep b = skipSep a ∨ Dir (skipSep a) b := by
  cases h with
  | none => exact .inl rfl
  | some _ _ _ h =>
    cases h with
    | directive _ _ _ h =>
      cases h with
      | mk _ a₁ a₂ _ _ _ hr he hb =>
        obtain ⟨hs, hd⟩ := run_star hr
        rw [pct_dash_stop (hd.mono fun _ _ => Or.inl)]
        cases hs with
        | nil => exact (hd.clash (by cases he; exact ⟨_, _, _, rfl, rfl⟩ : Hd (fun ch _ => ch = '-') a) fun _ _ p q => by
            subst p; cases q).elim
        | cons _ _ _ _ _ h₁ h₂ => exact .inr ⟨_, _, _, _, _, _, h₁, h₂, he, hb⟩
    | explicit _ _ _ h =>
      have hd := (explicit_hd h).2
      rw [← pct_dash_stop (hd.mono fun _ _ => Or.inr)] at hd
      exact (hq.clash hd fun _ _ p q => by subst p; cases q).elim
    | bare _ _ _ h =>
      cases h with
      | mk _ _ _ hn _ => exact .inl (sslComments_skip (node_pct (Nat.zero_le _) hn hq).1).symm

/-- **The rest of the stream does not read a `%`.** -/
lemma rest_pct {a b : SurfPos} {e : List Event} (h : Rest a b e) (hq : Hd Pct (skipSep a)) : skipSep b = skipSep a := by
  have suf : ∀ {a b : SurfPos} {e : List Event}, TStar TLDocumentSuffix a b e → Hd Pct (skipSep a) → b = a := by
    intro a b e h hq
    cases h with
    | nil => rfl
    | cons _ _ _ _ _ hs =>
      have hd := (suffix_hd hs).2
      have hst : skipSep a = a := by
        obtain ⟨ch, r, col, rfl, rfl⟩ := hd
        exact skipSep_stop (by simp [SepStop])
      rw [hst] at hq
      exact (hq.clash hd fun _ _ p q => by subst p; cases q).elim
  cases h; rename_i a₁ e₁ e₂ hs ht
  obtain rfl := suf hs hq
  clear hs
  induction ht with
  | nil => rfl
  | cons s₁ s₂ s₃ _ _ hstep _ ih =>
    have h12 : skipSep s₂ = skipSep s₁ := by
      cases hstep with
      | left _ _ _ h =>
        cases h; rename_i hp _
        cases hp; rename_i hs _
        have hd := (suffix_hd hs).2
        have hst : skipSep s₁ = s₁ := by
          obtain ⟨ch, r, col, rfl, rfl⟩ := hd
          exact skipSep_stop (by simp [SepStop])
        rw [hst] at hq
        exact (hq.clash hd fun _ _ p q => by subst p; cases q).elim
      | right _ _ _ h =>
        cases h; rename_i x _ _ hc h
        cases h; rename_i y _ _ ho hs
        have hx : skipSep x = skipSep s₁ := (gstar_slComment_skip hc.1).symm
        have hy : y = x := by
          cases ho with
          | none => rfl
          | some _ _ _ he =>
            have hd := (explicit_hd he).2
            rw [← pct_dash_stop (hd.mono fun _ _ => Or.inr), hx] at hd
            exact (hq.clash hd fun _ _ p q => by subst p; cases q).elim
        subst hy
        rw [suf hs (hx ▸ hq), hx]
    rw [ih (h12 ▸ hq), h12]

/-- **The park's production where the separations end at a `%`**, directives allowed and no property in front:
nothing read, or a directive document. -/
lemma park_pct {i : String} {s : ScannerState} {a b : SurfPos} {e : List Event} (hp : (propsOf s).isEmpty = true)
    (hk : parkOf s = .streamStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive) (h : Node i s a b e)
    (hq : Hd Pct (skipSep a)) : skipSep b = skipSep a ∨ Dir (skipSep a) b := by
  have opt : ∀ {a₁ : SurfPos} {e : List Event}, skipSep a₁ = skipSep a → TOpt TLAnyDocument a₁ b e →
      skipSep b = skipSep a ∨ Dir (skipSep a) b := fun hs hdoc => by
    rcases optAny_pct hdoc (hs ▸ hq) with h1 | hl
    · exact .inl (h1.trans hs)
    · exact .inr (hs ▸ hl)
  rcases hk with hk | hk | hk <;> simp only [Node, hk, hp, ↓reduceIte] at h
  · cases h; rename_i a₁ e₁ e₂ hpre hdoc
    refine opt ?_ hdoc
    cases hpre.1 with
    | comments _ _ hc => exact (gstar_slComment_skip hc).symm
    | bom rest col _ hc =>
      rw [skipSep_stop (by simp [SepStop])] at hq
      obtain ⟨_, _, _, heq, hcp⟩ := hq
      cases heq; cases hcp
  · cases h; rename_i a₁ e₁ e₂ hc h
    cases h; rename_i a₂ e₂ e₃ hc' hdoc
    exact opt ((sslComments_skip hc.1).trans (gstar_slComment_skip hc'.1)).symm hdoc
  · cases h; rename_i a₁ e₁ e₂ hc h
    cases h; rename_i a₂ e₂ e₃ hd h
    cases h; rename_i a₃ e₃ e₄ he hb
    have hs : skipSep a₁ = skipSep a := by
      rcases hc.1 with hc | hc
      · exact (gstar_slComment_skip hc).symm
      · exact (sslComments_skip hc).symm
    have hd' := dirs_head hd (by cases he.1; exact ⟨_, _, _, rfl, rfl⟩)
    have h1 := pct_dash_stop hd'
    cases hd with
    | nil =>
      rw [← hs, h1] at hq
      exact (hq.clash (by cases he.1; exact ⟨_, _, _, rfl, rfl⟩ : Hd (fun ch _ => ch = '-') a₁) fun _ _ p q => by
        subst p; cases q).elim
    | cons _ _ _ _ _ h₁ h₂ => exact .inr (hs ▸ h1.symm ▸ ⟨_, _, _, _, _, _, h₁, h₂, he.1, hb⟩)

/-! ## The directive's line: the grammar's and the scanner's cut end at the same break -/

/-- `b` is further along `a`'s line. -/
def Line (a b : SurfPos) : Prop :=
  ∃ r, a.chars = r ++ b.chars ∧ b.col = a.col + r.length ∧ ∀ c ∈ r, ¬ (c = '\n' ∨ c = '\r')

/-- At a break or at the end. -/
def Stop (y : SurfPos) : Prop := y.chars = [] ∨ ∃ ch r, y.chars = ch :: r ∧ (ch = '\n' ∨ ch = '\r')

lemma Line.refl (a : SurfPos) : Line a a := ⟨[], rfl, rfl, by simp⟩

lemma Line.trans {a b c : SurfPos} (h₁ : Line a b) (h₂ : Line b c) : Line a c := by
  obtain ⟨r, e, k, n⟩ := h₁
  obtain ⟨r', e', k', n'⟩ := h₂
  refine ⟨r ++ r', by rw [e, e', List.append_assoc], by rw [k', k, List.length_append]; omega, fun c hc => ?_⟩
  rcases List.mem_append.1 hc with h | h
  · exact n c h
  · exact n' c h

lemma Line.one {c : Char} {rest : List Char} {col : Nat} (h : ¬ (c = '\n' ∨ c = '\r')) :
    Line ⟨c :: rest, col⟩ ⟨rest, col + 1⟩ := ⟨[c], rfl, rfl, by simpa using h⟩

lemma Line.pre (r : List Char) {rest : List Char} {col : Nat} (h : ∀ c ∈ r, ¬ (c = '\n' ∨ c = '\r')) :
    Line ⟨r ++ rest, col⟩ ⟨rest, col + r.length⟩ := ⟨r, rfl, rfl, h⟩

lemma line_gchar {p : Char → Prop} (hp : ∀ c, p c → ¬ (c = '\n' ∨ c = '\r')) {a b : SurfPos} (h : GChar p a b) :
    Line a b := by
  cases h with
  | mk c rest col h => exact Line.one (hp c h)

lemma line_white {a b : SurfPos} (h : SSWhite a b) : Line a b := by
  cases h <;> exact Line.one (by decide)

lemma line_star {R : SurfPos → SurfPos → Prop} (f : ∀ a b, R a b → Line a b) {a b : SurfPos} (h : GStar R a b) :
    Line a b := by
  induction h with
  | nil => exact Line.refl _
  | cons _ _ _ h₁ _ ih => exact (f _ _ h₁).trans ih

lemma line_plus {R : SurfPos → SurfPos → Prop} (f : ∀ a b, R a b → Line a b) {a b : SurfPos} (h : GPlus R a b) :
    Line a b := by
  cases h with
  | mk _ _ h₁ h₂ => exact (f _ _ h₁).trans (line_star f h₂)

lemma line_commentChar {a b : SurfPos} (h : SCommentChar a b) : Line a b := by
  obtain ⟨c, rest, col, hc⟩ := h
  exact Line.one fun hc' => hc (by
    rcases hc' with h | h <;> simp [h, isLineBreakProp, isLineFeedProp, isCarriageReturnProp])

/-- A line's stop is its end. -/
lemma line_stop {t y : SurfPos} (h : Line t y) (ht : Stop t) : t = y := by
  obtain ⟨r, e, k, n⟩ := h
  obtain ⟨tc, tcol⟩ := t
  obtain ⟨yc, ycol⟩ := y
  cases r with
  | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero] at e k; subst e k; rfl
  | cons c r' =>
    rcases ht with ht | ⟨ch, r₀, ht, hb⟩
    · simp only at ht e; rw [ht] at e; cases e
    · simp only at ht e; rw [ht] at e; cases e
      exact (n c (by simp) hb).elim

/-- Two positions on a line, the second at a stop: the first is in front of it. -/
lemma line_meet {p a y : SurfPos} (h₁ : Line p a) (h₂ : Line p y) (hy : Stop y) : Line a y := by
  obtain ⟨r₁, e₁, k₁, n₁⟩ := h₁
  obtain ⟨r₂, e₂, k₂, n₂⟩ := h₂
  rcases List.append_eq_append_iff.1 (e₁.symm.trans e₂) with ⟨a', rfl, ha⟩ | ⟨c', rfl, hc⟩
  · exact ⟨a', ha, by rw [k₂, k₁, List.length_append]; omega, fun c hc => n₂ c (List.mem_append_right _ hc)⟩
  · cases c' with
    | nil => exact ⟨[], by simpa using hc.symm, by simpa [k₁] using k₂, by simp⟩
    | cons ch c'' =>
      rcases hy with hy | ⟨ch', r₀, hy, hb⟩
      · rw [hy] at hc; cases hc
      · rw [hy] at hc; cases hc
        exact (n₁ ch (by simp) hb).elim

/-- The grammar's directive: its line up to the comments behind it. -/
lemma sl_line {r : List Char} {col : Nat} {x : SurfPos} (h : SLDirective ⟨'%' :: r, col⟩ x) :
    ∃ s₄, Line ⟨r, col + 1⟩ s₄ ∧ SSLComments s₄ x := by
  cases h with
  | yaml rest _ s₁ s₂ s₃ s₄ _ _ hw hd₁ hdot hd₂ hc =>
    exact ⟨s₄, (Line.pre ['Y', 'A', 'M', 'L'] (by decide) : Line ⟨'Y' :: 'A' :: 'M' :: 'L' :: rest, col + 1⟩ ⟨rest, col + 5⟩).trans
      ((line_star (fun _ _ => line_white) hw).trans ((line_plus (fun _ _ => line_gchar digit_nb) hd₁).trans
        ((by cases hdot; exact Line.one (by decide) : Line s₂ s₃).trans
          (line_plus (fun _ _ => line_gchar digit_nb) hd₂)))), hc⟩
  | tag rest _ s₁ s₂ s₃ s₄ _ _ hw hh _ _ hw₂ hu hc _ =>
    exact ⟨s₄, (Line.pre ['T', 'A', 'G'] (by decide) : Line ⟨'T' :: 'A' :: 'G' :: rest, col + 1⟩ ⟨rest, col + 4⟩).trans
      ((line_star (fun _ _ => line_white) hw).trans ((line_star (fun _ _ => line_gchar handle_nb) hh).trans
        ((line_star (fun _ _ => line_white) hw₂).trans (line_star (fun _ _ => line_gchar uri_nb) hu)))), hc⟩
  | reserved rest _ s₀ s₁ _ hn _ _ _ hcc hc =>
    exact ⟨s₁, (line_star (fun _ _ => line_gchar ns_nb) hn).trans (line_star (fun _ _ => line_commentChar) hcc), hc⟩

/-- The scanner's directive: the line it cut. -/
lemma sc_line {r : List Char} {col : Nat} {y : SurfPos}
    (h : L4YAML.Proofs.StructureProduction.ScannedDirective ⟨'%' :: r, col⟩ y) : Line ⟨r, col + 1⟩ y := by
  have tail : ∀ {a c : SurfPos}, L4YAML.Proofs.StructureProduction.DirectiveTail a c → Line a c := by
    rintro a c ⟨b, hw, -, hc⟩
    exact (line_star (fun _ _ => line_white) hw).trans (line_star (fun _ _ => line_commentChar) hc)
  cases h with
  | yaml rest _ s₁ s₂ s₃ s₄ _ _ hw hd₁ hdot hd₂ ht =>
    exact (Line.pre ['Y', 'A', 'M', 'L'] (by decide) : Line ⟨'Y' :: 'A' :: 'M' :: 'L' :: rest, col + 1⟩ ⟨rest, col + 5⟩).trans
      ((line_star (fun _ _ => line_white) hw).trans ((line_plus (fun _ _ => line_gchar digit_nb) hd₁).trans
        ((by cases hdot; exact Line.one (by decide) : Line s₂ s₃).trans
          ((line_plus (fun _ _ => line_gchar digit_nb) hd₂).trans (tail ht)))))
  | tag rest _ s₁ s₂ s₃ s₄ _ _ hw hh _ _ hw₂ hu ht _ _ _ =>
    exact (Line.pre ['T', 'A', 'G'] (by decide) : Line ⟨'T' :: 'A' :: 'G' :: rest, col + 1⟩ ⟨rest, col + 4⟩).trans
      ((line_star (fun _ _ => line_white) hw).trans ((line_star (fun _ _ => line_gchar handle_nb) hh).trans
        ((line_star (fun _ _ => line_white) hw₂).trans ((line_star (fun _ _ => line_gchar uri_nb) hu).trans (tail ht)))))
  | reserved rest _ s₀ _ hn _ _ _ hcc =>
    exact (line_star (fun _ _ => line_gchar ns_nb) hn).trans (line_star (fun _ _ => line_commentChar) hcc)

/-- **The comments behind a directive start at the break the scanner stops at.** -/
lemma tail_line {q x y : SurfPos} (hg : SLDirective q x) (hs : L4YAML.Proofs.StructureProduction.ScannedDirective q y)
    (hy : Stop y) : SSLComments y x := by
  obtain ⟨ch, r, col, rfl, rfl⟩ := directive_head hg
  obtain ⟨s₄, hl, hc⟩ := sl_line hg
  have hm := line_meet hl (sc_line hs) hy
  have hcol : s₄.col ≠ 0 := by obtain ⟨_, -, k, -⟩ := hl; simp only at k; omega
  have fin : ∀ {t s₁ : SurfPos}, Line s₄ t → SBComment t s₁ → GStar SLComment s₁ x → SSLComments y x := by
    intro t s₁ ht hb hstar
    have hst : Stop t := by
      cases hb with
      | «break» _ _ hb => cases hb <;> exact .inr ⟨_, _, rfl, by simp⟩
      | eof => exact .inl rfl
    obtain rfl := line_stop (line_meet ht hm hy) hst
    exact .withComment _ _ _ (.noSep _ _ hb) hstar
  cases hc with
  | startOfLine => exact absurd rfl hcol
  | withComment _ s₁ _ hsb hstar =>
    cases hsb with
    | noSep => rename_i hb; exact fin (Line.refl _) hb hstar
    | withSep =>
      rename_i m₁ m₂ hsep hopt hb
      have h1 : Line s₄ m₁ := by
        cases hsep with
        | whites _ _ hw => exact line_plus (fun _ _ => line_white) hw
        | startOfLine => exact Line.refl _
      have h2 : Line m₁ m₂ := by
        cases hopt with
        | none => exact Line.refl _
        | some =>
          rename_i ht
          cases ht with
          | mk rest col _ hcc => exact (Line.one (by decide)).trans (line_star (fun _ _ => line_commentChar) hcc)
      exact fin (h1.trans h2) hb hstar

/-! ## The tokens where a directive may stand -/

/-- Behind the stream's start or a `...`, with directives and key slots only since: no property, one of the three
parks, and the directive's park where anything stands behind the start. -/
lemma park_allow {s : ScannerState} {R X : List (Positioned YamlToken)} {t : Positioned YamlToken} (h : s.tokens.toList.reverse = R ++ t :: X)
    (hR : ∀ x ∈ R, isDirective x.val = true ∨ x.val = .placeholder) (ht : t.val = .streamStart ∨ t.val = .documentEnd) :
    propsOf s = [] ∧ (parkOf s = .streamStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive) ∧
      (R ≠ [] → parkOf s = .directive) := by
  have np : ∀ x ∈ R, x.val.isNodeProperty = false := fun x hx => by
    rcases hR x hx with h | h
    · cases hv : x.val <;> simp_all [isDirective, YamlToken.isNodeProperty]
    · rw [h]; rfl
  have tp : t.val.isNodeProperty = false ∧ (t.val == .placeholder) = false ∧ isDirective t.val = false := by
    rcases ht with h | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl⟩
  have hp : propsOf s = [] := by
    unfold propsOf; rw [h]
    refine List.filter_eq_nil_iff.2 fun x hx => ?_
    have tw : ∀ R : List (Positioned YamlToken), (R ++ t :: X).takeWhile (fun t => t.val.isNodeProperty || t.val == .placeholder) =
        R.takeWhile (fun t => t.val.isNodeProperty || t.val == .placeholder) := by
      intro R; induction R with
      | nil => simp [tp.1, tp.2.1]
      | cons a R ih => simp only [List.cons_append, List.takeWhile_cons, ih]
    rw [tw] at hx
    simp [np x ((List.takeWhile_sublist _).subset hx)]
  have hb : (R ++ t :: X).dropWhile (fun t => t.val.isNodeProperty || (t.val == .placeholder && !(propsOf s).isEmpty)) =
      R ++ t :: X := by
    cases R with
    | nil => simp [tp.1, hp]
    | cons a R => simp [np a (by simp), hp]
  obtain ⟨D, hD, hDd⟩ : ∃ D, R.filter (·.val != .placeholder) = D ∧ ∀ x ∈ D, isDirective x.val = true :=
    ⟨_, rfl, fun x hx => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
      exact (hR x h1).resolve_right (by simpa using h2)⟩
  have hreal : ((R ++ t :: X).filter (·.val != .placeholder)) = D ++ t :: X.filter (·.val != .placeholder) := by
    simp [List.filter_append, hD, show ¬ t.val = .placeholder from by simpa using tp.2.1]
  have hk : parkOf s = .directive ∨ (D = [] ∧ (R = [] → parkOf s = .streamStart ∨ parkOf s = .documentEnd) ∧
      (R ≠ [] → parkOf s = .directive)) := by
    unfold parkOf
    simp only [h, hb, hreal]
    simp only [hp]
    cases D with
    | nil =>
      refine .inr ⟨rfl, ?_, ?_⟩
      · rintro rfl; rcases ht with h | h <;> simp [h, isDirective]
      · intro hne
        obtain ⟨a, R', rfl⟩ := List.exists_cons_of_ne_nil hne
        have ha : a.val = .placeholder := by
          have : a ∉ (a :: R').filter (·.val != .placeholder) := by rw [hD]; simp
          simpa using this
        rcases ht with h | h <;> simp [h, ha, isDirective]
    | cons d D' =>
      left
      have dw : ∀ D : List (Positioned YamlToken), (∀ x ∈ D, isDirective x.val = true) →
          (D ++ t :: X.filter (·.val != .placeholder)).dropWhile (isDirective ·.val) = t :: X.filter (·.val != .placeholder) := by
        intro D; induction D with
        | nil => intro _; simp [tp.2.2]
        | cons a D ih => intro h; simp [h a (by simp), ih fun x hx => h x (by simp [hx])]
      simp only [List.cons_append, List.head?_cons, Option.map_some, hDd d (by simp), Option.getD_some, ↓reduceIte]
      have := dw _ hDd
      simp only [List.cons_append] at this
      simp only [this]
      rcases ht with h | h <;> simp [h]
  refine ⟨hp, ?_, ?_⟩
  · rcases hk with h | ⟨-, h1, h2⟩
    · exact .inr (.inr h)
    · by_cases hR0 : R = []
      · rcases h1 hR0 with h | h
        · exact .inl h
        · exact .inr (.inl h)
      · exact .inr (.inr (h2 hR0))
  · intro hne
    rcases hk with h | ⟨-, -, h2⟩
    · exact h
    · exact h2 hne

/-- The token values where a directive may stand: the stream's start or a `...`, then directives and key slots. -/
def AllowVals (s : ScannerState) : Prop := ∃ L v M, L4YAML.Proofs.DirectiveRuns.vals s = L ++ v :: M ∧
  (v = .streamStart ∨ v = .documentEnd) ∧ ∀ x ∈ M, isDirective x = true ∨ x = .placeholder

/-- **Where a directive may stand no level is open and the tokens are `AllowVals`.** -/
lemma allow_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) (had : s.allowDirectives = true) :
    levelsOf s = [] ∧ AllowVals s := by
  induction path with
  | seed =>
    obtain ⟨t, ht, hv, -⟩ := L4YAML.Tests.Guards.PositionalStepProofs.seed_tokens i
    refine ⟨?_, [], .streamStart, [], by simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, ht, hv], .inl rfl, by simp⟩
    rw [L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_eq_nil_iff]
    unfold L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed
    split <;> simp [L4YAML.Proofs.DirectiveRuns.consumeBOM_indents, ScannerState.mk']
  | @step s t q h ih =>
    obtain ⟨p, c, hpre, ⟨hat, hde⟩ | ⟨-, hd⟩⟩ := PrologReading.step_up h had
    · have hB := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.bundle_of_prefix q
      exact ⟨L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_marker (.inr ⟨hat, hde⟩)
        (L4YAML.Proofs.IndentStackBase.preprocess_base hpre hB.base) (L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hB.mono),
        _, .documentEnd, [], by
          simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, L4YAML.Proofs.IndentReplay.scanDocumentEnd_tokens p t hde]
          rfl, .inr rfl, by simp⟩
    · obtain ⟨h0, L, v, M, hv, hvv, hM⟩ := ih ((L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hpre) ▸
        L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives hd)
      have h1 := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_eq_nil_iff.1 h0
      have hi := L4YAML.Proofs.StreamAccum.preprocess_indents_of_size_le_one (by
        have := congrArg List.length h1; simp at this; omega) hpre
      refine ⟨by rw [L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_eq_nil_iff,
        L4YAML.Proofs.IndentStackBase.scanDirective_preserves_indents hd, hi]; exact h1, ?_⟩
      have hp : ∃ P, L4YAML.Proofs.DirectiveRuns.vals p = L4YAML.Proofs.DirectiveRuns.vals s ++ P ∧ ∀ x ∈ P, x = .placeholder := by
        rcases L4YAML.Proofs.StreamAccum.preprocess_tokens_of_indents_eq hpre hi with e | ⟨x, hx, e⟩
        · exact ⟨[], by simp [L4YAML.Proofs.DirectiveRuns.vals, e], by simp⟩
        · exact ⟨[.placeholder, .placeholder], by simp [L4YAML.Proofs.DirectiveRuns.vals, L4YAML.Proofs.DirectiveRuns.toks, e, hx], by simp⟩
      obtain ⟨P, hP, hPp⟩ := hp
      rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p t hd).1 with e | ⟨d, e, hdd⟩
      · exact ⟨L, v, M ++ P, by rw [e, hP, hv]; simp, hvv, fun x hx => (List.mem_append.1 hx).elim (hM x) fun h => .inr (hPp x h)⟩
      · refine ⟨L, v, M ++ P ++ [d], by rw [e, hP, hv]; simp, hvv, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact (List.mem_append.1 hx).elim (hM x) fun h => .inr (hPp x h)
        · obtain rfl := List.mem_singleton.1 hx
          exact .inl (by cases x <;> first | rfl | cases hdd)

/-- `AllowVals` read by the park. -/
lemma park_vals {s : ScannerState} (h : AllowVals s) :
    propsOf s = [] ∧ (parkOf s = .streamStart ∨ parkOf s = .documentEnd ∨ parkOf s = .directive) ∧
      (s.directivesPresent = L4YAML.Proofs.DirectiveReplay.dpRun false (L4YAML.Proofs.DirectiveRuns.vals s) →
        s.directivesPresent = true → parkOf s = .directive) := by
  obtain ⟨L, v, M, hv, hvv, hM⟩ := h
  obtain ⟨l, r, ht, rfl, hr⟩ := List.map_eq_append_iff.1 hv
  obtain ⟨t, m, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr
  obtain ⟨h1, h2, h3⟩ := park_allow (s := s) (R := m.reverse) (t := t) (X := l.reverse) (by simp [ht])
    (fun x hx => hM x.val (List.mem_map_of_mem (List.mem_reverse.1 hx))) hvv
  refine ⟨h1, h2, fun hdp hd => h3 ?_⟩
  rintro hm
  obtain rfl : m = [] := by simpa using hm
  rw [hd, hv, show l.map Positioned.val ++ t.val :: List.map Positioned.val [] = l.map Positioned.val ++ [t.val] by simp,
    L4YAML.Proofs.DirectiveReplay.dpRun_snoc] at hdp
  rcases hvv with h | h <;> rw [h] at hdp <;> cases hdp

/-- **The cursor behind a directive's step**, off membership, the scan's path and the cursor in front. -/
lemma cursor_directive {i : String} {s p s' : ScannerState} {c : Char} (_m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s)
    (hc : Cursor i s) (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : scanDirective p = .ok s') : Cursor i s' := by
  have hap := L4YAML.Proofs.ScannerAllowDirectives.scanDirective_allowDirectives ha
  have hfs := L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' ha
  have has : s.allowDirectives = true := (L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives _ _ _ hpre) ▸ hap
  have has' : s'.allowDirectives = true := hfs.2.2.trans hap
  obtain ⟨hl, hv⟩ := allow_of_prefix path has
  obtain ⟨hl', hv'⟩ := allow_of_prefix (.step path h) has'
  obtain ⟨hp, hk, -⟩ := park_vals hv
  obtain ⟨hp', -, hk'⟩ := park_vals hv'
  have hk' := hk' (L4YAML.Proofs.DirectiveReplay.dpReplay_of_prefix (.step path h)) hfs.2.1
  have hf : s.flowLevel = 0 := ((L4YAML.Proofs.StepFacts.behind_of_prefix path).2 has).1
  have hf' : s'.flowLevel = 0 := ((L4YAML.Proofs.StepFacts.behind_of_prefix (.step path h)).2 has').1
  obtain rfl : c = '%' := by
    obtain ⟨p₁, c₁, hpre₁, hor⟩ := PrologReading.step_up h has'
    rw [hpre] at hpre₁; cases hpre₁
    rcases hor with ⟨-, hde⟩ | ⟨rfl, -⟩
    · exact absurd hfs.2.1 (by rw [L4YAML.Proofs.ScanStrictCoupling.scanDocumentEnd_result_dp hde]; simp)
    · rfl
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  obtain ⟨sq, hcq, hsk⟩ := land_skip hcorr hpre
  have hpk := L4YAML.Proofs.StreamAccum.preprocess_some_peek hpre
  obtain ⟨r, rfl⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hcq hpk
  have hsq : skipSep sp = ⟨'%' :: r, p.col⟩ := hsk.trans (pct_dash_stop ⟨_, _, _, rfl, .inl rfl⟩)
  have hq : Hd Pct (skipSep sp) := hsq ▸ ⟨_, _, _, rfl, rfl⟩
  obtain ⟨y, hsd, hcy, hstop⟩ := L4YAML.Proofs.StructureProduction.scanDirective_prod p _ hcq hpk s' ha
  obtain ⟨fin, ev, hcur, hfin⟩ := hc
  rw [surf_of_corr (input_of_prefix path) hcorr, hl] at hcur
  cases hcur; rename_i a e₁ e₂ hh ht
  cases ht; rename_i a' e₂ e₃ hhere hr
  obtain ⟨rfl, rfl⟩ := hhere
  have hnf : parkOf s ≠ .finished := by rcases hk with h | h | h <;> rw [h] <;> decide
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp, List.isEmpty_nil, hnf] at hh
  rcases park_pct (by rw [hp]; rfl) hk hh hq with he | ⟨b, a₂, a₃, e₁, e₂, e₃, hd, hds, hend, hbody⟩
  · have h1 := rest_pct hr (he ▸ hq)
    obtain ⟨fc, fcol⟩ := fin
    simp only at hfin; subst hfin
    rw [he, hsq] at h1
    simp [skipSep, skip] at h1
  · rw [hsq] at hd
    have hcm := tail_line hd.1 hsd (hstop.imp id fun ⟨ch, r, h, hb⟩ => ⟨ch, r, h, by
      simpa [isLineBreak_iff, isLineBreakProp, isLineFeedProp, isCarriageReturnProp] using hb⟩)
    have hh' : ∃ e, OwedStatement.Head i s' y a' e := by
      simp only [OwedStatement.Head, hf', ↓reduceIte, BlockHead, hp', List.isEmpty_nil, hk', reduceCtorEq, Node]
      exact ⟨_, .mk _ _ _ _ _ ⟨.inr hcm, rfl⟩ (.mk _ _ _ _ _ hds (.mk _ _ _ _ _ ⟨hend, rfl⟩ hbody))⟩
    exact cursor_of_head (input_of_prefix (.step path h)) hcy hl' hh'.choose_spec hr hfin
