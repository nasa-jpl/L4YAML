/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.Production.Acceptance.Plain

/-!
# `[206] c-forbidden`-free spans (item 574)

`SForbiddenFree`, the premise item 572 priced for
`[207] l-bare-document`, and its algebra: empty spans, shorter spans, a span's tail, two spans joined, a span
that crosses no break, and the reading of `[206]` as `Grammar.isCForbiddenPrefix`.  No grammar
statement uses the predicate yet.

Capstone: 7.7 (`parse_iff_grammar`, `IffGap.verdict`), through item 572's NEXT.
-/

@[expose] public section

namespace L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree

open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates L4YAML.Proofs.Acceptance

/-- A line start inside the text of `s`: the split point `pre` is the start of `s` at column 0,
    or stands right behind a line break. -/
def SLineStart (s : SurfPos) (pre : List Char) : Prop :=
  (pre = [] ∧ s.col = 0) ∨ ∃ b, pre.getLast? = some b ∧ isLineBreakProp b

/-- The span from `s` to `s'` holds no `[206] c-forbidden`: no line start strictly inside it
    begins `---` / `...` followed by white space, a break or the end of input.  The exclusion
    `[207] l-bare-document` states of its content (§9.1.2).  Declared here, beside its algebra,
    and not yet a premise of `SLBareDocument` (item 572 priced that change; the flip moves the
    two definitions to `Surface/Document.lean`). -/
def SForbiddenFree (s s' : SurfPos) : Prop :=
  ∀ pre post, s.chars = pre ++ post →
    pre.length < s.chars.length - s'.chars.length →
    SLineStart s pre → ¬ SCForbidden ⟨post, 0⟩

/-- The follower test of `[206]`, `Prop` and `Bool` readings. -/
lemma isMarkerFollower_iff (l : List Char) :
    Surface.isMarkerFollower l ↔ Grammar.isMarkerFollower l = true := by
  cases l with
  | nil => simp [Surface.isMarkerFollower, Grammar.isMarkerFollower]
  | cons c t =>
    simp [Surface.isMarkerFollower, Grammar.isMarkerFollower, isWhiteSpaceProp, isSpaceProp,
      isTabProp, isLineBreakProp, isLineFeedProp, isCarriageReturnProp, or_assoc]

/-- `[206]` at a column-0 text, read as the executable prefix test. -/
lemma sCForbidden_iff (l : List Char) :
    SCForbidden ⟨l, 0⟩ ↔ Grammar.isCForbiddenPrefix l = true := by
  constructor
  · intro h
    cases h with
    | directivesEnd rest hF => simpa [Grammar.isCForbiddenPrefix] using (isMarkerFollower_iff rest).1 hF
    | documentEnd rest hF => simpa [Grammar.isCForbiddenPrefix] using (isMarkerFollower_iff rest).1 hF
  · intro h
    unfold Grammar.isCForbiddenPrefix at h
    split at h
    · exact .directivesEnd _ ((isMarkerFollower_iff _).2 h)
    · exact .documentEnd _ ((isMarkerFollower_iff _).2 h)
    · exact absurd h (by simp)

/-- The scanner's conservative exclusion (`NotDocMarker`) excludes `[206]`. -/
lemma not_sCForbidden_of_notDocMarker {sp : SurfPos} (h : NotDocMarker sp) (h0 : sp.col = 0) :
    ¬ SCForbidden ⟨sp.chars, 0⟩ := by
  intro hf
  obtain ⟨hd, he⟩ := h h0
  generalize hc : sp.chars = l at hf hd he
  cases hf with
  | directivesEnd rest _ => exact hd rest rfl
  | documentEnd rest _ => exact he rest rfl

private lemma getLast?_append_ne {p q : List Char} (h : q ≠ []) :
    (p ++ q).getLast? = q.getLast? := by
  rw [List.getLast?_append]
  cases hq : q.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hq) h
  | some x => rfl

/-- A span with no text is free. -/
lemma nil {s s' : SurfPos} (h : s.chars.length ≤ s'.chars.length) : SForbiddenFree s s' := by
  intro pre post _ hlt _
  omega

/-- A shorter span of the same start is free. -/
lemma shorten {s s' s'' : SurfPos} (h : SForbiddenFree s s')
    (hle : s'.chars.length ≤ s''.chars.length) : SForbiddenFree s s'' := by
  intro pre post hs hlt hl
  exact h pre post hs (by omega) hl

/-- The tail of a free span is free: `m` stands `p` behind `s`, and is at column 0 only at a
    line start of `s`. -/
lemma tail {s m s' : SurfPos} {p : List Char} (h : SForbiddenFree s s')
    (hs : s.chars = p ++ m.chars) (hcol : m.col = 0 → SLineStart s p) : SForbiddenFree m s' := by
  intro pre post hm hlt hl
  refine h (p ++ pre) post (by rw [hs, hm, List.append_assoc]) ?_ ?_
  · rw [hs] at *; simp only [List.length_append] at *; omega
  · rcases hl with ⟨rfl, h0⟩ | ⟨b, hb, hbr⟩
    · simpa using hcol h0
    · refine Or.inr ⟨b, ?_, hbr⟩
      have hne : pre ≠ [] := by rintro rfl; simp at hb
      rw [getLast?_append_ne hne]; exact hb

/-- Two free spans joined are free: a line start of `s` at the joint puts `m` at column 0. -/
lemma append {s m s' : SurfPos} {p : List Char} (h₁ : SForbiddenFree s m)
    (h₂ : SForbiddenFree m s') (hs : s.chars = p ++ m.chars)
    (hcol : SLineStart s p → m.col = 0) : SForbiddenFree s s' := by
  intro pre post hpre hlt hl
  by_cases hlen : pre.length < p.length
  · exact h₁ pre post hpre (by rw [hs]; simp only [List.length_append]; omega) hl
  · have hpp : p ++ m.chars = pre ++ post := by rw [← hs, hpre]
    obtain ⟨q, rfl, hq⟩ : ∃ q, pre = p ++ q ∧ m.chars = q ++ post := by
      rcases List.append_eq_append_iff.1 hpp with ⟨a, ha, hb⟩ | ⟨c, hc, hd⟩
      · exact ⟨a, ha, hb⟩
      · have : c = [] := by
          have := congrArg List.length hc; simp only [List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst this
        exact ⟨[], by simpa using hc.symm, by simpa using hd.symm⟩
    refine h₂ q post hq ?_ ?_
    · rw [hs] at hlt; simp only [List.length_append] at hlt; omega
    · rcases hl with ⟨hnil, h0⟩ | ⟨b, hb, hbr⟩
      · have hp : p = [] ∧ q = [] := by simpa using hnil
        obtain ⟨rfl, rfl⟩ := hp
        exact Or.inl ⟨rfl, hcol (Or.inl ⟨rfl, h0⟩)⟩
      · by_cases hq0 : q = []
        · subst hq0
          exact Or.inl ⟨rfl, hcol (Or.inr ⟨b, by simpa using hb, hbr⟩)⟩
        · exact Or.inr ⟨b, by rw [getLast?_append_ne hq0] at hb; exact hb, hbr⟩

/-- A span with no line break before its last character is free when its start is not `[206]`:
    a line's text, with or without the break that ends it. -/
lemma oneLine {s s' : SurfPos} {body : List Char} (hs : s.chars = body ++ s'.chars)
    (hbody : ∀ c ∈ body.dropLast, ¬ isLineBreakProp c)
    (h0 : s.col = 0 → ¬ SCForbidden ⟨s.chars, 0⟩) : SForbiddenFree s s' := by
  intro pre post hpre hlt hl
  rcases hl with ⟨rfl, hc⟩ | ⟨b, hb, hbr⟩
  · have : post = s.chars := by simpa using hpre.symm
    rw [this]; exact h0 hc
  · exfalso
    have hlen : pre.length < body.length := by
      rw [hs] at hlt; simp only [List.length_append] at hlt; omega
    have hpb : pre <+: body :=
      List.prefix_of_prefix_length_le ⟨post, hpre.symm⟩ ⟨s'.chars, hs.symm⟩ (Nat.le_of_lt hlen)
    have hpd : pre <+: body.dropLast := by
      obtain ⟨t, rfl⟩ := hpb
      have ht : t ≠ [] := by rintro rfl; simp at hlen
      rw [List.dropLast_append_of_ne_nil ht]
      exact List.prefix_append _ _
    exact hbody b (hpd.subset (List.mem_of_getLast? hb)) hbr

/-- The dispatch half of the scanner-side fact: at column 0 on `[206]`, a structural dispatch
    that does not refuse IS the marker's own step (`---` or `...`); no content step starts
    there. -/
lemma dispatchStructural_of_boundary {s : ScannerState} {c : Char} {r : Option ScannerState}
    (h0 : s.col = 0) (hb : atDocumentBoundary s = true)
    (h : scanNextToken_dispatchStructural s c = .ok r) :
    (atDocumentStart s = true ∧ r = some (scanDocumentStart s)) ∨
      (atDocumentEnd s = true ∧ ∃ s', scanDocumentEnd s = .ok s' ∧ r = some s') := by
  have hc : (s.col == 0) = true := by simp [h0]
  unfold scanNextToken_dispatchStructural at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · by_cases hs : atDocumentStart s = true
      · simp only [hc, hs, Bool.and_self, ite_true] at h
        exact Or.inl ⟨hs, by injection h with h; exact h.symm⟩
      · have he : atDocumentEnd s = true := by
          simp only [atDocumentBoundary, Bool.or_eq_true] at hb
          exact hb.resolve_left hs
        simp only [hc, hs, he, Bool.and_self, Bool.and_false, Bool.false_eq_true, ite_false,
          ite_true] at h
        cases hd : scanDocumentEnd s with
        | error e => rw [hd] at h; exact absurd h (by simp)
        | ok s' =>
          rw [hd] at h
          exact Or.inr ⟨he, s', rfl, by injection h with h; exact h.symm⟩


open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling L4YAML.Proofs.ScalarCoupling
  L4YAML.Proofs.ScalarProduction

/-! ## The plain walk (item 576)

`collectPlainScalarLoop` crosses a line break only through a fold (`foldQuotedNewlines` in flow,
`collectPlainScalar_handleBlockLineBreak` in block), whose text is white space and breaks, and it
tests `[206]` at the head of every iteration that reads a character.  So the span it consumes is
`SForbiddenFree`. -/

/-- A run of white space and line breaks from `s` to `s'`: `s'` is `s` itself when the run is
    empty, and stands at column 0 right behind a break. -/
def SBlankRun (s s' : SurfPos) : Prop :=
  ∃ p, s.chars = p ++ s'.chars ∧ (∀ c ∈ p, isBlankProp c) ∧ (p = [] → s' = s) ∧
    (∀ b, p.getLast? = some b → isLineBreakProp b → s'.col = 0)

namespace SBlankRun

lemma refl (s : SurfPos) : SBlankRun s s :=
  ⟨[], by simp, by simp, fun _ => rfl, by simp⟩

lemma trans {a b c : SurfPos} (h₁ : SBlankRun a b) (h₂ : SBlankRun b c) : SBlankRun a c := by
  obtain ⟨p, hp, hb, he, hc⟩ := h₁
  obtain ⟨q, hq, hb', he', hc'⟩ := h₂
  by_cases hq0 : q = []
  · obtain rfl := he' hq0
    exact ⟨p, hp, hb, he, hc⟩
  · refine ⟨p ++ q, by rw [hp, hq, List.append_assoc], ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact hb x h
      · exact hb' x h
    · intro h
      exact absurd (List.append_eq_nil_iff.1 h).2 hq0
    · intro x hx
      rw [getLast?_append_ne hq0] at hx
      exact hc' x hx

lemma of_break {s s' : SurfPos} (h : SBBreak s s') : SBlankRun s s' := by
  cases h with
  | crLf rest col =>
    exact ⟨['\r', '\n'], rfl, by simp [isBlankProp, isLineBreakProp, isLineFeedProp,
      isCarriageReturnProp], by simp, fun _ _ _ => rfl⟩
  | cr rest col =>
    exact ⟨['\r'], rfl, by simp [isBlankProp, isLineBreakProp, isCarriageReturnProp], by simp,
      fun _ _ _ => rfl⟩
  | lf rest col =>
    exact ⟨['\n'], rfl, by simp [isBlankProp, isLineBreakProp, isLineFeedProp], by simp,
      fun _ _ _ => rfl⟩

lemma of_white {s s' : SurfPos} (h : SSWhite s s') : SBlankRun s s' := by
  cases h with
  | space rest col =>
    refine ⟨[' '], rfl, by simp [isBlankProp, isWhiteSpaceProp, isSpaceProp], by simp, ?_⟩
    intro b hb hbr
    obtain rfl : ' ' = b := by simpa using hb
    simp [isLineBreakProp, isLineFeedProp, isCarriageReturnProp] at hbr
  | tab rest col =>
    refine ⟨['\t'], rfl, by simp [isBlankProp, isWhiteSpaceProp, isTabProp], by simp, ?_⟩
    intro b hb hbr
    obtain rfl : '\t' = b := by simpa using hb
    simp [isLineBreakProp, isLineFeedProp, isCarriageReturnProp] at hbr

lemma of_gstar {P : SurfPos → SurfPos → Prop} (hP : ∀ a b, P a b → SBlankRun a b)
    {s s' : SurfPos} (h : GStar P s s') : SBlankRun s s' := by
  induction h with
  | nil s => exact refl s
  | cons a b c hab _ ih => exact trans (hP _ _ hab) ih

lemma of_gopt {P : SurfPos → SurfPos → Prop} (hP : ∀ a b, P a b → SBlankRun a b)
    {s s' : SurfPos} (h : GOpt P s s') : SBlankRun s s' := by
  match h with
  | .none _ => exact refl _
  | .some _ _ h => exact hP _ _ h

lemma of_indent {n : Nat} {s s' : SurfPos} (h : SIndent n s s') : SBlankRun s s' := by
  induction h with
  | zero s => exact refl s
  | succ n rest col s' _ ih => exact trans (of_white (.space rest col)) ih

lemma of_separateInLine {s s' : SurfPos} (h : SSeparateInLine s s') : SBlankRun s s' := by
  match h with
  | .whites _ _ (.mk _ _ _ hab hbc) =>
    exact trans (of_white hab) (of_gstar (fun _ _ => of_white) hbc)
  | .startOfLine chars => exact refl _

lemma of_flowLinePrefix {n : Nat} {s s' : SurfPos} (h : SFlowLinePrefix n s s') :
    SBlankRun s s' := by
  match h with
  | .mk _ _ _ _ hi ho => exact trans (of_indent hi) (of_gopt (fun _ _ => of_separateInLine) ho)

lemma of_lEmpty {n : Nat} {c : YamlContext} {s s' : SurfPos} (h : SLEmpty n c s s') :
    SBlankRun s s' := by
  match h with
  | .block _ _ _ _ _ _ ho hb =>
    exact trans (of_gopt (fun _ _ ⟨_, _, h⟩ => of_indent h) ho) (of_break hb)
  | .flow _ _ _ _ _ _ ho hb =>
    exact trans (of_gopt (fun _ _ => of_flowLinePrefix) ho) (of_break hb)
  | .flowLt _ _ _ _ _ _ ⟨_, _, hi⟩ hb =>
    exact trans (of_indent hi) (of_break hb)

/-- A blank run holds no `[206]`: every character in it is white space or a break. -/
lemma free {s s' : SurfPos} (h : SBlankRun s s') : SForbiddenFree s s' := by
  obtain ⟨p, hp, hb, -, -⟩ := h
  intro pre post hpre hlt _ hf
  have hlen : pre.length < p.length := by
    rw [hp] at hlt; simp only [List.length_append] at hlt; omega
  obtain ⟨q, rfl⟩ : pre <+: p :=
    List.prefix_of_prefix_length_le ⟨post, hpre.symm⟩ ⟨s'.chars, hp.symm⟩ (Nat.le_of_lt hlen)
  have hpost : post = q ++ s'.chars := by
    have : pre ++ post = pre ++ (q ++ s'.chars) := by rw [← hpre, hp, List.append_assoc]
    exact List.append_cancel_left this
  cases q with
  | nil => simp at hlen
  | cons c t =>
    have hc : isBlankProp c := hb c (by simp)
    rw [hpost] at hf
    generalize hq : (c :: t ++ s'.chars) = l at hf
    have hcc : c = '-' ∨ c = '.' := by
      cases hf with
      | directivesEnd rest _ => exact Or.inl (List.cons.inj hq).1
      | documentEnd rest _ => exact Or.inr (List.cons.inj hq).1
    rcases hcc with rfl | rfl <;>
      simp [isBlankProp, isWhiteSpaceProp, isSpaceProp, isTabProp, isLineBreakProp,
        isLineFeedProp, isCarriageReturnProp] at hc

/-- A blank run then a free span: the joint is at column 0 when it is a line start. -/
lemma append_free {s m s' : SurfPos} (h : SBlankRun s m) (h₂ : SForbiddenFree m s') :
    SForbiddenFree s s' := by
  obtain ⟨p, hp, hb, he, hc⟩ := id h
  refine append h.free h₂ hp ?_
  rintro (⟨rfl, h0⟩ | ⟨b, hl, hbr⟩)
  · rw [he rfl]; exact h0
  · exact hc b hl hbr

end SBlankRun

/-- `[206]` at a surface position is a document marker as the scanner reads it. -/
lemma docMarkerAt_of_sCForbidden {sp : SurfPos} (h : SCForbidden ⟨sp.chars, 0⟩) :
    DocMarkerAt sp := by
  generalize hc : sp.chars = l at h
  have hfol : ∀ r, Surface.isMarkerFollower r → ∀ c, r.head? = some c → isBlankBool c = true := by
    intro r hr c hh
    cases r with
    | nil => simp at hh
    | cons d t =>
      obtain rfl : d = c := by simpa using hh
      simpa [Surface.isMarkerFollower, isBlankBool, isWhiteSpaceProp, isSpaceProp, isTabProp,
        isLineBreakProp, isLineFeedProp, isCarriageReturnProp, isWhiteSpaceBool, isSpaceBool,
        isTabBool, isLineBreakBool, isLineFeedBool, isCarriageReturnBool, or_assoc] using hr
  cases h with
  | directivesEnd rest hF => exact ⟨'-', rest, Or.inl rfl, hc, hfol rest hF⟩
  | documentEnd rest hF => exact ⟨'.', rest, Or.inr rfl, hc, hfol rest hF⟩

/-- An iteration of the plain walk that does not terminate on its character does not stand on
    `[206]`: the terminator test reads the document boundary at column 0. -/
lemma not_sCForbidden_of_terminates_none {sc : ScannerState} {sp : SurfPos} {c : Char}
    {content spaces : String} {inFlow : Bool}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (h : collectPlainScalar_terminates? c sc content spaces inFlow = none) (h0 : sp.col = 0) :
    ¬ SCForbidden ⟨sp.chars, 0⟩ := by
  intro hf
  have hb := atDocumentBoundary_true_of_marker hcorr (docMarkerAt_of_sCForbidden hf) h0
  have hcol : sc.col = 0 := by rw [← hcorr.col_eq]; exact h0
  obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
  have hc : c = '-' ∨ c = '.' := by
    generalize hq : (c :: rest) = l at hf
    cases hf with
    | directivesEnd r _ => exact Or.inl (List.cons.inj hq).1
    | documentEnd r _ => exact Or.inr (List.cons.inj hq).1
  unfold collectPlainScalar_terminates? at h
  rcases hc with rfl | rfl <;> simp [hb, hcol] at h <;> split at h <;> simp_all

/-- One character that is not a break, read from a position that is not `[206]`. -/
lemma advance_free {sc : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (hnl : c ≠ '\n') (hcr : c ≠ '\r')
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩) :
    ∃ sp₁, ScannerSurfCorr sc.advance sp₁ ∧
      ∀ sp', SForbiddenFree sp₁ sp' → SForbiddenFree sp sp' := by
  obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
  refine ⟨⟨rest, sc.col + 1⟩,
    advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hnl hcr, ?_⟩
  intro sp' h₂
  refine append (p := [c]) (oneLine (body := [c]) rfl (by simp) h0) h₂ rfl ?_
  rintro (⟨h, -⟩ | ⟨b, hl, hbr⟩)
  · cases h
  · obtain rfl : c = b := by simpa using hl
    rcases hbr with h | h
    · exact absurd (by simpa [isLineFeedProp] using h) hnl
    · exact absurd (by simpa [isCarriageReturnProp] using h) hcr

/-- **The plain walk's half of the scanner-side `[206]` fact.**  The span
    `collectPlainScalarLoop` consumes holds no `[206]` line start: from any state, with any
    fuel, in flow or block context. -/
lemma collectPlainScalarLoop_forbiddenFree (sc : ScannerState) (sp : SurfPos)
    (content spaces : String) (fuel : Nat) (inFlow : Bool) (contentIndent inputEnd : Nat)
    {result : PlainScalarResult}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : collectPlainScalarLoop sc content spaces fuel inFlow contentIndent inputEnd
           = .ok result) :
    ∃ sp', ScannerSurfCorr result.state sp' ∧ SForbiddenFree sp sp' := by
  have stay : ∃ sp', ScannerSurfCorr sc sp' ∧ SForbiddenFree sp sp' :=
    ⟨sp, hcorr, nil (Nat.le_refl _)⟩
  induction fuel generalizing sc sp content spaces with
  | zero =>
    simp [collectPlainScalarLoop] at hok; subst hok; exact stay
  | succ fuel' ih =>
    unfold collectPlainScalarLoop at hok
    split at hok
    · have h := Except.ok.inj hok; subst h; exact stay
    · rename_i c hpeek
      split at hok
      · rename_i r_term h_term
        have h := Except.ok.inj hok; subst h
        rw [terminates_state_eq c sc content spaces inFlow r_term h_term]
        exact stay
      · rename_i h_term_none
        have h0 := not_sCForbidden_of_terminates_none hcorr hpeek h_term_none
        split at hok
        · rename_i hlb
          split at hok
          · simp only [bind, Except.bind] at hok
            split at hok <;> try contradiction
            rename_i fold_result heq
            cases fold_result with
            | mk folded s_fold =>
              split at hok
              · have h := Except.ok.inj hok; subst h; exact stay
              · split at hok
                · cases hok
                generalize h_loop : collectPlainScalarLoop s_fold _ "" fuel' inFlow
                  contentIndent inputEnd = cont_result at hok
                cases cont_result with
                | ok inner_result =>
                  dsimp only [] at hok
                  split at hok
                  · have h := Except.ok.inj hok; subst h; exact stay
                  · have h := Except.ok.inj hok; subst h
                    obtain ⟨sp₁, sp₂, sp₃, hbr, hem, hpre, hc₃⟩ :=
                      foldQuotedNewlines_prod sc sp c hcorr hpeek hlb heq
                    obtain ⟨sp', hc', hf'⟩ := ih s_fold sp₃ _ "" hc₃ h_loop
                      ⟨sp₃, hc₃, nil (Nat.le_refl _)⟩
                    exact ⟨sp', hc', SBlankRun.append_free
                      ((SBlankRun.of_break hbr).trans
                        ((SBlankRun.of_gstar (fun _ _ => SBlankRun.of_lEmpty) hem).trans
                          (SBlankRun.of_flowLinePrefix hpre))) hf'⟩
                | error e => simp at hok
          · split at hok
            · have h := Except.ok.inj hok; subst h; exact stay
            · rename_i content' s'' hblk
              split at hok
              · have h := Except.ok.inj hok; subst h; exact stay
              · generalize h_loop : collectPlainScalarLoop s'' content' "" fuel' inFlow
                  contentIndent inputEnd = cont_result at hok
                cases cont_result with
                | ok inner_result =>
                  dsimp only [] at hok
                  split at hok
                  · have h := Except.ok.inj hok; subst h; exact stay
                  · have h := Except.ok.inj hok; subst h
                    obtain ⟨sp₁, sp₂, sp₃, hbr, hem, hpre, hc₃⟩ :=
                      handleBlockLineBreak_prod sc sp c content contentIndent inputEnd
                        hcorr hpeek hlb hblk
                    obtain ⟨sp', hc', hf'⟩ := ih s'' sp₃ content' "" hc₃ h_loop
                      ⟨sp₃, hc₃, nil (Nat.le_refl _)⟩
                    exact ⟨sp', hc', SBlankRun.append_free
                      ((SBlankRun.of_break hbr).trans
                        ((SBlankRun.of_gstar (fun _ _ => SBlankRun.of_lEmpty) hem).trans
                          (SBlankRun.of_flowLinePrefix hpre))) hf'⟩
                | error e => simp at hok
        · split at hok
          · rename_i hws_char
            obtain ⟨sp₁, hc₁, hjoin⟩ := advance_free hcorr hpeek
              (isWhiteSpace_not_newline c hws_char) (isWhiteSpace_not_cr c hws_char) h0
            obtain ⟨sp', hc', hf'⟩ := ih sc.advance sp₁ content (spaces.push c) hc₁ hok
              ⟨sp₁, hc₁, nil (Nat.le_refl _)⟩
            exact ⟨sp', hc', hjoin sp' hf'⟩
          · split at hok
            · have h := Except.ok.inj hok; subst h; exact stay
            · rename_i h_unsafe
              have h_safe : isPlainSafeBool c inFlow = true := by
                cases hb : isPlainSafeBool c inFlow <;> simp_all
              obtain ⟨sp₁, hc₁, hjoin⟩ := advance_free hcorr hpeek
                (isPlainSafe_not_newline h_safe).1 (isPlainSafe_not_newline h_safe).2 h0
              obtain ⟨sp', hc', hf'⟩ := ih sc.advance sp₁ _ "" hc₁ hok
                ⟨sp₁, hc₁, nil (Nat.le_refl _)⟩
              exact ⟨sp', hc', hjoin sp' hf'⟩

/-- The plain scalar's own step: the span `scanPlainScalar` consumes holds no `[206]` line
    start. -/
lemma scanPlainScalar_forbiddenFree {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hok : scanPlainScalar sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  unfold scanPlainScalar at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · simp at hok
  · rename_i result hloop
    simp only [Except.ok.injEq] at hok; subst hok
    obtain ⟨sp', hc', hf'⟩ :=
      collectPlainScalarLoop_forbiddenFree sc sp "" "" _ _ _ _ hcorr hloop
    exact ⟨sp',
      corr_of_simpleKeyAllowed_needIndentCheck_update false false (corr_of_emitAt _ _ hc'), hf'⟩

/-! ## The quoted walks -/

/-- A landing the quoted walks accept — neither `---` nor `...` read at it — is not `[206]`. -/
lemma not_sCForbidden_of_boundary_false {sc : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp)
    (h : ¬ (atDocumentStart sc || atDocumentEnd sc) = true) (h0 : sp.col = 0) :
    ¬ SCForbidden ⟨sp.chars, 0⟩ := fun hf =>
  h (atDocumentBoundary_true_of_marker hcorr (docMarkerAt_of_sCForbidden hf) h0)

/-- A non-empty run with no line break, read from a position that is not `[206]`. -/
lemma inline_free {sp sp₁ : SurfPos} {body : List Char} (hs : sp.chars = body ++ sp₁.chars)
    (hne : body ≠ []) (hb : ∀ c ∈ body, ¬ isLineBreakProp c)
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩) :
    ∀ sp', SForbiddenFree sp₁ sp' → SForbiddenFree sp sp' := by
  intro sp' h₂
  refine append (p := body)
    (oneLine (body := body) hs (fun c hc => hb c ((List.dropLast_sublist body).subset hc)) h0) h₂ hs ?_
  rintro (⟨h, -⟩ | ⟨b, hl, hbr⟩)
  · exact absurd h hne
  · exact absurd hbr (hb b (List.mem_of_getLast? hl))

private lemma not_break_of_ne {c : Char} (hnl : c ≠ '\n') (hcr : c ≠ '\r') :
    ¬ isLineBreakProp c := by
  rintro (h | h)
  · exact hnl (by simpa [isLineFeedProp] using h)
  · exact hcr (by simpa [isCarriageReturnProp] using h)

/-- `advance_free` with the column it lands on: past a character that is not a break the
    column is not 0. -/
lemma advance_inline {sc : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (hnl : c ≠ '\n') (hcr : c ≠ '\r')
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩) :
    ∃ sp₁, ScannerSurfCorr sc.advance sp₁ ∧ sp₁.col ≠ 0 ∧
      ∀ sp', SForbiddenFree sp₁ sp' → SForbiddenFree sp sp' := by
  obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
  exact ⟨⟨rest, sc.col + 1⟩,
    advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hnl hcr, by simp,
    inline_free (body := [c]) rfl (by simp) (by simpa using not_break_of_ne hnl hcr) h0⟩

/-- A hex escape's letter and digits: one line, landing past column 0. -/
lemma hexEscape_inline {sc s' : ScannerState} {sp : SurfPos} {c ch : Char} {n : Nat}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (hnl : c ≠ '\n') (hcr : c ≠ '\r')
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩)
    (hok : parseHexEscape sc.advance n = .ok (ch, s')) :
    ∃ sp₁, ScannerSurfCorr s' sp₁ ∧ sp₁.col ≠ 0 ∧
      ∀ sp', SForbiddenFree sp₁ sp' → SForbiddenFree sp sp' := by
  obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
  have ha := advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hnl hcr
  obtain ⟨consumed, rest', hch, -, hhex, hc⟩ := parseHexEscape_prod sc.advance rest _ n ha hok
  refine ⟨⟨rest', sc.col + 1 + n⟩, hc, by simp, ?_⟩
  refine inline_free (body := c :: consumed) (by simp [hch]) (by simp) ?_ h0
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact not_break_of_ne hnl hcr
  · have hx := hhex d hd
    refine not_break_of_ne ?_ ?_ <;> rintro rfl <;> revert hx <;> unfold isNsHexDigit <;> decide

/-- An escape's body (the character after `\`, and a hex escape's digits): one line, landing
    past column 0. -/
lemma processEscape_inline {sc s' : ScannerState} {sp : SurfPos} {ch : Char}
    (hcorr : ScannerSurfCorr sc sp)
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩)
    (hok : processEscape sc = .ok (ch, s')) :
    ∃ sp₁, ScannerSurfCorr s' sp₁ ∧ sp₁.col ≠ 0 ∧
      ∀ sp', SForbiddenFree sp₁ sp' → SForbiddenFree sp sp' := by
  unfold processEscape at hok
  split at hok
  · simp at hok
  · rename_i c hpeek
    dsimp only [] at hok
    split at hok <;> first
      | exact hexEscape_inline hcorr hpeek (by decide) (by decide) h0 hok
      | (obtain ⟨-, rfl⟩ := hok
         exact advance_inline hcorr hpeek (by decide) (by decide) h0)
      | (simp at hok)

/-- **The double-quoted walk's half of the scanner-side `[206]` fact.**  From a position that
    is not `[206]`, the span `collectDoubleQuotedLoop` consumes holds no `[206]` line start:
    each fold's landing is read against `---` and `...` before the walk goes on. -/
lemma collectDoubleQuotedLoop_forbiddenFree (sc : ScannerState) (sp : SurfPos)
    (content : String) (fuel : Nat)
    (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd : Nat)
    (protectedLen : Nat)
    {result_content : String} {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩)
    (hok : collectDoubleQuotedLoop sc content fuel startPos inFlow currentIndent inputEnd
           protectedLen = .ok (result_content, s')) :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  induction fuel generalizing sc sp content protectedLen with
  | zero => simp [collectDoubleQuotedLoop] at hok
  | succ fuel' ih =>
    unfold collectDoubleQuotedLoop at hok
    split at hok
    · exact absurd hok (by simp)
    · rename_i hpeek
      simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨-, rfl⟩ := hok
      obtain ⟨sp₁, hc₁, -, hj⟩ := advance_inline hcorr hpeek (by decide) (by decide) h0
      exact ⟨sp₁, hc₁, hj sp₁ (nil (Nat.le_refl _))⟩
    · rename_i hpeek
      obtain ⟨sp₁, hc₁, hcol₁, hj₁⟩ := advance_inline hcorr hpeek (by decide) (by decide) h0
      dsimp only [] at hok
      split at hok
      · rename_i c2 hpeek2
        split at hok
        · rename_i hlb
          simp only [bind, Except.bind] at hok
          split at hok
          · exact absurd hok (by simp)
          · rename_i fold_result hfold
            obtain ⟨folded, s_fold⟩ := fold_result
            obtain ⟨_, _, sp₃, hbr, hem, hpre, hc₃⟩ :=
              foldQuotedNewlines_prod sc.advance sp₁ c2 hc₁ hpeek2 hlb hfold
            have hrun := (SBlankRun.of_break hbr).trans
              ((SBlankRun.of_gstar (fun _ _ => SBlankRun.of_lEmpty) hem).trans
                (SBlankRun.of_flowLinePrefix hpre))
            split at hok
            · simp at hok
            · rename_i hnb
              split at hok
              · simp at hok
              · obtain ⟨sp', hc', hf'⟩ := ih _ sp₃ _ _ hc₃
                  (not_sCForbidden_of_boundary_false hc₃ hnb) hok
                exact ⟨sp', hc', hj₁ sp' (hrun.append_free hf')⟩
        · simp only [bind, Except.bind] at hok
          split at hok
          · exact absurd hok (by simp)
          · rename_i esc_result hproc
            obtain ⟨sp₂, hc₂, hcol₂, hj₂⟩ :=
              processEscape_inline hc₁ (fun h => absurd h hcol₁) hproc
            obtain ⟨sp', hc', hf'⟩ := ih _ sp₂ _ _ hc₂ (fun h => absurd h hcol₂) hok
            exact ⟨sp', hc', hj₁ sp' (hj₂ sp' hf')⟩
      · exact absurd hok (by simp)
    · rename_i c hne_dq hne_bs hpeek
      split at hok
      · rename_i hlb
        simp only [bind, Except.bind] at hok
        split at hok
        · exact absurd hok (by simp)
        · rename_i fold_result hfold
          obtain ⟨folded, s_fold⟩ := fold_result
          obtain ⟨_, _, sp₃, hbr, hem, hpre, hc₃⟩ :=
            foldQuotedNewlines_prod sc sp c hcorr hpeek hlb hfold
          have hrun := (SBlankRun.of_break hbr).trans
            ((SBlankRun.of_gstar (fun _ _ => SBlankRun.of_lEmpty) hem).trans
              (SBlankRun.of_flowLinePrefix hpre))
          split at hok
          · simp at hok
          · rename_i hnb
            split at hok
            · simp at hok
            · obtain ⟨sp', hc', hf'⟩ := ih _ sp₃ _ _ hc₃
                (not_sCForbidden_of_boundary_false hc₃ hnb) hok
              exact ⟨sp', hc', hrun.append_free hf'⟩
      · rename_i hlb
        split at hok
        · simp at hok
        · obtain ⟨sp₁, hc₁, hcol₁, hj₁⟩ := advance_inline hcorr hpeek
            (by rintro rfl; revert hlb; decide) (by rintro rfl; revert hlb; decide) h0
          obtain ⟨sp', hc', hf'⟩ := ih sc.advance sp₁ _ _ hc₁ (fun h => absurd h hcol₁) hok
          exact ⟨sp', hc', hj₁ sp' hf'⟩

/-- **The single-quoted walk's half.**  As the double-quoted walk, without escapes. -/
lemma collectSingleQuotedLoop_forbiddenFree (sc : ScannerState) (sp : SurfPos)
    (content : String) (fuel : Nat)
    (startPos : YamlPos) (inFlow : Bool) (currentIndent : Int) (inputEnd : Nat)
    {result_content : String} {s' : ScannerState}
    (hcorr : ScannerSurfCorr sc sp)
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩)
    (hok : collectSingleQuotedLoop sc content fuel startPos inFlow currentIndent inputEnd
           = .ok (result_content, s')) :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  induction fuel generalizing sc sp content with
  | zero => simp [collectSingleQuotedLoop] at hok
  | succ fuel' ih =>
    unfold collectSingleQuotedLoop at hok
    split at hok
    · exact absurd hok (by simp)
    · rename_i hpeek
      obtain ⟨sp₁, hc₁, hcol₁, hj₁⟩ := advance_inline hcorr hpeek (by decide) (by decide) h0
      dsimp only [] at hok
      split at hok
      · rename_i hpeek2
        obtain ⟨sp₂, hc₂, hcol₂, hj₂⟩ := advance_inline hc₁ hpeek2 (by decide) (by decide)
          (fun h => absurd h hcol₁)
        obtain ⟨sp', hc', hf'⟩ := ih sc.advance.advance sp₂ _ hc₂ (fun h => absurd h hcol₂) hok
        exact ⟨sp', hc', hj₁ sp' (hj₂ sp' hf')⟩
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨-, rfl⟩ := hok
        exact ⟨sp₁, hc₁, hj₁ sp₁ (nil (Nat.le_refl _))⟩
    · rename_i c hne_sq hpeek
      split at hok
      · rename_i hlb
        simp only [bind, Except.bind] at hok
        split at hok
        · exact absurd hok (by simp)
        · rename_i fold_result hfold
          obtain ⟨folded, s_fold⟩ := fold_result
          obtain ⟨_, _, sp₃, hbr, hem, hpre, hc₃⟩ :=
            foldQuotedNewlines_prod sc sp c hcorr hpeek hlb hfold
          have hrun := (SBlankRun.of_break hbr).trans
            ((SBlankRun.of_gstar (fun _ _ => SBlankRun.of_lEmpty) hem).trans
              (SBlankRun.of_flowLinePrefix hpre))
          split at hok
          · simp at hok
          · rename_i hnb
            split at hok
            · simp at hok
            · obtain ⟨sp', hc', hf'⟩ := ih _ sp₃ _ hc₃
                (not_sCForbidden_of_boundary_false hc₃ hnb) hok
              exact ⟨sp', hc', hrun.append_free hf'⟩
      · rename_i hlb
        split at hok
        · simp at hok
        · obtain ⟨sp₁, hc₁, hcol₁, hj₁⟩ := advance_inline hcorr hpeek
            (by rintro rfl; revert hlb; decide) (by rintro rfl; revert hlb; decide) h0
          obtain ⟨sp', hc', hf'⟩ := ih sc.advance sp₁ _ hc₁ (fun h => absurd h hcol₁) hok
          exact ⟨sp', hc', hj₁ sp' hf'⟩

/-- A position whose first character is neither `-` nor `.` is not `[206]`. -/
lemma not_sCForbidden_of_head {sp : SurfPos} {c : Char} {rest : List Char}
    (hs : sp.chars = c :: rest) (hd : c ≠ '-') (hp : c ≠ '.') : ¬ SCForbidden ⟨sp.chars, 0⟩ := by
  intro hf
  generalize hq : sp.chars = l at hf
  rw [hs] at hq
  cases hf with
  | directivesEnd r _ => exact hd (List.cons.inj hq).1
  | documentEnd r _ => exact hp (List.cons.inj hq).1

/-- The double-quoted scalar's own step, read at its opening quote. -/
lemma scanDoubleQuoted_forbiddenFree {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some '"')
    (hok : scanDoubleQuoted sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  obtain ⟨rest, hsp⟩ := peek_some_sp hcorr hpeek
  obtain ⟨sp₁, hc₁, hcol₁, hj₁⟩ := advance_inline hcorr hpeek (by decide) (by decide)
    (fun _ => not_sCForbidden_of_head (by rw [hsp]) (by decide) (by decide))
  unfold scanDoubleQuoted at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · simp at hok
  · rename_i pair hloop
    obtain ⟨content, s_after_close⟩ := pair
    simp only [] at hloop hok
    obtain ⟨sp', hc', hf'⟩ := collectDoubleQuotedLoop_forbiddenFree sc.advance sp₁ "" _ _ _ _ _ 0
      hc₁ (fun h => absurd h hcol₁) hloop
    have hres := corr_of_simpleKeyAllowed_needIndentCheck_update false false
      (corr_of_emitAt (sc.currentPos) (.scalar content .doubleQuoted) hc')
    split at hok
    · split at hok
      · simp at hok
      · have h := Except.ok.inj hok; subst h
        exact ⟨sp', hres, hj₁ sp' hf'⟩
    · have h := Except.ok.inj hok; subst h
      exact ⟨sp', hres, hj₁ sp' hf'⟩

/-- The single-quoted scalar's own step, read at its opening quote. -/
lemma scanSingleQuoted_forbiddenFree {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some '\'')
    (hok : scanSingleQuoted sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  obtain ⟨rest, hsp⟩ := peek_some_sp hcorr hpeek
  obtain ⟨sp₁, hc₁, hcol₁, hj₁⟩ := advance_inline hcorr hpeek (by decide) (by decide)
    (fun _ => not_sCForbidden_of_head (by rw [hsp]) (by decide) (by decide))
  unfold scanSingleQuoted at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · simp at hok
  · rename_i pair hloop
    obtain ⟨content, s_after_close⟩ := pair
    simp only [] at hloop hok
    obtain ⟨sp', hc', hf'⟩ := collectSingleQuotedLoop_forbiddenFree sc.advance sp₁ "" _ _ _ _ _
      hc₁ (fun h => absurd h hcol₁) hloop
    have hres := corr_of_simpleKeyAllowed_needIndentCheck_update false false
      (corr_of_emitAt (sc.currentPos) (.scalar content .singleQuoted) hc')
    split at hok
    · split at hok
      · simp at hok
      · have h := Except.ok.inj hok; subst h
        exact ⟨sp', hres, hj₁ sp' hf'⟩
    · have h := Except.ok.inj hok; subst h
      exact ⟨sp', hres, hj₁ sp' hf'⟩

/-! ## The block-scalar walk (item 630) -/

/-- `s'` stands behind `s` on the same line: no line break between them. -/
def SInline (s s' : SurfPos) : Prop :=
  ∃ body, s.chars = body ++ s'.chars ∧ (∀ c ∈ body, ¬ isLineBreakProp c) ∧ (body = [] → s' = s)

namespace SInline

lemma refl (s : SurfPos) : SInline s s := ⟨[], rfl, by simp, fun _ => rfl⟩

lemma trans {a b c : SurfPos} (h₁ : SInline a b) (h₂ : SInline b c) : SInline a c := by
  obtain ⟨p, hp, hpb, hpe⟩ := h₁
  obtain ⟨q, hq, hqb, hqe⟩ := h₂
  refine ⟨p ++ q, by rw [hp, hq, List.append_assoc], ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact hpb x h
    · exact hqb x h
  · intro h
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h
    rw [hqe rfl, hpe rfl]

/-- An inline run from a position that is not `[206]`, then a free span. -/
lemma free_append {s m s' : SurfPos} (h : SInline s m)
    (h0 : s.col = 0 → ¬ SCForbidden ⟨s.chars, 0⟩) (h₂ : SForbiddenFree m s') :
    SForbiddenFree s s' := by
  obtain ⟨body, hs, hb, he⟩ := h
  by_cases hne : body = []
  · rw [← he hne]; exact h₂
  · exact inline_free hs hne hb h0 s' h₂

/-- One character that is not a break. -/
lemma of_advance {sc : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (hlb : ¬ isLineBreakBool c = true) :
    ∃ sp₁, ScannerSurfCorr sc.advance sp₁ ∧ SInline sp sp₁ := by
  have hnl : c ≠ '\n' := by rintro rfl; exact hlb (by decide)
  have hcr : c ≠ '\r' := by rintro rfl; exact hlb (by decide)
  obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
  exact ⟨⟨rest, sc.col + 1⟩,
    advance_non_newline_corr sc c rest hcorr (peek_some_has_more hpeek) hnl hcr,
    [c], rfl, by simpa using not_break_of_ne hnl hcr, by simp⟩

end SInline

/-- The indent of a block-scalar line: spaces only. -/
lemma consumeExactSpaces_inline (sc : ScannerState) (sp : SurfPos) (count : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (consumeExactSpaces sc count).2 sp' ∧ SInline sp sp' := by
  induction count generalizing sc sp with
  | zero => simp [consumeExactSpaces]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ count' ih =>
    unfold consumeExactSpaces; split
    · rename_i hpeek
      obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by decide)
      obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ hc₁
      exact ⟨sp', hc', hi₁.trans hi'⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

/-- The text of a block-scalar line stops before its break. -/
lemma collectLineContentLoop_inline (sc : ScannerState) (sp : SurfPos)
    (content : String) (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectLineContentLoop sc content fuel).2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp content with
  | zero => simp [collectLineContentLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectLineContentLoop; split
    · rename_i c hpeek; split
      · exact ⟨sp, hcorr, SInline.refl sp⟩
      · rename_i hstop
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek
          (by intro h; exact hstop (by simp [h]))
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

/-- A comment's text stops before its break. -/
lemma collectCommentTextLoop_inline (sc : ScannerState) (sp : SurfPos)
    (text : String) (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectCommentTextLoop sc text fuel).2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp text with
  | zero => simp [collectCommentTextLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectCommentTextLoop; split
    · rename_i c hpeek; split
      · exact ⟨sp, hcorr, SInline.refl sp⟩
      · rename_i hstop
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek hstop
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

/-- **The block-scalar walk's half of the scanner-side `[206]` fact.**  The span
    `collectBlockScalarLoop` consumes holds no `[206]` line start, from any state, with any
    fuel and content indent: each line is read only behind the walk's own test of `---` and
    `...` at column 0.  The test precedes the indent, so content indent 0 is covered; the span
    excludes the landing position, so a walk that stops on a marker is free. -/
lemma collectBlockScalarLoop_forbiddenFree (sc : ScannerState) (sp : SurfPos)
    (rawContent : String) (fuel : Nat) (contentIndent inputEnd : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr
        (collectBlockScalarLoop sc rawContent fuel contentIndent inputEnd).2 sp' ∧
      SForbiddenFree sp sp' := by
  have stay : ∃ sp', ScannerSurfCorr sc sp' ∧ SForbiddenFree sp sp' :=
    ⟨sp, hcorr, nil (Nat.le_refl _)⟩
  induction fuel generalizing sc sp rawContent with
  | zero => simp [collectBlockScalarLoop]; exact stay
  | succ fuel' ih =>
    unfold collectBlockScalarLoop
    split
    · exact stay
    · rename_i hnb
      have h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩ := by
        intro hc hf
        have hb := atDocumentBoundary_true_of_marker hcorr (docMarkerAt_of_sCForbidden hf) hc
        have hcol : sc.col = 0 := by rw [← hcorr.col_eq]; exact hc
        exact hnb (by simp [hcol, hb])
      generalize hce : consumeExactSpaces sc contentIndent = p at *
      obtain ⟨spacesConsumed, s_after_spaces⟩ := p
      simp only [] at *
      obtain ⟨sp₁, hc₁, hi₁⟩ : ∃ sp', ScannerSurfCorr s_after_spaces sp' ∧ SInline sp sp' := by
        have := consumeExactSpaces_inline sc sp contentIndent hcorr
        rw [hce] at this; exact this
      split
      · exact ⟨sp₁, hc₁, hi₁.free_append h0 (nil (Nat.le_refl _))⟩
      · rename_i c hpeek
        split
        · rename_i hlb
          obtain ⟨sp₂, hbr, hc₂⟩ := consumeNewline_sbreak_corr _ sp₁ c hc₁ hpeek hlb
          obtain ⟨sp', hc', hf'⟩ := ih _ sp₂ _ hc₂ ⟨sp₂, hc₂, nil (Nat.le_refl _)⟩
          exact ⟨sp', hc', hi₁.free_append h0 ((SBlankRun.of_break hbr).append_free hf')⟩
        · split
          · exact stay
          · generalize hcl : collectLineContentLoop s_after_spaces "" _ = q2 at *
            obtain ⟨lineContent, s_after_line⟩ := q2
            simp only [] at *
            obtain ⟨sp₂, hc₂, hi₂⟩ :
                ∃ sp', ScannerSurfCorr s_after_line sp' ∧ SInline sp₁ sp' := by
              have := collectLineContentLoop_inline s_after_spaces sp₁ ""
                (inputEnd - s_after_spaces.offset + 1) hc₁
              rw [hcl] at this; exact this
            have hi := hi₁.trans hi₂
            split
            · rename_i c2 hpeek2
              split
              · rename_i hlb2
                obtain ⟨sp₃, hbr, hc₃⟩ := consumeNewline_sbreak_corr _ sp₂ c2 hc₂ hpeek2 hlb2
                obtain ⟨sp', hc', hf'⟩ := ih _ sp₃ _ hc₃ ⟨sp₃, hc₃, nil (Nat.le_refl _)⟩
                exact ⟨sp', hc', hi.free_append h0 ((SBlankRun.of_break hbr).append_free hf')⟩
              · split
                · exact stay
                · exact ⟨sp₂, hc₂, hi.free_append h0 (nil (Nat.le_refl _))⟩
            · exact ⟨sp₂, hc₂, hi.free_append h0 (nil (Nat.le_refl _))⟩

/-- A header indicator is the character under the cursor. -/
lemma peek_of_headerIndicator {sc : ScannerState} {chomp : ChompStyle}
    {explicitOffset : Option Nat} {c : Char}
    (h : peekBlockHeaderIndicator? sc chomp explicitOffset = some c) : sc.peek? = some c := by
  unfold peekBlockHeaderIndicator? at h
  split at h
  · rename_i c' hp
    split at h
    · simp at h
    · split at h
      · simp at h
      · obtain rfl := Option.some.inj h; exact hp
  · simp at h

/-- The header's indicators: a chomping sign and an indentation digit, on the opener's line. -/
lemma parseBlockHeaderLoop_inline (sc : ScannerState) (sp : SurfPos)
    (chomp : ChompStyle) (explicitOffset : Option Nat) (fuel : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (parseBlockHeaderLoop sc chomp explicitOffset fuel).2.2 sp' ∧
      SInline sp sp' := by
  induction fuel generalizing sc sp chomp explicitOffset with
  | zero => simp [parseBlockHeaderLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold parseBlockHeaderLoop; split
    · rename_i h
      obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr (peek_of_headerIndicator h) (by decide)
      obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ .strip explicitOffset hc₁
      exact ⟨sp', hc', hi₁.trans hi'⟩
    · rename_i h
      obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr (peek_of_headerIndicator h) (by decide)
      obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ .keep explicitOffset hc₁
      exact ⟨sp', hc', hi₁.trans hi'⟩
    · rename_i c _ _ _; split
      · rename_i hd
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr
            (peek_of_headerIndicator (c := c) (by assumption)) (by
          intro hl
          have : c = '\n' ∨ c = '\r' := by
            simpa [isLineBreakBool, isLineFeedBool, isCarriageReturnBool] using hl
          rcases this with rfl | rfl <;> simp at hd)
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ chomp _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

/-- White space is inline. -/
lemma SInline.of_whites {s s' : SurfPos} (h : GStar SSWhite s s') : SInline s s' := by
  induction h with
  | nil s => exact SInline.refl s
  | cons s₁ s₂ s₃ hw _ ih =>
    refine SInline.trans ?_ ih
    cases hw with
    | space rest col =>
      exact ⟨[' '], rfl, by simp [isLineBreakProp, isLineFeedProp, isCarriageReturnProp], by simp⟩
    | tab rest col =>
      exact ⟨['\t'], rfl, by simp [isLineBreakProp, isLineFeedProp, isCarriageReturnProp], by simp⟩

/-- The header's comment stays on the opener's line. -/
lemma scanBlockScalarSkipComment_inline (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (scanBlockScalarSkipComment sc) sp' ∧ SInline sp sp' := by
  unfold scanBlockScalarSkipComment
  split
  · rename_i hpeek
    dsimp only []
    split
    · split
      · obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by decide)
        obtain ⟨sp', hc', hi'⟩ := collectCommentTextLoop_inline sc.advance sp₁ ""
          (sc.advance.inputEnd - sc.advance.offset) hc₁
        exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
          hc'.indent_cols_nonneg⟩, hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩
  · exact ⟨sp, hcorr, SInline.refl sp⟩

/-- The block scalar's own step, read at its `|` or `>`: the span `scanBlockScalar` consumes
    holds no `[206]` line start. -/
lemma scanBlockScalar_forbiddenFree {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp)
    (hpeek : sc.peek? = some '|' ∨ sc.peek? = some '>')
    (hok : scanBlockScalar sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  obtain ⟨c, hpk, hd, hp, hlb⟩ : ∃ c, sc.peek? = some c ∧ c ≠ '-' ∧ c ≠ '.' ∧
      ¬ isLineBreakBool c = true := by
    rcases hpeek with h | h
    · exact ⟨_, h, by decide, by decide, by decide⟩
    · exact ⟨_, h, by decide, by decide, by decide⟩
  have h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩ := by
    obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpk
    exact fun _ => not_sCForbidden_of_head rfl hd hp
  unfold scanBlockScalar at hok
  dsimp only [] at hok
  obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpk hlb
  obtain ⟨sp₂, hc₂, hi₂⟩ := parseBlockHeaderLoop_inline sc.advance sp₁ .clip none 2 hc₁
  obtain ⟨sp₃, hw, hc₃⟩ := skipWhitespace_corr _ sp₂ hc₂
  obtain ⟨sp₄, hc₄, hi₄⟩ := scanBlockScalarSkipComment_inline _ sp₃ hc₃
  have hi := ((hi₁.trans hi₂).trans (SInline.of_whites hw)).trans hi₄
  split at hok
  · simp at hok
  · rename_i s_nl hcn
    obtain ⟨sp₅, hc₅, hjoin⟩ : ∃ sp₅, ScannerSurfCorr s_nl sp₅ ∧
        ∀ sp', SForbiddenFree sp₅ sp' → SForbiddenFree sp sp' := by
      unfold scanBlockScalarConsumeNewline at hcn
      split at hcn
      · rename_i c' hpeek'
        split at hcn
        · rename_i hlb'
          have h := Except.ok.inj hcn; subst h
          obtain ⟨sp₅, hbr, hc₅⟩ := consumeNewline_sbreak_corr _ sp₄ c' hc₄ hpeek' hlb'
          exact ⟨sp₅, hc₅, fun sp' hf' =>
            hi.free_append h0 ((SBlankRun.of_break hbr).append_free hf')⟩
        · split at hcn
          · have h := Except.ok.inj hcn; subst h
            exact ⟨sp₄, hc₄, fun sp' hf' => hi.free_append h0 hf'⟩
          · exact absurd hcn (by simp)
      · have h := Except.ok.inj hcn; subst h
        exact ⟨sp₄, hc₄, fun sp' hf' => hi.free_append h0 hf'⟩
    unfold scanBlockScalarBody at hok
    dsimp only [] at hok
    split at hok
    · exact absurd hok (by simp)
    · have L : ∀ ci, ∃ sp', ScannerSurfCorr (collectBlockScalarLoop s_nl ""
          (sc.inputEnd - s_nl.offset + 1) ci sc.inputEnd).2 sp' ∧ SForbiddenFree sp sp' := by
        intro ci
        obtain ⟨sp', hc', hf'⟩ := collectBlockScalarLoop_forbiddenFree s_nl sp₅ ""
          (sc.inputEnd - s_nl.offset + 1) ci sc.inputEnd hc₅
        exact ⟨sp', hc', hjoin sp' hf'⟩
      repeat (any_goals (split at hok))
      all_goals (try contradiction)
      all_goals
        have h := Except.ok.inj hok
        subst h
        exact (L _).imp fun sp' h => ⟨⟨h.1.chars_from, h.1.col_eq, h.1.end_eq, h.1.input_prefix,
          h.1.indent_cols_nonneg⟩, h.2⟩

/-! ## The preprocess and directive walks (item 632) -/

/-- A character a `Bool` test accepts is not a break when the test refuses both breaks. -/
private lemma not_break_of_test {P : Char → Bool} {c : Char} (hP : P c = true)
    (h1 : P '\n' = false) (h2 : P '\r' = false) : ¬ isLineBreakBool c = true := by
  intro hl
  have : c = '\n' ∨ c = '\r' := by
    simpa [isLineBreakBool, isLineFeedBool, isCarriageReturnBool] using hl
  rcases this with rfl | rfl
  · rw [h1] at hP; exact absurd hP (by simp)
  · rw [h2] at hP; exact absurd hP (by simp)

/-- White space does not start at a character that is neither a space nor a tab. -/
lemma whites_eq_of_head {s s' : SurfPos} {c : Char} {rest : List Char}
    (h : GStar SSWhite s s') (hs : s.chars = c :: rest) (h1 : c ≠ ' ') (h2 : c ≠ '\t') :
    s' = s := by
  cases h with
  | nil => rfl
  | cons _ s₂ _ hw _ =>
    cases hw with
    | space r col => simp at hs; exact absurd hs.1.symm h1
    | tab r col => simp at hs; exact absurd hs.1.symm h2

/-- The preprocess's comment stays on its line, and reads nothing off a `#`. -/
lemma skipToContentComment_inline (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (skipToContentComment sc) sp' ∧ SInline sp sp' ∧
      (sc.peek? ≠ some '#' → sp' = sp) := by
  unfold skipToContentComment
  dsimp only []
  have stay : ∃ sp', ScannerSurfCorr sc sp' ∧ SInline sp sp' ∧
      (sc.peek? ≠ some '#' → sp' = sp) := ⟨sp, hcorr, SInline.refl sp, fun _ => rfl⟩
  split
  · rename_i hpeek
    obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by decide)
    obtain ⟨sp', hc', hi'⟩ := collectCommentTextLoop_inline sc.advance sp₁ ""
      (sc.advance.inputEnd - sc.advance.offset) hc₁
    split
    · split
      · exact ⟨sp', corr_of_comments_update _ hc', hi₁.trans hi', fun h => absurd hpeek h⟩
      · exact stay
    · split
      · exact ⟨sp', corr_of_comments_update _ hc', hi₁.trans hi', fun h => absurd hpeek h⟩
      · exact stay
  · exact stay

/-- **The preprocess's half of the scanner-side `[206]` fact.**  The span `skipToContentLoop`
    consumes holds no `[206]` line start, from any state and with any fuel: a round that starts
    on a `[206]` line start reads nothing, since `-` and `.` are neither white space, a `#` nor
    a break. -/
lemma skipToContentLoop_forbiddenFree (sc : ScannerState) (sp : SurfPos) (fuel : Nat)
    (s' : ScannerState) (hcorr : ScannerSurfCorr sc sp)
    (hok : skipToContentLoop sc fuel = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  induction fuel generalizing sc sp with
  | zero =>
    simp [skipToContentLoop] at hok; subst hok
    exact ⟨sp, hcorr, nil (Nat.le_refl _)⟩
  | succ fuel' ih =>
    unfold skipToContentLoop at hok
    split at hok
    · exact absurd hok (by simp)
    · rename_i s1 hws
      dsimp only [] at hok
      obtain ⟨sp₁, hw, hc₁⟩ := skipToContentWs_ok_corr sc sp s1 hcorr hws
      obtain ⟨sp₂, hc₂, hi₂, hid⟩ := skipToContentComment_inline s1 sp₁ hc₁
      have hi := (SInline.of_whites hw).trans hi₂
      by_cases hf : sp.col = 0 ∧ SCForbidden ⟨sp.chars, 0⟩
      · obtain ⟨c, rest, hs, hc⟩ : ∃ c rest, sp.chars = c :: rest ∧ (c = '-' ∨ c = '.') := by
          have h2 := hf.2
          generalize sp.chars = l at h2 ⊢
          cases h2 with
          | directivesEnd r _ => exact ⟨_, _, rfl, Or.inl rfl⟩
          | documentEnd r _ => exact ⟨_, _, rfl, Or.inr rfl⟩
        have hw1 : c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '#' ∧ ¬ isLineBreakBool c = true := by
          rcases hc with rfl | rfl <;> decide
        have e1 : sp₁ = sp := whites_eq_of_head hw hs hw1.1 hw1.2.1
        rw [e1] at hc₁ hid
        have e2 : sp₂ = sp := hid (by
          intro hp
          obtain ⟨r, hr⟩ := peek_some_sp hc₁ hp
          rw [hr] at hs
          exact hw1.2.2.1 (List.cons.inj hs).1.symm)
        rw [e2] at hc₂
        have hstay : skipToContentComment s1 = s' := by
          split at hok
          · rename_i c2 hpeek2
            obtain ⟨r, hr⟩ := peek_some_sp hc₂ hpeek2
            rw [hr] at hs
            obtain rfl := (List.cons.inj hs).1
            split at hok
            · exact absurd ‹_› hw1.2.2.2
            · exact Except.ok.inj hok
          · exact Except.ok.inj hok
        rw [← hstay]
        exact ⟨sp, hc₂, nil (Nat.le_refl _)⟩
      · have h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩ := fun h h' => hf ⟨h, h'⟩
        split at hok
        · rename_i c hpeek
          split at hok
          · rename_i hlb
            obtain ⟨sp₃, hbr, hc₃⟩ := consumeNewline_sbreak_corr _ sp₂ c hc₂ hpeek hlb
            split at hok
            all_goals
              obtain ⟨sp', hc', hf'⟩ := ih _ sp₃ (by
                first | exact hc₃ | exact ⟨hc₃.chars_from, hc₃.col_eq, hc₃.end_eq,
                  hc₃.input_prefix, hc₃.indent_cols_nonneg⟩) hok
              exact ⟨sp', hc', hi.free_append h0 ((SBlankRun.of_break hbr).append_free hf')⟩
          · have h := Except.ok.inj hok; subst h
            exact ⟨sp₂, hc₂, hi.free_append h0 (nil (Nat.le_refl _))⟩
        · have h := Except.ok.inj hok; subst h
          exact ⟨sp₂, hc₂, hi.free_append h0 (nil (Nat.le_refl _))⟩

/-- The preprocess at the scanner's own fuel. -/
lemma skipToContent_forbiddenFree {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hok : skipToContent sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' :=
  skipToContentLoop_forbiddenFree sc sp _ s' hcorr hok

/-- The rest of a directive's line stops before its break. -/
lemma skipToEndOfLineLoop_inline (sc : ScannerState) (sp : SurfPos) (fuel : Nat)
    (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (skipToEndOfLineLoop sc fuel) sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp with
  | zero => simp [skipToEndOfLineLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold skipToEndOfLineLoop; split
    · rename_i c hpeek; split
      · exact ⟨sp, hcorr, SInline.refl sp⟩
      · rename_i hstop
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek hstop
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

lemma collectDirectiveNameLoop_inline (sc : ScannerState) (sp : SurfPos)
    (name : String) (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectDirectiveNameLoop sc name fuel).2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp name with
  | zero => simp [collectDirectiveNameLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectDirectiveNameLoop; split
    · rename_i c hpeek; split
      · rename_i hcond
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by intro h; simp [h] at hcond)
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

lemma collectVersionMajorLoop_inline (sc : ScannerState) (sp : SurfPos)
    (major : String) (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectVersionMajorLoop sc major fuel).2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp major with
  | zero => simp [collectVersionMajorLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectVersionMajorLoop; split
    · rename_i hpeek
      obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by decide)
      exact ⟨sp₁, hc₁, hi₁⟩
    · rename_i c hpeek; split
      · rename_i hcond
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (not_break_of_test hcond (by decide) (by decide))
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

lemma collectVersionMinorLoop_inline (sc : ScannerState) (sp : SurfPos)
    (minor : String) (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectVersionMinorLoop sc minor fuel).2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp minor with
  | zero => simp [collectVersionMinorLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectVersionMinorLoop; split
    · rename_i c hpeek; split
      · rename_i hcond
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (not_break_of_test hcond (by decide) (by decide))
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

lemma collectTagHandleDirectiveLoop_inline (sc : ScannerState) (sp : SurfPos)
    (handle : String) (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectTagHandleDirectiveLoop sc handle fuel).2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp handle with
  | zero => simp [collectTagHandleDirectiveLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectTagHandleDirectiveLoop; split
    · rename_i c hpeek; split
      · rename_i hcond
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (not_break_of_test (P := fun c => isWordCharBool c || c == '!') hcond (by decide) (by decide))
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

lemma collectTagPrefixLoop_inline (sc : ScannerState) (sp : SurfPos)
    (pfx : String) (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectTagPrefixLoop sc pfx fuel).2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp pfx with
  | zero => simp [collectTagPrefixLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectTagPrefixLoop; split
    · rename_i c hpeek; split
      · rename_i hcond
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (not_break_of_test hcond (by decide) (by decide))
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

/-- A `%YAML` directive's version stays on the directive's line. -/
lemma scanYamlDirective_inline (sc : ScannerState)
    (s_after_ws : ScannerState) (sp_ws : SurfPos)
    (hcorr_ws : ScannerSurfCorr s_after_ws sp_ws)
    (startPos : YamlPos) (s' : ScannerState)
    (hok : scanYamlDirective sc s_after_ws startPos = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp_ws sp' := by
  unfold scanYamlDirective at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · exact absurd hok (by simp)
  · obtain ⟨sp₁, hc₁, hi₁⟩ := collectVersionMajorLoop_inline s_after_ws sp_ws "" _ hcorr_ws
    obtain ⟨sp₂, hc₂, hi₂⟩ := collectVersionMinorLoop_inline _ sp₁ "" _ hc₁
    obtain ⟨sp₃, hw, hc₃⟩ := skipWhitespace_corr _ sp₂ hc₂
    have hi := (hi₁.trans hi₂).trans (SInline.of_whites hw)
    split at hok
    · split at hok
      · exact absurd hok (by simp)
      · split at hok
        · exact absurd hok (by simp)
        · have h := Except.ok.inj hok; subst h
          exact ⟨sp₃, ⟨hc₃.chars_from, hc₃.col_eq, hc₃.end_eq, hc₃.input_prefix,
            hc₃.indent_cols_nonneg⟩, hi⟩
    · split at hok
      · exact absurd hok (by simp)
      · split at hok
        · exact absurd hok (by simp)
        · have h := Except.ok.inj hok; subst h
          exact ⟨sp₃, ⟨hc₃.chars_from, hc₃.col_eq, hc₃.end_eq, hc₃.input_prefix,
            hc₃.indent_cols_nonneg⟩, hi⟩
    · split at hok
      · exact absurd hok (by simp)
      · have h := Except.ok.inj hok; subst h
        exact ⟨sp₃, ⟨hc₃.chars_from, hc₃.col_eq, hc₃.end_eq, hc₃.input_prefix,
          hc₃.indent_cols_nonneg⟩, hi⟩

/-- A `%TAG` directive's handle and prefix stay on the directive's line. -/
lemma scanTagDirective_inline (sc : ScannerState)
    (s_after_ws : ScannerState) (sp_ws : SurfPos)
    (hcorr_ws : ScannerSurfCorr s_after_ws sp_ws)
    (startPos : YamlPos) (s' : ScannerState)
    (hok : scanTagDirective sc s_after_ws startPos = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp_ws sp' := by
  unfold scanTagDirective at hok
  simp only [bind, Except.bind] at hok
  obtain ⟨sp₁, hc₁, hi₁⟩ := collectTagHandleDirectiveLoop_inline s_after_ws sp_ws "" _ hcorr_ws
  obtain ⟨sp₂, hw₂, hc₂⟩ := skipWhitespace_corr _ sp₁ hc₁
  obtain ⟨sp₃, hc₃, hi₃⟩ := collectTagPrefixLoop_inline _ sp₂ "" _ hc₂
  obtain ⟨sp₄, hw₄, hc₄⟩ := skipWhitespace_corr _ sp₃ hc₃
  have hi := ((hi₁.trans (SInline.of_whites hw₂)).trans hi₃).trans (SInline.of_whites hw₄)
  repeat (any_goals (split at hok))
  all_goals first
    | contradiction
    | (have h := Except.ok.inj hok
       subst h
       exact ⟨sp₄, ⟨hc₄.chars_from, hc₄.col_eq, hc₄.end_eq, hc₄.input_prefix,
         hc₄.indent_cols_nonneg⟩, hi⟩)
    | simp at hok

/-- **The directive line's half of the scanner-side `[206]` fact**, read at its `%`: the span
    `scanDirective` consumes stays on the directive's line, which a `%` opens. -/
lemma scanDirective_forbiddenFree {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some '%')
    (hok : scanDirective sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  have h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩ := by
    obtain ⟨rest, rfl⟩ := peek_some_sp hcorr hpeek
    exact fun _ => not_sCForbidden_of_head rfl (by decide) (by decide)
  unfold scanDirective at hok
  split at hok
  · exact absurd hok (by simp)
  · dsimp only [] at hok
    obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by decide)
    obtain ⟨sp₂, hc₂, hi₂⟩ := collectDirectiveNameLoop_inline sc.advance sp₁ "" _ hc₁
    obtain ⟨sp₃, hw, hc₃⟩ := skipWhitespace_corr _ sp₂ hc₂
    have hi := (hi₁.trans hi₂).trans (SInline.of_whites hw)
    split at hok
    · split at hok
      · rename_i s_yaml h_yaml
        have h_eq := Except.ok.inj hok; subst h_eq
        obtain ⟨sp₄, hc₄, hi₄⟩ := scanYamlDirective_inline sc _ sp₃ hc₃ _ s_yaml h_yaml
        obtain ⟨sp', hc', hi'⟩ := skipToEndOfLineLoop_inline s_yaml sp₄ _ hc₄
        exact ⟨sp', hc', ((hi.trans hi₄).trans hi').free_append h0 (nil (Nat.le_refl _))⟩
      · simp at hok
    · split at hok
      · split at hok
        · rename_i s_tag h_tag
          have h_eq := Except.ok.inj hok; subst h_eq
          obtain ⟨sp₄, hc₄, hi₄⟩ := scanTagDirective_inline sc _ sp₃ hc₃ _ s_tag h_tag
          obtain ⟨sp', hc', hi'⟩ := skipToEndOfLineLoop_inline s_tag sp₄ _ hc₄
          exact ⟨sp', hc', ((hi.trans hi₄).trans hi').free_append h0 (nil (Nat.le_refl _))⟩
        · simp at hok
      · have h := Except.ok.inj hok; subst h
        obtain ⟨sp', hc', hi'⟩ := skipToEndOfLineLoop_inline _ sp₃ _ hc₃
        exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
          hc'.indent_cols_nonneg⟩, (hi.trans hi').free_append h0 (nil (Nat.le_refl _))⟩

end L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree
