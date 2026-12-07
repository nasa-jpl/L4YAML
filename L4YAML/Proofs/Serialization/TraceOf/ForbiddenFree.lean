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

end L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree
