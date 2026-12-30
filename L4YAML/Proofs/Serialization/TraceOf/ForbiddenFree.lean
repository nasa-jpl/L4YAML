/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.Production.Acceptance.Plain
public import L4YAML.Proofs.Scanner.ScanStrictCoupling
public import L4YAML.Proofs.Production.ScannerPlainScalarValid
public import L4YAML.Proofs.Production.StructureProduction
public import L4YAML.Proofs.Coupling.TabIndentBridge

/-!
# `[206] c-forbidden`-free spans (item 574)

`SForbiddenFree`, the premise item 572 priced for
`[207] l-bare-document`, and its algebra: empty spans, shorter spans, a span's tail, two spans joined, a span
that crosses no break, and the reading of `[206]` as `Grammar.isCForbiddenPrefix`.  No grammar
statement uses the predicate yet.

Capstone: 7.7 (`parse_iff_grammar`, `verdict_of_trace`), through item 572's NEXT.
-/

@[expose] public section

namespace L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree

open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates L4YAML.Proofs.Acceptance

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
          · split at hok
            · split at hok
              · have h := Except.ok.inj hok; subst h; exact stay
              · contradiction
            · rename_i folded s_fold heq
              split at hok
              · have h := Except.ok.inj hok; subst h; exact stay
              · split at hok
                · cases hok
                dsimp only [] at hok
                generalize h_loop : collectPlainScalarLoop s_fold (content ++ folded) "" fuel' inFlow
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
  obtain ⟨consumed, rest', hch, -, hhex, hc, -⟩ := parseHexEscape_prod sc.advance rest _ n ha hok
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
          hc'.indent_cols_nonneg, hc'.line_col⟩, hi₁.trans hi'⟩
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
          h.1.indent_cols_nonneg, h.1.line_col⟩, h.2⟩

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

/-- The preprocess's span as a prefix (item 638): whatever is free behind the landing is free
    from the start.  The joint needs no premise: a round that ends behind a break lands at
    column 0, and one that reads nothing lands where it started. -/
lemma skipToContentLoop_forbiddenFree_append (sc : ScannerState) (sp : SurfPos) (fuel : Nat)
    (s' : ScannerState) (hcorr : ScannerSurfCorr sc sp)
    (hok : skipToContentLoop sc fuel = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ ∀ sp'', SForbiddenFree sp' sp'' → SForbiddenFree sp sp'' := by
  induction fuel generalizing sc sp with
  | zero =>
    simp [skipToContentLoop] at hok; subst hok
    exact ⟨sp, hcorr, fun _ h => h⟩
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
        exact ⟨sp, hc₂, fun _ h => h⟩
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
                  hc₃.input_prefix, hc₃.indent_cols_nonneg, hc₃.line_col⟩) hok
              exact ⟨sp', hc', fun sp'' h =>
                hi.free_append h0 ((SBlankRun.of_break hbr).append_free (hf' sp'' h))⟩
          · have h := Except.ok.inj hok; subst h
            exact ⟨sp₂, hc₂, fun _ h => hi.free_append h0 h⟩
        · have h := Except.ok.inj hok; subst h
          exact ⟨sp₂, hc₂, fun _ h => hi.free_append h0 h⟩

/-- **The preprocess's half of the scanner-side `[206]` fact.**  The span `skipToContentLoop`
    consumes holds no `[206]` line start, from any state and with any fuel: a round that starts
    on a `[206]` line start reads nothing, since `-` and `.` are neither white space, a `#` nor
    a break. -/
lemma skipToContentLoop_forbiddenFree (sc : ScannerState) (sp : SurfPos) (fuel : Nat)
    (s' : ScannerState) (hcorr : ScannerSurfCorr sc sp)
    (hok : skipToContentLoop sc fuel = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  obtain ⟨sp', hc', hf'⟩ := skipToContentLoop_forbiddenFree_append sc sp fuel s' hcorr hok
  exact ⟨sp', hc', hf' sp' (nil (Nat.le_refl _))⟩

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
            hc₃.indent_cols_nonneg, hc₃.line_col⟩, hi⟩
    · split at hok
      · exact absurd hok (by simp)
      · split at hok
        · exact absurd hok (by simp)
        · have h := Except.ok.inj hok; subst h
          exact ⟨sp₃, ⟨hc₃.chars_from, hc₃.col_eq, hc₃.end_eq, hc₃.input_prefix,
            hc₃.indent_cols_nonneg, hc₃.line_col⟩, hi⟩
    · split at hok
      · exact absurd hok (by simp)
      · have h := Except.ok.inj hok; subst h
        exact ⟨sp₃, ⟨hc₃.chars_from, hc₃.col_eq, hc₃.end_eq, hc₃.input_prefix,
          hc₃.indent_cols_nonneg, hc₃.line_col⟩, hi⟩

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
         hc₄.indent_cols_nonneg, hc₄.line_col⟩, hi⟩)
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
          hc'.indent_cols_nonneg, hc'.line_col⟩, (hi.trans hi').free_append h0 (nil (Nat.le_refl _))⟩

/-! ## The whole step (item 638)

Every arm of `scanNextToken` behind the preprocess: the one-character indicators, anchors,
aliases and tags stay on their line; the scalars and the directive are the walks above.  A step
that is not a document marker's own consumes a `[206]`-free span. -/

open L4YAML.Proofs.StructureCoupling L4YAML.Proofs.ScanStrictCoupling
  L4YAML.Proofs.FlowAdjacency L4YAML.Proofs.BlockScalarFlowGuard

/-- One character that is not a break, read off the surface position. -/
lemma SInline.of_advance_at {st : ScannerState} {sp : SurfPos} {c : Char} {rest : List Char}
    (hcorr : ScannerSurfCorr st sp) (hs : sp.chars = c :: rest)
    (hlb : ¬ isLineBreakBool c = true) :
    ∃ sp₁, ScannerSurfCorr st.advance sp₁ ∧ SInline sp sp₁ := by
  have hmore : st.offset < st.inputEnd := by
    by_cases h : st.offset < st.inputEnd
    · exact h
    · rw [eof_corr st sp hcorr h] at hs; cases hs
  obtain ⟨c', rest', hc, hpeek⟩ := peek_corr st sp hcorr hmore
  rw [hs] at hc
  obtain rfl := (List.cons.inj hc).1
  exact SInline.of_advance hcorr hpeek hlb

/-- An inline step from a position that is not `[206]` consumes a free span. -/
lemma free_of_inline {s' : ScannerState} {sp : SurfPos}
    (h : ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp sp')
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩) :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  obtain ⟨sp', hc, hi⟩ := h
  exact ⟨sp', hc, hi.free_append h0 (nil (Nat.le_refl _))⟩

lemma unwindIndentsLoop_corr_same (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp) (col : Int) (fuel : Nat) :
    ScannerSurfCorr (unwindIndentsLoop sc col fuel) sp := by
  induction fuel generalizing sc with
  | zero => simp [unwindIndentsLoop]; exact hcorr
  | succ fuel' ih =>
    unfold unwindIndentsLoop; split
    · have hcorr_emit := corr_of_emit .blockEnd hcorr
      exact ih { (sc.emit .blockEnd) with indents := _, pendingKeys := _ }
        ⟨hcorr_emit.chars_from, hcorr_emit.col_eq, hcorr_emit.end_eq, hcorr_emit.input_prefix,
         fun i hi h0 => by
           simp only [ScannerState.emit] at hi ⊢
           rw [Array.getElem_pop]
           exact hcorr.indent_cols_nonneg i (by simp [Array.size_pop] at hi; omega) h0, hcorr_emit.line_col⟩
    · exact hcorr

lemma unwindIndents_corr_same (sc : ScannerState) (sp : SurfPos)
    (hcorr : ScannerSurfCorr sc sp) (col : Int) :
    ScannerSurfCorr (unwindIndents sc col) sp := by
  unfold unwindIndents
  exact unwindIndentsLoop_corr_same sc sp hcorr col _

/-! ### The one-character indicators -/

lemma scanFlowSequenceStart_inline {sc : ScannerState} {sp : SurfPos} {c : Char}
    {rest : List Char} (hcorr : ScannerSurfCorr sc sp) (hs : sp.chars = c :: rest)
    (hlb : ¬ isLineBreakBool c = true) :
    ∃ sp', ScannerSurfCorr (scanFlowSequenceStart sc) sp' ∧ SInline sp sp' := by
  unfold scanFlowSequenceStart
  obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at
    (st := { sc with simpleKey := { possible := false } }.emit .flowSequenceStart)
    ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix, hcorr.indent_cols_nonneg, hcorr.line_col⟩
    hs hlb
  exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
    hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩

lemma scanFlowSequenceEnd_inline {sc : ScannerState} {sp : SurfPos} {c : Char}
    {rest : List Char} (hcorr : ScannerSurfCorr sc sp) (hs : sp.chars = c :: rest)
    (hlb : ¬ isLineBreakBool c = true) :
    ∃ sp', ScannerSurfCorr (scanFlowSequenceEnd sc) sp' ∧ SInline sp sp' := by
  unfold scanFlowSequenceEnd
  obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at (st := sc.emit .flowSequenceEnd)
    ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix, hcorr.indent_cols_nonneg, hcorr.line_col⟩
    hs hlb
  exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
    hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩

lemma scanFlowMappingStart_inline {sc : ScannerState} {sp : SurfPos} {c : Char}
    {rest : List Char} (hcorr : ScannerSurfCorr sc sp) (hs : sp.chars = c :: rest)
    (hlb : ¬ isLineBreakBool c = true) :
    ∃ sp', ScannerSurfCorr (scanFlowMappingStart sc) sp' ∧ SInline sp sp' := by
  unfold scanFlowMappingStart
  obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at
    (st := { sc with simpleKey := { possible := false } }.emit .flowMappingStart)
    ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix, hcorr.indent_cols_nonneg, hcorr.line_col⟩
    hs hlb
  exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
    hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩

lemma scanFlowMappingEnd_inline {sc : ScannerState} {sp : SurfPos} {c : Char}
    {rest : List Char} (hcorr : ScannerSurfCorr sc sp) (hs : sp.chars = c :: rest)
    (hlb : ¬ isLineBreakBool c = true) :
    ∃ sp', ScannerSurfCorr (scanFlowMappingEnd sc) sp' ∧ SInline sp sp' := by
  unfold scanFlowMappingEnd
  obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at (st := sc.emit .flowMappingEnd)
    ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix, hcorr.indent_cols_nonneg, hcorr.line_col⟩
    hs hlb
  exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
    hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩

lemma scanFlowEntry_inline {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    {rest : List Char} (hcorr : ScannerSurfCorr sc sp) (hs : sp.chars = c :: rest)
    (hlb : ¬ isLineBreakBool c = true) (hok : scanFlowEntry sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp sp' := by
  obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at (st := sc.emit .flowEntry)
    ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix, hcorr.indent_cols_nonneg, hcorr.line_col⟩
    hs hlb
  unfold scanFlowEntry at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · split at hok
    · exact absurd hok (by simp)
    · have h := Except.ok.inj hok; subst h
      exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
        hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩
  · have h := Except.ok.inj hok; subst h
    exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
      hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩

lemma scanBlockEntry_inline {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    {rest : List Char} (hcorr : ScannerSurfCorr sc sp) (hs : sp.chars = c :: rest)
    (hlb : ¬ isLineBreakBool c = true) (hok : scanBlockEntry sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp sp' := by
  unfold scanBlockEntry at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · split at hok
    · exact absurd hok (by simp)
    · split at hok
      · exact absurd hok (by simp)
      · split at hok
        · exact absurd hok (by simp)
        have h := Except.ok.inj hok; subst h
        have hcorr_ind := pushSequenceIndent_corr sc sp hcorr (sc.col : Int) (Int.natCast_nonneg _)
        obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at
          (st := (pushSequenceIndent sc (sc.col : Int)).emit .blockEntry)
          ⟨hcorr_ind.chars_from, hcorr_ind.col_eq, hcorr_ind.end_eq, hcorr_ind.input_prefix,
            hcorr_ind.indent_cols_nonneg, hcorr_ind.line_col⟩ hs hlb
        exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
          hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩
  · have h := Except.ok.inj hok; subst h
    obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at (st := sc.emit .blockEntry)
      ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix,
        hcorr.indent_cols_nonneg, hcorr.line_col⟩ hs hlb
    exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
      hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩

lemma scanKey_inline {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    {rest : List Char} (hcorr : ScannerSurfCorr sc sp) (hs : sp.chars = c :: rest)
    (hlb : ¬ isLineBreakBool c = true) (hok : scanKey sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp sp' := by
  unfold scanKey at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · split at hok
    · exact absurd hok (by simp)
    have hcorr_ind := pushMappingIndent_corr sc sp hcorr (sc.col : Int) (Int.natCast_nonneg _)
    obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at
      (st := (pushMappingIndent sc (sc.col : Int)).emit .key)
      ⟨hcorr_ind.chars_from, hcorr_ind.col_eq, hcorr_ind.end_eq, hcorr_ind.input_prefix,
        hcorr_ind.indent_cols_nonneg, hcorr_ind.line_col⟩ hs hlb
    split at hok
    · split at hok
      · exact absurd hok (by simp)
      · have h := Except.ok.inj hok; subst h
        exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
          hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩
    · have h := Except.ok.inj hok; subst h
      exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
        hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩
  · obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at (st := sc.emit .key)
      ⟨hcorr.chars_from, hcorr.col_eq, hcorr.end_eq, hcorr.input_prefix,
        hcorr.indent_cols_nonneg, hcorr.line_col⟩ hs hlb
    split at hok
    · split at hok
      · exact absurd hok (by simp)
      · have h := Except.ok.inj hok; subst h
        exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
          hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩
    · have h := Except.ok.inj hok; subst h
      exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
        hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩

lemma scanValue_inline {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    {rest : List Char} (hcorr : ScannerSurfCorr sc sp) (hs : sp.chars = c :: rest)
    (hlb : ¬ isLineBreakBool c = true) (hok : scanValue sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp sp' := by
  unfold scanValue at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · exact absurd hok (by simp)
  split at hok
  · exact absurd hok (by simp)
  split at hok
  · exact absurd hok (by simp)
  have h := Except.ok.inj hok; subst h
  have hcorr_ck := scanValueClearKey_corr sc sp hcorr
  have hcorr_prep := scanValuePrepare_corr (scanValueClearKey sc) sp hcorr_ck
  obtain ⟨sp', hc', hi⟩ := SInline.of_advance_at
    (st := (scanValuePrepare (scanValueClearKey sc)).emit .value)
    ⟨hcorr_prep.chars_from, hcorr_prep.col_eq, hcorr_prep.end_eq, hcorr_prep.input_prefix,
      hcorr_prep.indent_cols_nonneg, hcorr_prep.line_col⟩ hs hlb
  exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
    hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩

/-! ### Anchors, aliases and tags -/

lemma collectAnchorNameLoop_inline (sc : ScannerState) (sp : SurfPos) (name : String)
    (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectAnchorNameLoop sc name fuel).2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp name with
  | zero => simp [collectAnchorNameLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectAnchorNameLoop; split
    · rename_i c hpeek; split
      · rename_i hcond
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by intro h; simp [h] at hcond)
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

lemma scanAnchorOrAlias_inline {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    {isAnchor : Bool} (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (hlb : ¬ isLineBreakBool c = true) (hok : scanAnchorOrAlias sc isAnchor = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp sp' := by
  unfold scanAnchorOrAlias at hok
  dsimp only [] at hok
  split at hok
  · exact absurd hok (by simp)
  · have h := Except.ok.inj hok; subst h
    obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek hlb
    obtain ⟨sp', hc', hi'⟩ := collectAnchorNameLoop_inline sc.advance sp₁ "" _ hc₁
    exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
      hc'.indent_cols_nonneg, hc'.line_col⟩, hi₁.trans hi'⟩

lemma collectVerbatimTagLoop_inline (sc : ScannerState) (sp : SurfPos) (uri : String)
    (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectVerbatimTagLoop sc uri fuel).2.2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp uri with
  | zero => simp [collectVerbatimTagLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectVerbatimTagLoop; split
    · rename_i hpeek
      exact SInline.of_advance hcorr hpeek (by decide)
    · rename_i c _ hpeek; split
      · rename_i hcond
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek
          (not_break_of_test hcond (by decide) (by decide))
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

lemma collectTagSuffixLoop_inline (sc : ScannerState) (sp : SurfPos) (suffix : String)
    (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectTagSuffixLoop sc suffix fuel).2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp suffix with
  | zero => simp [collectTagSuffixLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectTagSuffixLoop; split
    · rename_i c hpeek; split
      · rename_i hcond
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek
          (not_break_of_test hcond (by decide) (by decide))
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

lemma collectTagHandleLoop_inline (sc : ScannerState) (sp : SurfPos) (chars : String)
    (fuel : Nat) (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (collectTagHandleLoop sc chars fuel).2.2 sp' ∧ SInline sp sp' := by
  induction fuel generalizing sc sp chars with
  | zero => simp [collectTagHandleLoop]; exact ⟨sp, hcorr, SInline.refl sp⟩
  | succ fuel' ih =>
    unfold collectTagHandleLoop; split
    · rename_i hpeek
      exact SInline.of_advance hcorr hpeek (by decide)
    · rename_i c _ hpeek; split
      · rename_i hcond
        obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek
          (not_break_of_test hcond (by decide) (by decide))
        obtain ⟨sp', hc', hi'⟩ := ih sc.advance sp₁ _ hc₁
        exact ⟨sp', hc', hi₁.trans hi'⟩
      · exact ⟨sp, hcorr, SInline.refl sp⟩
    · exact ⟨sp, hcorr, SInline.refl sp⟩

lemma scanVerbatimTag_inline {sc s' : ScannerState} {sp : SurfPos} {startPos : YamlPos}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some '<')
    (hok : scanVerbatimTag sc startPos = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp sp' := by
  unfold scanVerbatimTag at hok
  dsimp only [] at hok
  split at hok
  · exact absurd hok (by simp)
  · split at hok
    · exact absurd hok (by simp)
    · have h := Except.ok.inj hok; subst h
      obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by decide)
      obtain ⟨sp', hc', hi'⟩ := collectVerbatimTagLoop_inline sc.advance sp₁ "" _ hc₁
      exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
        hc'.indent_cols_nonneg, hc'.line_col⟩, hi₁.trans hi'⟩

lemma scanSecondaryTag_inline {sc : ScannerState} {sp : SurfPos} {startPos : YamlPos}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some '!') :
    ∃ sp', ScannerSurfCorr (scanSecondaryTag sc startPos) sp' ∧ SInline sp sp' := by
  unfold scanSecondaryTag
  obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by decide)
  obtain ⟨sp', hc', hi'⟩ := collectTagSuffixLoop_inline sc.advance sp₁ "" _ hc₁
  exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
    hc'.indent_cols_nonneg, hc'.line_col⟩, hi₁.trans hi'⟩

lemma scanNamedTag_inline {sc : ScannerState} {sp : SurfPos} {startPos : YamlPos}
    {inputEnd : Nat} (hcorr : ScannerSurfCorr sc sp) :
    ∃ sp', ScannerSurfCorr (scanNamedTag sc startPos inputEnd) sp' ∧ SInline sp sp' := by
  unfold scanNamedTag; dsimp only []
  obtain ⟨sp₁, hc₁, hi₁⟩ := collectTagHandleLoop_inline sc sp "" _ hcorr
  split
  · obtain ⟨sp', hc', hi'⟩ := collectTagSuffixLoop_inline _ sp₁ "" _ hc₁
    exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
      hc'.indent_cols_nonneg, hc'.line_col⟩, hi₁.trans hi'⟩
  · obtain ⟨sp', hc', hi'⟩ := collectTagSuffixLoop_inline _ sp₁ _ _ hc₁
    exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
      hc'.indent_cols_nonneg, hc'.line_col⟩, hi₁.trans hi'⟩

lemma scanTag_inline {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some '!')
    (hok : scanTag sc = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SInline sp sp' := by
  unfold scanTag at hok; dsimp only [] at hok
  obtain ⟨sp₁, hc₁, hi₁⟩ := SInline.of_advance hcorr hpeek (by decide)
  split at hok
  · rename_i hp
    simp only [bind, Except.bind] at hok
    generalize hv : scanVerbatimTag sc.advance sc.currentPos = result at hok
    cases result with
    | error e => simp at hok
    | ok s_verb =>
      dsimp only [] at hok
      have h := Except.ok.inj hok; subst h
      obtain ⟨sp', hc', hi'⟩ := scanVerbatimTag_inline hc₁ hp hv
      exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
        hc'.indent_cols_nonneg, hc'.line_col⟩, hi₁.trans hi'⟩
  · rename_i hp
    have h := Except.ok.inj hok; subst h
    obtain ⟨sp', hc', hi'⟩ := scanSecondaryTag_inline (startPos := sc.currentPos) hc₁ hp
    exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
      hc'.indent_cols_nonneg, hc'.line_col⟩, hi₁.trans hi'⟩
  · have h := Except.ok.inj hok; subst h
    obtain ⟨sp', hc', hi'⟩ :=
      scanNamedTag_inline (startPos := sc.currentPos) (inputEnd := sc.inputEnd) hc₁
    exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
      hc'.indent_cols_nonneg, hc'.line_col⟩, hi₁.trans hi'⟩

/-! ### The dispatchers -/

/-- A structural dispatch that passes leaves the position off `[206]`. -/
lemma dispatchStructural_none_not_boundary {s : ScannerState} {c : Char}
    (h : scanNextToken_dispatchStructural s c = .ok none) (h0 : s.col = 0) :
    atDocumentBoundary s = false := by
  cases hb : atDocumentBoundary s with
  | false => rfl
  | true =>
    rcases dispatchStructural_of_boundary h0 hb h with ⟨_, h⟩ | ⟨_, _, _, h⟩ <;> cases h

/-- A structural dispatch that emits is a document marker's own step, or the directive's, whose
    span is free. -/
lemma dispatchStructural_forbiddenFree {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (hok : scanNextToken_dispatchStructural sc c = .ok (some s')) :
    (sc.col = 0 ∧ atDocumentBoundary sc = true) ∨
      ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  by_cases hb : sc.col = 0 ∧ atDocumentBoundary sc = true
  · exact Or.inl hb
  · right
    unfold scanNextToken_dispatchStructural at hok
    simp only [bind, Except.bind, pure, Except.pure] at hok
    split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · split at hok
        · rename_i hcnd
          exact absurd (by simp [atDocumentBoundary] at hcnd ⊢; simp [hcnd]) hb
        · split at hok
          · rename_i hcnd
            exact absurd (by simp [atDocumentBoundary] at hcnd ⊢; simp [hcnd]) hb
          · split at hok
            · rename_i hcnd
              split at hok
              · simp at hok
              · rename_i s_dir h_dir
                have h := Except.ok.inj hok; injection h with h; subst h
                have hc : c = '%' := by simp at hcnd; exact hcnd.1
                exact scanDirective_forbiddenFree hcorr (hc ▸ hpeek) h_dir
            · simp at hok

/-- The flow indicators `[ ] { } ,`. -/
lemma dispatchFlowIndicators_forbiddenFree {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩)
    (hok : scanNextToken_dispatchFlowIndicators sc c = .ok (some s')) :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  obtain ⟨rest, hsp⟩ := peek_some_sp hcorr hpeek
  have hs : sp.chars = c :: rest := by rw [hsp]
  unfold scanNextToken_dispatchFlowIndicators at hok
  replace hok := peel_flowAdj hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i hcnd
    have hc : c = '[' := by simpa using hcnd
    have h := Except.ok.inj hok; injection h with h; subst h
    exact free_of_inline (scanFlowSequenceStart_inline hcorr hs (by rw [hc]; decide)) h0
  · split at hok
    · rename_i hcnd
      have hc : c = ']' := by simpa using hcnd
      split at hok
      · simp at hok
      · split at hok
        · simp at hok
        · split at hok
          · simp at hok
          · have h := Except.ok.inj hok; injection h with h; subst h
            exact free_of_inline (scanFlowSequenceEnd_inline hcorr hs (by rw [hc]; decide)) h0
    · split at hok
      · rename_i hcnd
        have hc : c = '{' := by simpa using hcnd
        have h := Except.ok.inj hok; injection h with h; subst h
        exact free_of_inline (scanFlowMappingStart_inline hcorr hs (by rw [hc]; decide)) h0
      · split at hok
        · rename_i hcnd
          have hc : c = '}' := by simpa using hcnd
          split at hok
          · simp at hok
          · split at hok
            · simp at hok
            · split at hok
              · simp at hok
              · have h := Except.ok.inj hok; injection h with h; subst h
                exact free_of_inline
                  (scanFlowMappingEnd_inline hcorr hs (by rw [hc]; decide)) h0
        · split at hok
          · rename_i hcnd
            have hc : c = ',' := by simpa using hcnd
            split at hok
            · simp at hok
            · split at hok
              · simp at hok
              · have h := Except.ok.inj hok; injection h with h; subst h
                exact free_of_inline
                  (scanFlowEntry_inline hcorr hs (by rw [hc]; decide) ‹_›) h0
          · simp at hok

/-- The block indicators `- ? :`. -/
lemma dispatchBlockIndicators_forbiddenFree {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩)
    (hok : scanNextToken_dispatchBlockIndicators sc c = .ok (some s')) :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  obtain ⟨rest, hsp⟩ := peek_some_sp hcorr hpeek
  have hs : sp.chars = c :: rest := by rw [hsp]
  unfold scanNextToken_dispatchBlockIndicators at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i hcnd
    have hc : c = '-' := by simp at hcnd; exact hcnd.1.1
    split at hok
    · simp at hok
    · have h := Except.ok.inj hok; injection h with h; subst h
      exact free_of_inline (scanBlockEntry_inline hcorr hs (by rw [hc]; decide) ‹_›) h0
  · split at hok
    · rename_i hcnd
      have hc : c = '?' := by simp at hcnd; exact hcnd.1.1.1
      split at hok
      · simp at hok
      · have h := Except.ok.inj hok; injection h with h; subst h
        exact free_of_inline (scanKey_inline hcorr hs (by rw [hc]; decide) ‹_›) h0
    · split at hok
      · rename_i hcnd
        have hc : c = ':' := by simp at hcnd; exact hcnd.1
        split at hok
        · simp at hok
        · have h := Except.ok.inj hok; injection h with h; subst h
          exact free_of_inline (scanValue_inline hcorr hs (by rw [hc]; decide) ‹_›) h0
      · simp at hok

/-- The content arms: anchor, alias, tag, block scalar, quoted and plain scalars. -/
lemma dispatchContent_forbiddenFree {sc s' : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hpeek : sc.peek? = some c)
    (h0 : sp.col = 0 → ¬ SCForbidden ⟨sp.chars, 0⟩)
    (hok : scanNextToken_dispatchContent sc c = .ok s') :
    ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i hcnd
    have hc : c = '&' := by simpa using hcnd
    split at hok
    · simp at hok
    generalize h_anch : scanAnchorOrAlias sc true = result at hok
    cases result with
    | error e => simp at hok
    | ok s_a =>
      have h := Except.ok.inj hok; subst h
      obtain ⟨sp', hc', hi⟩ := scanAnchorOrAlias_inline hcorr hpeek (by rw [hc]; decide) h_anch
      exact free_of_inline ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
        hc'.indent_cols_nonneg, hc'.line_col⟩, hi⟩ h0
  · split at hok
    · rename_i hcnd
      have hc : c = '*' := by simpa using hcnd
      split at hok
      · simp at hok
      split at hok
      · simp at hok
      · exact free_of_inline
          (scanAnchorOrAlias_inline hcorr hpeek (by rw [hc]; decide) (aliasArm_scan_ok hok)) h0
    · split at hok
      · rename_i hcnd
        have hc : c = '!' := by simpa using hcnd
        split at hok
        · simp at hok
        generalize h_tag : scanTag sc = result at hok
        cases result with
        | error e => simp at hok
        | ok s_t =>
          have h := Except.ok.inj hok; subst h
          exact free_of_inline (scanTag_inline hcorr (hc ▸ hpeek) h_tag) h0
      · split at hok
        · rename_i hcnd
          have hc : c = '|' ∨ c = '>' := by simpa using hcnd
          exact scanBlockScalar_forbiddenFree hcorr
            (by rcases hc with rfl | rfl <;> simp [hpeek]) (peel_blockScalarGuard hok)
        · split at hok
          · rename_i hcnd
            have hc : c = '"' := by simpa using hcnd
            split at hok
            · simp at hok
            · have h := Except.ok.inj hok; subst h
              obtain ⟨sp', hc', hf'⟩ := scanDoubleQuoted_forbiddenFree hcorr (hc ▸ hpeek) ‹_›
              split
              · exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
                  hc'.indent_cols_nonneg, hc'.line_col⟩, hf'⟩
              · exact ⟨sp', hc', hf'⟩
          · split at hok
            · rename_i hcnd
              have hc : c = '\'' := by simpa using hcnd
              split at hok
              · simp at hok
              · have h := Except.ok.inj hok; subst h
                obtain ⟨sp', hc', hf'⟩ := scanSingleQuoted_forbiddenFree hcorr (hc ▸ hpeek) ‹_›
                split
                · exact ⟨sp', ⟨hc'.chars_from, hc'.col_eq, hc'.end_eq, hc'.input_prefix,
                    hc'.indent_cols_nonneg, hc'.line_col⟩, hf'⟩
                · exact ⟨sp', hc', hf'⟩
            · split at hok
              · exact scanPlainScalar_forbiddenFree hcorr hok
              · simp at hok

/-! ### The preprocess and the step -/

/-- The whole preprocess as a prefix: the comment / blank-line walk, then bookkeeping that moves
    no surface datum. -/
lemma scanNextToken_preprocess_forbiddenFree {sc s : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : scanNextToken_preprocess sc = .ok (some (s, c))) :
    ∃ sp₁, ScannerSurfCorr s sp₁ ∧ ∀ sp', SForbiddenFree sp₁ sp' → SForbiddenFree sp sp' := by
  unfold scanNextToken_preprocess at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · simp at hok
  · rename_i s_content h_skip
    obtain ⟨sp1, hcorr1, hf1⟩ := skipToContentLoop_forbiddenFree_append sc sp _ s_content hcorr
      h_skip
    split at hok
    · simp at hok
    · split at hok
      · split at hok
        · simp at hok
        · split at hok
          · simp at hok
          · have h := Except.ok.inj hok; injection h with h
            obtain ⟨h1, h2⟩ := Prod.mk.inj h; subst h1; subst h2
            have hcorr2 := unwindIndents_corr_same s_content sp1 hcorr1 (↑s_content.col)
            have hcorr3 : ScannerSurfCorr
                { (unwindIndents s_content ↑s_content.col) with
                  needIndentCheck := false } sp1 :=
              ⟨hcorr2.chars_from, hcorr2.col_eq, hcorr2.end_eq, hcorr2.input_prefix,
                hcorr2.indent_cols_nonneg, hcorr2.line_col⟩
            exact ⟨sp1, closeStaleExplicitKey_corr _ sp1 (saveSimpleKey_corr _ sp1 hcorr3), hf1⟩
      · split at hok
        · simp at hok
        · split at hok
          · simp at hok
          · have h := Except.ok.inj hok; injection h with h
            obtain ⟨h1, h2⟩ := Prod.mk.inj h; subst h1; subst h2
            exact ⟨sp1, closeStaleExplicitKey_corr _ sp1 (saveSimpleKey_corr _ sp1 hcorr1), hf1⟩

/-- **The scanner-side `[206]` fact for a whole step.**  A `scanNextToken` step that emits reads
    its preprocess, landing on `sp_m` across a free span; then either it is a document marker's
    own step (`---` or `...` at column 0, the structural dispatch), or the whole span it consumes
    holds no `[206]` line start. -/
lemma scanNextToken_forbiddenFree {sc s' : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hok : scanNextToken sc = .ok (some s')) :
    ∃ s_pre c sp_m, scanNextToken_preprocess sc = .ok (some (s_pre, c)) ∧
      ScannerSurfCorr s_pre sp_m ∧ SForbiddenFree sp sp_m ∧
      ((s_pre.col = 0 ∧ atDocumentBoundary s_pre = true ∧
          scanNextToken_dispatchStructural s_pre c = .ok (some s')) ∨
        ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp') := by
  unfold scanNextToken at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · simp at hok
  · split at hok
    · exact absurd (Except.ok.inj hok) nofun
    · rename_i s_pre c_pre h_pre
      obtain ⟨sp_m, hcorr_pre, hf_pre⟩ := scanNextToken_preprocess_forbiddenFree hcorr h_pre
      have hpeek := L4YAML.Proofs.ScannerPlainScalarValid.preprocess_peek _ _ _ h_pre
      refine ⟨s_pre, c_pre, sp_m, h_pre, hcorr_pre, hf_pre sp_m (nil (Nat.le_refl _)), ?_⟩
      have lift : (∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp_m sp') →
          ∃ sp', ScannerSurfCorr s' sp' ∧ SForbiddenFree sp sp' :=
        fun ⟨sp', hc', hf'⟩ => ⟨sp', hc', hf_pre sp' hf'⟩
      split at hok
      · simp at hok
      split at hok
      · simp at hok
      split at hok
      · simp at hok
      · split at hok
        · rename_i s_str h_str
          have h := Except.ok.inj hok; injection h with h; subst h
          rcases dispatchStructural_forbiddenFree hcorr_pre hpeek h_str with hb | hfree
          · exact Or.inl ⟨hb.1, hb.2, h_str⟩
          · exact Or.inr (lift hfree)
        · rename_i h_str
          have h0 : sp_m.col = 0 → ¬ SCForbidden ⟨sp_m.chars, 0⟩ := fun hcol =>
            not_sCForbidden_of_boundary_false hcorr_pre
              (by
                have := dispatchStructural_none_not_boundary h_str
                  (by rw [← hcorr_pre.col_eq]; exact hcol)
                simpa [atDocumentBoundary] using this) hcol
          right; apply lift
          split at hok
          · simp at hok
          · split at hok
            · simp at hok
            split at hok
            · simp at hok
            · have hcorr_ad : ScannerSurfCorr
                  (if s_pre.allowDirectives then
                    { s_pre with allowDirectives := false, documentEverStarted := true }
                  else s_pre) sp_m := by
                split
                · exact ⟨hcorr_pre.chars_from, hcorr_pre.col_eq, hcorr_pre.end_eq,
                    hcorr_pre.input_prefix, hcorr_pre.indent_cols_nonneg, hcorr_pre.line_col⟩
                · exact hcorr_pre
              have hpeek_ad : (if s_pre.allowDirectives then
                    { s_pre with allowDirectives := false, documentEverStarted := true }
                  else s_pre).peek? = some c_pre := by
                split
                · exact hpeek
                · exact hpeek
              split at hok
              · rename_i s_flow h_flow
                have h := Except.ok.inj hok; injection h with h; subst h
                exact dispatchFlowIndicators_forbiddenFree hcorr_ad hpeek_ad h0 h_flow
              · split at hok
                · simp at hok
                · split at hok
                  · rename_i s_blk h_blk
                    have h := Except.ok.inj hok; injection h with h; subst h
                    exact dispatchBlockIndicators_forbiddenFree hcorr_ad hpeek_ad h0 h_blk
                  · split at hok
                    · simp at hok
                    · split at hok
                      · simp at hok
                      · rename_i s_cnt h_cnt
                        have h := Except.ok.inj hok; injection h with h; subst h
                        exact dispatchContent_forbiddenFree hcorr_ad hpeek_ad h0 h_cnt

/-! ## The document base, read off the input (item 645) -/

private lemma getLast?_append_ne' {p q : List Char} (h : q ≠ []) :
    (p ++ q).getLast? = q.getLast? := by
  rw [List.getLast?_append]
  cases hq : q.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 hq) h
  | some x => rfl

/-- No `[206]` line start of the text `l` at a split of length in `[lo, hi)`. -/
def InputFree (l : List Char) (lo hi : Nat) : Prop :=
  ∀ p q, l = p ++ q → lo ≤ p.length → p.length < hi → AtLineStart p → ¬ SCForbidden ⟨q, 0⟩

lemma InputFree.append {l : List Char} {lo mid hi : Nat} (h₁ : InputFree l lo mid)
    (h₂ : InputFree l mid hi) : InputFree l lo hi := by
  intro p q hpq hlo hhi hls
  by_cases h : p.length < mid
  · exact h₁ p q hpq hlo h hls
  · exact h₂ p q hpq (by omega) hhi hls

/-- `b` is the document base of the cursor behind `pre` in the text `l`: the end of the last
    `[206]` line start the cursor has passed, or the text's start when there is none. -/
def DocBaseOf (l pre : List Char) (b : SurfPos) : Prop :=
  (b = ⟨l, 0⟩ ∧ InputFree l 0 pre.length) ∨
  ∃ p q, l = p ++ q ∧ AtLineStart p ∧ SCForbidden ⟨q, 0⟩ ∧ b = ⟨q.drop 3, 3⟩ ∧
    p.length + 3 ≤ pre.length ∧ InputFree l (p.length + 1) pre.length

private lemma split_of_le {l p q p' q' : List Char} (h : l = p ++ q) (h' : l = p' ++ q')
    (hle : p.length ≤ p'.length) : ∃ t, p' = p ++ t ∧ q = t ++ q' := by
  have hpp : p ++ q = p' ++ q' := h ▸ h'
  rcases List.append_eq_append_iff.1 hpp with ⟨a, ha, hb⟩ | ⟨c, hc, hd⟩
  · exact ⟨a, ha, hb⟩
  · have : c = [] := by
      have := congrArg List.length hc; simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst this
    exact ⟨[], by simpa using hc.symm, by simpa using hd.symm⟩

/-- The span from the document base to the cursor is `[206]`-free. -/
lemma DocBaseOf.free {l pre : List Char} {b sp : SurfPos} (h : DocBaseOf l pre b)
    (hl : l = pre ++ sp.chars) : SForbiddenFree b sp := by
  intro p' post hb hlt hls
  have hlen := congrArg List.length hl
  simp only [List.length_append] at hlen
  rcases h with ⟨rfl, hf⟩ | ⟨p, q, hpq, -, hforb, rfl, hle, hf⟩
  · refine hf p' post hb (Nat.zero_le _) (by simp only at hlt; omega) ?_
    rcases hls with ⟨rfl, -⟩ | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  · have h3 : 3 ≤ q.length := by cases hforb <;> simp
    have hlq := congrArg List.length hpq
    simp only [List.length_append] at hlq
    simp only [List.length_drop] at hlt
    have hq : q = q.take 3 ++ (p' ++ post) := by
      simp only at hb; rw [← hb]; exact (List.take_append_drop 3 q).symm
    refine hf (p ++ q.take 3 ++ p') post ?_ ?_ ?_ ?_
    · rw [hpq]; simp only [List.append_assoc]; exact congrArg (p ++ ·) hq
    · simp only [List.length_append, List.length_take]; omega
    · simp only [List.length_append, List.length_take]; omega
    · rcases hls with ⟨-, h0⟩ | ⟨c, hc, hbr⟩
      · exact absurd h0 (by simp)
      · have hne : p' ≠ [] := by rintro rfl; simp at hc
        exact Or.inr (Or.inr ⟨c, by rw [getLast?_append_ne' hne]; exact hc, hbr⟩)

/-- A free span behind the cursor keeps the base: the cursor moves over `m`. -/
lemma DocBaseOf.extend {l pre m : List Char} {b sp sp' : SurfPos} (h : DocBaseOf l pre b)
    (hl : l = pre ++ sp.chars) (hm : sp.chars = m ++ sp'.chars) (hfree : SForbiddenFree sp sp')
    (hcol : AtLineStart pre → sp.col = 0) (hbom : pre = [] → l.head? ≠ some '\uFEFF') :
    DocBaseOf l (pre ++ m) b := by
  have hs : InputFree l pre.length (pre ++ m).length := by
    intro p q hpq hlo hhi hls
    obtain ⟨t, rfl, ht⟩ := split_of_le hl hpq hlo
    refine hfree t q ht ?_ ?_
    · rw [hm]; simp only [List.length_append] at hhi ⊢; omega
    · by_cases ht0 : t = []
      · subst ht0; exact Or.inl ⟨rfl, hcol (by simpa using hls)⟩
      · rcases hls with h | h | ⟨c, hc, hbr⟩
        · simp [ht0] at h
        · exfalso
          by_cases hp : pre = []
          · subst hp; apply hbom rfl; rw [hpq]; simp only [List.nil_append] at h; simp [h]
          · have := congrArg List.length h
            simp only [List.length_append, List.length_singleton] at this
            have := List.length_pos_iff.2 hp; have := List.length_pos_iff.2 ht0; omega
        · exact Or.inr ⟨c, by rw [getLast?_append_ne' ht0] at hc; exact hc, hbr⟩
  rcases h with ⟨rfl, hf⟩ | ⟨p, q, hpq, hls, hforb, rfl, hle, hf⟩
  · exact Or.inl ⟨rfl, hf.append hs⟩
  · exact Or.inr ⟨p, q, hpq, hls, hforb, rfl, by simp only [List.length_append]; omega,
      hf.append hs⟩

/-- A `[206]` line start at the cursor is the next base: the cursor behind its three
    characters stands on it. -/
lemma DocBaseOf.marker {l pre : List Char} {sp : SurfPos} (hl : l = pre ++ sp.chars)
    (hls : AtLineStart pre) (hf : SCForbidden ⟨sp.chars, 0⟩) :
    DocBaseOf l (pre ++ sp.chars.take 3) ⟨sp.chars.drop 3, 3⟩ := by
  have h3 : 3 ≤ sp.chars.length := by
    generalize sp.chars = cs at hf; cases hf <;> simp
  refine Or.inr ⟨pre, sp.chars, hl, hls, hf, rfl, by simp [List.length_take]; omega, ?_⟩
  intro p q hpq hlo hhi hp
  obtain ⟨t, rfl, ht⟩ := split_of_le hl hpq (by omega)
  simp only [List.length_append, List.length_take] at hlo hhi
  have ht0 : t ≠ [] := by rintro rfl; simp only [List.length_nil] at hlo; omega
  have hlast : ∀ c, t.getLast? = some c → c = '-' ∨ c = '.' := by
    intro c hc
    generalize sp.chars = cs at hf ht
    cases hf <;>
    · rcases t with _ | ⟨a, _ | ⟨b', _ | ⟨c', t'⟩⟩⟩
      · exact absurd rfl ht0
      · simp at ht hc; rcases ht with ⟨rfl, -⟩; simp [← hc]
      · simp at ht hc; rcases ht with ⟨rfl, rfl, -⟩; simp [← hc]
      · simp at hhi; omega
  rcases hp with h | h | ⟨c, hc, hbr⟩
  · simp [ht0] at h
  · have hc : t.getLast? = some '\uFEFF' := by
      rw [← getLast?_append_ne' (p := pre) ht0, h]; rfl
    rcases hlast _ hc with h | h <;> exact absurd h (by decide)
  · rw [getLast?_append_ne' ht0] at hc
    rcases hlast c hc with rfl | rfl <;>
      simp [isLineBreakProp, isLineFeedProp, isCarriageReturnProp] at hbr

private lemma split_of_bytes {l p q p' q' : List Char} (h : l = p ++ q) (h' : l = p' ++ q')
    (hle : listByteSize p ≤ listByteSize p') : ∃ t, p' = p ++ t ∧ q = t ++ q' := by
  have hpp : p ++ q = p' ++ q' := h ▸ h'
  rcases List.append_eq_append_iff.1 hpp with ⟨a, ha, hb⟩ | ⟨c, hc, hd⟩
  · exact ⟨a, ha, hb⟩
  · have : c = [] := by
      refine Classical.byContradiction fun hne => ?_
      have := listByteSize_pos_of_ne_nil hne
      rw [hc, listByteSize_append] at hle; omega
    subst this
    exact ⟨[], by simpa using hc.symm, by simpa using hd.symm⟩

/-- **The document base of a scanner state**, read off the input: `b` is the base of the
    cursor, the cursor has left a leading byte-order mark behind, and just behind that mark
    the column is 0 (the one line start `ScannerSurfCorr.line_col` does not give forward). -/
def ScanBase (sc : ScannerState) (sp b : SurfPos) : Prop :=
  ∃ pre, sc.input.toList = pre ++ sp.chars ∧
    (pre = [] → sc.input.toList.head? ≠ some '\uFEFF') ∧
    (pre = ['\uFEFF'] → sc.col = 0) ∧ DocBaseOf sc.input.toList pre b

/-- The span from the base to the cursor is `[206]`-free. -/
lemma ScanBase.free {sc : ScannerState} {sp b : SurfPos} (h : ScanBase sc sp b) :
    SForbiddenFree b sp := by
  obtain ⟨pre, hl, -, -, hdb⟩ := h
  exact hdb.free hl

/-- **The restriction of a free span to a later start** (item 636's R under H2): the later
    start is not itself a `[206]` line start. -/
lemma _root_.L4YAML.Surface.SForbiddenFree.restrict {b m e : SurfPos} {p : List Char} (h : SForbiddenFree b e)
    (hb : b.chars = p ++ m.chars) (h2 : m.col = 0 → ¬ SCForbidden ⟨m.chars, 0⟩) :
    SForbiddenFree m e := by
  intro pre post hsplit hlen hls
  rcases hls with ⟨rfl, h0⟩ | ⟨c, hc, hbr⟩
  · simp only [List.nil_append] at hsplit
    rw [← hsplit]; exact h2 h0
  · have hne : pre ≠ [] := by rintro rfl; simp at hc
    refine h (p ++ pre) post (by rw [hb, hsplit, List.append_assoc]) ?_
      (Or.inr ⟨c, by rw [getLast?_append_ne hne]; exact hc, hbr⟩)
    rw [hb]; simp only [List.length_append] at hlen ⊢; omega

/-- The cursor's text is a suffix of its base's. -/
lemma ScanBase.suffix {sc : ScannerState} {sp b : SurfPos} (h : ScanBase sc sp b) :
    ∃ p, b.chars = p ++ sp.chars := by
  obtain ⟨pre, hl, -, -, hdb⟩ := h
  rcases hdb with ⟨rfl, -⟩ | ⟨p, q, hpq, -, -, rfl, hle, -⟩
  · exact ⟨pre, hl⟩
  · obtain ⟨t, rfl, rfl⟩ := split_of_le hpq hl (by omega)
    simp only [List.length_append] at hle
    exact ⟨t.drop 3, by simp [List.drop_append_of_le_length (show 3 ≤ t.length by omega)]⟩

/-- **The base across a free span**: a later cursor of the same input, reached over a
    `[206]`-free span, has the same base. -/
lemma ScanBase.extend {sc s' : ScannerState} {sp sp' b : SurfPos} {m : List Char}
    (hcorr : ScannerSurfCorr sc sp) (hc' : ScannerSurfCorr s' sp') (hin : s'.input = sc.input)
    (hb : ScanBase sc sp b) (hm : sp.chars = m ++ sp'.chars) (hm0 : m = [] → sp'.col = sp.col)
    (hf : SForbiddenFree sp sp') : ScanBase s' sp' b := by
  obtain ⟨pre, hl, hbom, hbc, hdb⟩ := hb
  have hcol : AtLineStart pre → sp.col = 0 := by
    intro h
    rw [hcorr.col_eq]
    rcases h with h | h | ⟨x, hx, hbr⟩
    · exact (hcorr.line_col pre hl).1 h
    · exact hbc h
    · exact (hcorr.line_col pre hl).2.1 x hx hbr
  have hl' : sc.input.toList = (pre ++ m) ++ sp'.chars := by rw [hl, hm, List.append_assoc]
  refine ⟨pre ++ m, by rw [hin]; exact hl', ?_, ?_, ?_⟩
  · intro h; rw [hin]; exact hbom (List.append_eq_nil_iff.1 h).1
  · intro h
    by_cases hm1 : m = []
    · subst hm1
      rw [← hc'.col_eq, hm0 rfl, hcorr.col_eq]; exact hbc (by simpa using h)
    · exfalso
      by_cases hp : pre = []
      · subst hp; apply hbom rfl; rw [hl']; simp only [List.nil_append] at h; simp [h]
      · have := congrArg List.length h
        simp only [List.length_append, List.length_singleton] at this
        have := List.length_pos_iff.2 hp; have := List.length_pos_iff.2 hm1; omega
  · rw [hin]; exact hdb.extend hl hm hf hcol hbom

/-- **The `[206]` premise of a continuation result**: every document base of the cursor is
    `[206]`-free up to `e`. -/
def BaseFree (sc : ScannerState) (sp e : SurfPos) : Prop :=
  ∀ b, ScanBase sc sp b → SForbiddenFree b e

/-- The premise at a later cursor pays it at an earlier one of the same document. -/
lemma BaseFree.back {sc s' : ScannerState} {sp sp' e : SurfPos} {m : List Char}
    (hcorr : ScannerSurfCorr sc sp) (hc' : ScannerSurfCorr s' sp') (hin : s'.input = sc.input)
    (hm : sp.chars = m ++ sp'.chars) (hm0 : m = [] → sp'.col = sp.col)
    (hf : SForbiddenFree sp sp') (h : BaseFree s' sp' e) : BaseFree sc sp e :=
  fun b hb => h b (hb.extend hcorr hc' hin hm hm0 hf)

/-- The premise read at a document's own start `m` behind the cursor. -/
lemma BaseFree.restrict {sc : ScannerState} {sp b m e : SurfPos} {p : List Char}
    (h : BaseFree sc sp e) (hb : ScanBase sc sp b) (hm : sp.chars = p ++ m.chars)
    (h2 : m.col = 0 → ¬ SCForbidden ⟨m.chars, 0⟩) : SForbiddenFree m e := by
  obtain ⟨q, hq⟩ := hb.suffix
  exact (h b hb).restrict (p := q ++ p) (by rw [hq, hm, List.append_assoc]) h2

private lemma sCForbidden_of_boundary {s : ScannerState} {sp : SurfPos}
    (hcorr : ScannerSurfCorr s sp) (hb : atDocumentBoundary s = true) :
    SCForbidden ⟨sp.chars, 0⟩ := by
  have hfol : ∀ r : List Char, sp.chars[3]? = r.head? →
      (match s.peekAt? 3 with | none => true | some c => isBlankBool c) = true →
      Surface.isMarkerFollower r := by
    intro r hr h
    rw [peekAt_of_corr hcorr 3, hr] at h
    cases r with
    | nil => trivial
    | cons c t => exact (isBlank_iff c).1 h
  simp only [atDocumentBoundary, Bool.or_eq_true] at hb
  rcases hb with hs | he
  · obtain ⟨rest, hch, -⟩ := atDocumentStart_chars s sp hcorr hs
    simp only [atDocumentStart, Bool.and_eq_true] at hs
    rw [hch]; exact .directivesEnd rest (hfol rest (by rw [hch]; cases rest <;> rfl) hs.2)
  · obtain ⟨rest, hch, -⟩ := atDocumentEnd_chars s sp hcorr he
    simp only [atDocumentEnd, Bool.and_eq_true] at he
    rw [hch]; exact .documentEnd rest (hfol rest (by rw [hch]; cases rest <;> rfl) he.2)

/-- **The base across a step.**  A `scanNextToken` step that emits keeps the document base,
    or is a document marker's own step and lands the cursor on the new base. -/
lemma scanNextToken_scanBase {sc s' : ScannerState} {sp b : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hb : ScanBase sc sp b)
    (hok : scanNextToken sc = .ok (some s')) :
    s'.input = sc.input ∧ ∃ sp', ScannerSurfCorr s' sp' ∧
      (ScanBase s' sp' b ∨
        (ScanBase s' sp' sp' ∧ ∃ s_pre c, scanNextToken_preprocess sc = .ok (some (s_pre, c)) ∧
          s_pre.col = 0 ∧ atDocumentBoundary s_pre = true)) := by
  obtain ⟨s_pre, c, sp_m, hpre, hcm, hfm, hrest⟩ := scanNextToken_forbiddenFree hcorr hok
  obtain ⟨pre, hl, hbom, hbc, hdb⟩ := hb
  have hin : s'.input = sc.input :=
    (ScannerBound.scanNextToken_preserves_bound sc s' hok (corr_offset_le hcorr) hcorr.end_eq
      (corr_isValid hcorr)).2.2.1
  have hin_m : s_pre.input = sc.input := TabIndentBridge.preprocess_input hpre
  refine ⟨hin, ?_⟩
  obtain ⟨p0, hl0, hs0⟩ := hcorr.input_prefix
  obtain rfl : p0 = pre := List.append_cancel_right (hl0.symm.trans hl)
  have hcol : AtLineStart p0 → sp.col = 0 := by
    intro h
    rw [hcorr.col_eq]
    rcases h with h | h | ⟨x, hx, hbr⟩
    · exact (hcorr.line_col p0 hl).1 h
    · exact hbc h
    · exact (hcorr.line_col p0 hl).2.1 x hx hbr
  rcases hrest with ⟨h0, hbd, hds⟩ | ⟨sp', hc', hf'⟩
  · obtain ⟨pm, hlm, hsm⟩ := hcm.input_prefix
    have hlm' : sc.input.toList = pm ++ sp_m.chars := hin_m ▸ hlm
    have hforb := sCForbidden_of_boundary hcm hbd
    have hls : AtLineStart pm := (hcm.line_col pm hlm).2.2.1 h0
    have hdb' := DocBaseOf.marker hlm' hls hforb
    have key : ∀ sp', ScannerSurfCorr s' sp' → sp' = ⟨sp_m.chars.drop 3, 3⟩ →
        ∃ sp', ScannerSurfCorr s' sp' ∧
          (ScanBase s' sp' b ∨ (ScanBase s' sp' sp' ∧ ∃ s_pre c,
            scanNextToken_preprocess sc = .ok (some (s_pre, c)) ∧
            s_pre.col = 0 ∧ atDocumentBoundary s_pre = true)) := by
      rintro sp' hc' rfl
      have h3 : 3 ≤ sp_m.chars.length := by
        generalize sp_m.chars = cs at hforb; cases hforb <;> simp
      have hlen : (pm ++ sp_m.chars.take 3).length = pm.length + 3 := by
        simp only [List.length_append, List.length_take]; omega
      refine ⟨_, hc', Or.inr ⟨⟨pm ++ sp_m.chars.take 3, ?_, ?_, ?_, hin ▸ hdb'⟩,
        s_pre, c, hpre, h0, hbd⟩⟩
      · rw [hin, hlm', List.append_assoc, List.take_append_drop]
      · intro h; rw [h] at hlen; simp at hlen
      · intro h; rw [h] at hlen; simp only [List.length_singleton] at hlen; omega
    rcases dispatchStructural_of_boundary h0 hbd hds with ⟨hst, hr⟩ | ⟨hen, s'', hok'', hr⟩
    · obtain ⟨rest, hch, hc0⟩ := atDocumentStart_chars s_pre sp_m hcm hst
      obtain ⟨sp', hde, hc'⟩ := StructureProduction.scanDocumentStart_prod s_pre sp_m hcm rest hch hc0
      injection hr with hr; subst hr
      exact key sp' hc' (by cases hde; rfl)
    · obtain ⟨rest, hch, hc0⟩ := atDocumentEnd_chars s_pre sp_m hcm hen
      obtain ⟨sp', hde, hc'⟩ := StructureProduction.scanDocumentEnd_prod s_pre sp_m hcm rest hch hc0 s'' hok''
      injection hr with hr; subst hr
      exact key sp' hc' (by cases hde; rfl)
  · obtain ⟨p', hl', hs'⟩ := hc'.input_prefix
    rw [hin] at hl'
    have hprog := ScannerCorrectness.scanNextToken_progress sc s' hok
    obtain ⟨m, rfl, hm⟩ := split_of_bytes hl hl' (by omega)
    have hm0 : m ≠ [] := by
      rintro rfl; simp only [List.append_nil] at hs'; omega
    exact ⟨sp', hc', Or.inl (ScanBase.extend hcorr hc' hin ⟨p0, hl, hbom, hbc, hdb⟩ hm
      (fun h => absurd h hm0) hf')⟩


/-- **The `[206]` premise of a continuation result, off the scanner state**: the text from
    the state's cursor up to `e` holds no `[206]` line start.  No document base is named: a
    route reads it where its document starts (`DocFree.restrict`), and a later state's premise
    pays an earlier one's across the `[206]`-free span between them (`DocFree.back`). -/
def DocFree (sc : ScannerState) (e : SurfPos) : Prop :=
  ∀ sp, ScannerSurfCorr sc sp → SForbiddenFree sp e

/-- The premise at a later cursor pays it at an earlier one. -/
lemma DocFree.back {sc s' : ScannerState} {sp sp' e : SurfPos} {m : List Char}
    (hcorr : ScannerSurfCorr sc sp) (hc' : ScannerSurfCorr s' sp') (hin : s'.input = sc.input)
    (hm : sp.chars = m ++ sp'.chars) (hm0 : m = [] → sp'.col = sp.col)
    (hf : SForbiddenFree sp sp') (h : DocFree s' e) : DocFree sc e := by
  intro sp₂ hc₂
  obtain rfl := ScannerSurfCorr_unique hc₂ hcorr
  refine append hf (h sp' hc') hm ?_
  obtain ⟨pre, hpre, -⟩ := hcorr.input_prefix
  have hl : s'.input.toList = (pre ++ m) ++ sp'.chars := by
    rw [hin, hpre, hm, List.append_assoc]
  rintro (⟨rfl, h0⟩ | ⟨c, hc, hbr⟩)
  · rw [hm0 rfl, h0]
  · rw [hc'.col_eq]
    refine (hc'.line_col _ hl).2.1 c ?_ hbr
    have hne : m ≠ [] := by rintro rfl; simp at hc
    rw [getLast?_append_ne hne]; exact hc

/-- **What a closer pays**: the premise up to an end reached over a `[206]`-free span. -/
lemma DocFree.of_span {sc : ScannerState} {sp e : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hf : SForbiddenFree sp e) : DocFree sc e := by
  intro sp₂ hc₂
  obtain rfl := ScannerSurfCorr_unique hc₂ hcorr
  exact hf

/-- The premise up to an end at or before the cursor holds. -/
lemma DocFree.of_le {sc : ScannerState} {sp e : SurfPos}
    (hcorr : ScannerSurfCorr sc sp) (hle : sp.chars.length ≤ e.chars.length) : DocFree sc e :=
  DocFree.of_span hcorr (nil hle)

/-- The premise up to an end at or before an earlier cursor on the same input holds. -/
lemma DocFree.of_later {s_pre s' : ScannerState} {sp_pre sp' e : SurfPos}
    (hc : ScannerSurfCorr s_pre sp_pre) (hc' : ScannerSurfCorr s' sp')
    (hin : s'.input = s_pre.input) (hoff : s_pre.offset ≤ s'.offset)
    (hle : sp_pre.chars.length ≤ e.chars.length) : DocFree s' e := by
  obtain ⟨p0, hl, hs0⟩ := hc.input_prefix
  obtain ⟨p', hl', hs'⟩ := hc'.input_prefix
  rw [hin] at hl'
  obtain ⟨m, -, hm⟩ := split_of_bytes hl hl' (by omega)
  exact DocFree.of_le hc' (by rw [hm, List.length_append] at hle; omega)

/-- The premise read at a document's own start at or behind the cursor. -/
lemma DocFree.restrict {sc : ScannerState} {sp m e : SurfPos} {p : List Char}
    (h : DocFree sc e) (hc : ScannerSurfCorr sc sp)
    (hm : sp.chars = p ++ m.chars) (h2 : m.col = 0 → ¬ SCForbidden ⟨m.chars, 0⟩) :
    SForbiddenFree m e := (h sp hc).restrict hm h2

/-- **The premise across a step**: a `scanNextToken` step that is not a document marker's
    carries the returned state's premise back to the state it started from. -/
lemma DocFree.back_step {sc s' s_pre : ScannerState} {sp e : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp) (hok : scanNextToken sc = .ok (some s'))
    (hpre : scanNextToken_preprocess sc = .ok (some (s_pre, c)))
    (hnb : ¬ (s_pre.col = 0 ∧ atDocumentBoundary s_pre = true))
    (h : DocFree s' e) : DocFree sc e := by
  obtain ⟨s_pre', c', sp_m, hpre', -, -, hrest⟩ := scanNextToken_forbiddenFree hcorr hok
  rw [hpre] at hpre'
  obtain ⟨rfl, rfl⟩ : s_pre = s_pre' ∧ c = c' := by simpa using hpre'
  rcases hrest with ⟨h0, hbd, -⟩ | ⟨sp', hc', hf'⟩
  · exact absurd ⟨h0, hbd⟩ hnb
  · have hin : s'.input = sc.input :=
      (ScannerBound.scanNextToken_preserves_bound sc s' hok (corr_offset_le hcorr) hcorr.end_eq
        (corr_isValid hcorr)).2.2.1
    obtain ⟨p0, hl, hs0⟩ := hcorr.input_prefix
    obtain ⟨p', hl', hs'⟩ := hc'.input_prefix
    rw [hin] at hl'
    have hprog := ScannerCorrectness.scanNextToken_progress sc s' hok
    obtain ⟨m, rfl, hm⟩ := split_of_bytes hl hl' (by omega)
    have hm0 : m ≠ [] := by
      rintro rfl; simp only [List.append_nil] at hs'; omega
    exact DocFree.back hcorr hc' hin hm (fun h => absurd h hm0) hf' h

/-- **The premise read at a preprocess landing**: the landing is no marker, so the span from it
    to `e` is `[206]`-free. -/
lemma DocFree.at_landing {sc s_pre : ScannerState} {sp sp_pre e : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp)
    (hpre : scanNextToken_preprocess sc = .ok (some (s_pre, c)))
    (hc : ScannerSurfCorr s_pre sp_pre)
    (hnb : ¬ (s_pre.col = 0 ∧ atDocumentBoundary s_pre = true))
    (h : DocFree sc e) : SForbiddenFree sp_pre e := by
  obtain ⟨p0, hl, hs0⟩ := hcorr.input_prefix
  obtain ⟨p', hl', hs'⟩ := hc.input_prefix
  rw [L4YAML.Proofs.TabIndentBridge.preprocess_input hpre] at hl'
  have hge := ScannerCorrectness.preprocess_offset_ge sc s_pre c hpre
  obtain ⟨m, -, hm⟩ := split_of_bytes hl hl' (by omega)
  exact h.restrict hcorr hm fun h0 =>
    not_sCForbidden_of_boundary_false hc (fun hbd => hnb ⟨hc.col_eq ▸ h0, hbd⟩) h0

/-- The premise up to an end at or before a preprocess landing holds: the walk to the landing
    is `[206]`-free. -/
lemma DocFree.of_preprocess {sc s_pre : ScannerState} {sp sp_pre e : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp)
    (hpre : scanNextToken_preprocess sc = .ok (some (s_pre, c)))
    (hc : ScannerSurfCorr s_pre sp_pre) (hle : sp_pre.chars.length ≤ e.chars.length) :
    DocFree sc e := by
  obtain ⟨sp₁, hc₁, hf⟩ := scanNextToken_preprocess_forbiddenFree hcorr hpre
  obtain rfl := ScannerSurfCorr_unique hc₁ hc
  exact DocFree.of_span hcorr (shorten (hf sp₁ (nil (Nat.le_refl _))) hle)

/-- The base at the state `scan` hands its loop: the text's start, the cursor there or just
    behind the byte-order mark. -/
lemma ScanBase.seed {sc : ScannerState} {sp : SurfPos} {pre : List Char}
    (hl : sc.input.toList = pre ++ sp.chars)
    (h : (pre = [] ∧ sc.input.toList.head? ≠ some '\uFEFF') ∨ (pre = ['\uFEFF'] ∧ sc.col = 0)) :
    ScanBase sc sp ⟨sc.input.toList, 0⟩ := by
  refine ⟨pre, hl, ?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
  · rintro rfl; rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd h (by simp)
  · rintro rfl; rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h (by simp)
    · exact h
  · intro p q hpq _ hhi _ hforb
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · simp at hhi
    · have hp : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hhi)
      subst hp
      rw [hl] at hpq
      simp only [List.nil_append, List.singleton_append] at hpq
      rw [← hpq] at hforb
      cases hforb

/-- **The base along the scan loop.**  A `scanLoop` run that succeeds from a state with a
    base ends at a state with a base, on the same input. -/
lemma scanLoop_scanBase : ∀ (fuel : Nat) (sc : ScannerState) (sp b : SurfPos)
    (tokens : Array (Positioned YamlToken)),
    ScannerSurfCorr sc sp → ScanBase sc sp b → scanLoop sc fuel = .ok tokens →
    ∃ s sp' b', s.input = sc.input ∧ ScannerSurfCorr s sp' ∧ ScanBase s sp' b' ∧
      scanNextToken s = .ok none := by
  intro fuel
  induction fuel with
  | zero => intro sc sp b tokens _ _ h; simp [scanLoop] at h
  | succ n ih =>
    intro sc sp b tokens hcorr hb h
    simp only [scanLoop] at h
    split at h
    · simp at h
    · rename_i hnone
      exact ⟨sc, sp, b, rfl, hcorr, hb, hnone⟩
    · rename_i s' hsome
      obtain ⟨hin, sp', hc', hb' | ⟨hb', -⟩⟩ := scanNextToken_scanBase hcorr hb hsome
      · obtain ⟨s, sp'', b', hi, h1, h2, h3⟩ := ih s' sp' b tokens hc' hb' h
        exact ⟨s, sp'', b', hi.trans hin, h1, h2, h3⟩
      · obtain ⟨s, sp'', b', hi, h1, h2, h3⟩ := ih s' sp' sp' tokens hc' hb' h
        exact ⟨s, sp'', b', hi.trans hin, h1, h2, h3⟩

/-- **The `[206]` invariant of `scan`.**  A successful `scan` ends at a state whose span from
    its document base to the cursor is `[206]`-free. -/
lemma scan_scanBase {input : String} {tokens : Array (Positioned YamlToken)}
    (h : scan input = .ok tokens) :
    ∃ s sp b, s.input = input ∧ ScannerSurfCorr s sp ∧ ScanBase s sp b ∧
      SForbiddenFree b sp ∧ scanNextToken s = .ok none := by
  unfold scan at h
  simp only [] at h
  have h_init := initial_corr input input.toList (CouplingBridge.chars_from_zero_toList input)
  have h_emit : ScannerSurfCorr ((ScannerState.mk' input).emit .streamStart)
      ⟨input.toList, 0⟩ :=
    ⟨h_init.chars_from, h_init.col_eq, h_init.end_eq, h_init.input_prefix,
      h_init.indent_cols_nonneg, h_init.line_col⟩
  have key : ∀ (st : ScannerState) (sp : SurfPos) (pre : List Char), st.input = input →
      ScannerSurfCorr st sp → st.input.toList = pre ++ sp.chars →
      ((pre = [] ∧ st.input.toList.head? ≠ some '\uFEFF') ∨ (pre = ['\uFEFF'] ∧ st.col = 0)) →
      scanLoop st ((input.utf8ByteSize + 1) * 4) = .ok tokens →
      ∃ s sp b, s.input = input ∧ ScannerSurfCorr s sp ∧ ScanBase s sp b ∧
        SForbiddenFree b sp ∧ scanNextToken s = .ok none := by
    intro st sp pre hi hc hl hseed hloop
    obtain ⟨s, sp', b', hi', h1, h2, h3⟩ :=
      scanLoop_scanBase _ st sp _ tokens hc (ScanBase.seed hl hseed) hloop
    exact ⟨s, sp', b', hi'.trans hi, h1, h2, h2.free, h3⟩
  split at h
  · rename_i hpeek
    have hmore := peek_some_hasMore _ _ hpeek
    obtain ⟨rest, hch⟩ := peek_some_chars _ _ '\uFEFF' h_emit hpeek
    simp only at hch
    have hc0 : ScannerSurfCorr ((ScannerState.mk' input).emit .streamStart)
        ⟨'\uFEFF' :: rest, ((ScannerState.mk' input).emit .streamStart).col⟩ := by
      rw [← hch]; exact h_emit
    have h0 : ((ScannerState.mk' input).emit .streamStart).input.toList = '\uFEFF' :: rest :=
      hch
    obtain ⟨sp', hc', hcol⟩ := consumeBOM_corr _ rest hc0 hmore h0
    have hadv := advance_non_newline_corr _ '\uFEFF' rest hc0 hmore (by decide) (by decide)
    have hrest : sp'.chars = rest := CharsFromOffset_unique hc'.chars_from hadv.chars_from
    refine key _ sp' ['\uFEFF'] (advance_input _) hc' ?_ (Or.inr ⟨rfl, ?_⟩) h
    · rw [hrest]; exact (congrArg String.toList (advance_input _)).trans h0
    · rw [← hc'.col_eq]; exact hcol
  · rename_i hpeek
    refine key _ ⟨input.toList, 0⟩ [] rfl h_emit rfl (Or.inl ⟨rfl, ?_⟩) h
    intro hh
    obtain ⟨rest, hr⟩ : ∃ rest, input.toList = '\uFEFF' :: rest := by
      show ∃ rest, input.toList = '\uFEFF' :: rest
      have : input.toList.head? = some '\uFEFF' := hh
      cases hl : input.toList with
      | nil => rw [hl] at this; simp at this
      | cons a t => rw [hl] at this; simp at this; exact ⟨t, by rw [this]⟩
    have h1 := (peek_of_corr (col := 0) (by rw [← hr]; exact h_emit)).1
    exact hpeek h1

end L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree
