/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedStatement
public import Tests.Guards.Proofs.PositionalStepAssembly
public import L4YAML.Proofs.Scanner.IndentReplay
public import L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree
public import L4YAML.Proofs.Serialization.TraceOf.UniqueStream
public import L4YAML.Proofs.Serialization.TraceOf.UniqueDoc
public import L4YAML.Proofs.Foundation.SurfaceSpanSupply

/-!
# Cursor leaves of the step of `Owed` (item 895)

The `here` leaves of the arms `docStart` and `docEnd`.  Both are facts of the input's derivation alone:
every `---` or `...` at a line start of a string of the language is read as a marker (`chain_marker`), so
the cursor relation behind it is the rest of the stream's derivation.  `Cursor` in front of the step is
not used.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedHere
open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Proofs.CouplingBridge (ScannerSurfCorr AtLineStart)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix levelsOf adOf MarkerStep)
open L4YAML.Scanner
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.PositionalStepFacts (PT)

/-! ## The stream read forward -/

/-- Behind a chain: with the flag down the rest of the stream, with it up comments and a document first. -/
lemma chain_rest {b : Bool} {s f : SurfPos} {ev : List Event} (h : Chain b s f ev) :
    (b = false → ∃ e, Rest s f e) ∧
      ∃ e, TSeq (Lift (GStar SLComment)) (TSeq (TOpt TLAnyDocument) Rest) s f e := by
  have up : ∀ {s f e}, Rest s f e → ∃ e, TSeq (Lift (GStar SLComment)) (TSeq (TOpt TLAnyDocument) Rest) s f e :=
    fun h => ⟨_, .mk _ _ _ _ _ ⟨.nil _, rfl⟩ (.mk _ _ _ _ _ (.none _) h)⟩
  have step : ∀ {s m f e e'}, StreamStep s m e → TSeq (TStar StreamStep) Here m f e' → ∃ e, Rest s f e :=
    fun h t => by cases t with | mk _ _ _ _ _ t hh => obtain ⟨rfl, -⟩ := hh; exact ⟨_, .mk _ _ _ _ _ (.nil _) (.cons _ _ _ _ _ h t)⟩
  have open' : ∀ {m f e}, Rest m f e → ∃ x e₁ e₂, TStar TLDocumentSuffix m x e₁ ∧ TSeq (TStar StreamStep) Here x f e₂ :=
    fun h => by cases h with | mk _ x _ _ _ h₁ h₂ => exact ⟨x, _, _, h₁, .mk _ _ _ _ _ h₂ ⟨rfl, rfl⟩⟩
  induction h with
  | nil b s => exact ⟨fun _ => ⟨_, .mk _ _ _ _ _ (.nil _) (.nil _)⟩, up (.mk _ _ _ _ _ (.nil _) (.nil _))⟩
  | skip b s m s' ev hc _ ih =>
    refine ⟨fun hb => ?_, ?_⟩
    · obtain ⟨e, h⟩ := ih.1 hb
      obtain ⟨x, e₁, e₂, hs, ht⟩ := open' h
      exact step (.right _ _ _ (.mk _ _ _ _ _ ⟨.cons _ _ _ hc (.nil _), rfl⟩ (.mk _ _ _ _ _ (.none _) hs))) ht
    · obtain ⟨e, h⟩ := ih.2
      cases h with
      | mk _ _ _ _ _ h₁ h₂ => exact ⟨_, .mk _ _ _ _ _ ⟨.cons _ _ _ hc h₁.1, rfl⟩ h₂⟩
  | suffix b s m s' e ev hs _ ih =>
    have r : ∃ e, Rest s s' e := by
      obtain ⟨e, h⟩ := ih.2
      cases h with
      | mk _ _ _ _ _ h₁ h₂ =>
        cases h₂ with
        | mk _ _ _ _ _ h₂ h₃ =>
          obtain ⟨x, e₁, e₂, hs', ht⟩ := open' h₃
          exact step (.left _ _ _ (.mk _ _ _ _ _ (.mk _ _ _ _ _ hs (.nil _))
            (.mk _ _ _ _ _ h₁ (.mk _ _ _ _ _ h₂ hs')))) ht
    exact ⟨fun _ => r, up r.choose_spec⟩
  | explicit b s m s' e ev hs _ ih =>
    obtain ⟨e, h⟩ := ih.1 rfl
    obtain ⟨x, e₁, e₂, hs', ht⟩ := open' h
    exact ⟨fun _ => step (.right _ _ _ (.mk _ _ _ _ _ ⟨.nil _, rfl⟩ (.mk _ _ _ _ _ (.some _ _ _ hs) hs'))) ht,
      _, .mk _ _ _ _ _ ⟨.nil _, rfl⟩ (.mk _ _ _ _ _ (.some _ _ _ (.explicit _ _ _ hs)) h)⟩
  | doc s m s' e ev hs _ ih =>
    obtain ⟨e, h⟩ := ih.1 rfl
    exact ⟨fun h => by simp at h, _, .mk _ _ _ _ _ ⟨.nil _, rfl⟩ (.mk _ _ _ _ _ (.some _ _ _ hs) h)⟩

/-! ## A marker at a line start is behind every piece that does not start at it -/

/-- `X` is a line start behind column `col`. -/
def AtLine (X : List Char) (col : Nat) : Prop :=
  (X = [] ∧ col = 0) ∨ ∃ x, X.getLast? = some x ∧ (x = '\n' ∨ x = '\r')

/-- The marker's text `q` stands at a line start of `s`. -/
def MarkAt (q : List Char) (s : SurfPos) : Prop := ∃ X, s.chars = X ++ q ∧ AtLine X s.col

/-- A skip that lands on a marker's first character right behind a break lands at column 0. -/
lemma skip_land {y : Char} {Y : List Char} (hy : y = '-' ∨ y = '.') : ∀ (X : List Char) (b : Bool) (col : Nat),
    X ≠ [] → AtLine X 1 → (skip b (X ++ y :: Y) col).chars = y :: Y → (skip b (X ++ y :: Y) col).col = 0 := by
  intro X
  induction X with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a X ih =>
    intro b col _ hl
    by_cases hX : X = []
    · subst hX
      rcases hl with ⟨h, -⟩ | ⟨x, hx, h⟩
      · simp at h
      · obtain rfl : a = x := by simpa using hx
        rcases h with rfl | rfl <;> rcases hy with rfl | rfl <;> cases b <;> simp [skip]
    · have ih' := fun b col => ih b col hX (.inr (by
        rcases hl with ⟨h, -⟩ | ⟨x, hx, h⟩
        · simp at h
        · refine ⟨x, ?_, h⟩
          cases X with
          | nil => exact absurd rfl hX
          | cons _ _ => rw [List.getLast?_cons_cons] at hx; exact hx))
      cases b <;> simp only [List.cons_append, skip] <;> repeat' split
      all_goals first
        | exact ih' _ _
        | (intro h; have := congrArg List.length h; simp only [List.length_cons, List.length_append] at this; omega)

/-- A piece that ends where separators are skipped to (`b`: its text starts inside a comment) leaves the
marker behind it, at a line start of its end. -/
lemma mark_behind {s m : SurfPos} {b : Bool} {y : Char} {Y : List Char} (hy : y = '-' ∨ y = '.')
    (hs : MarkAt (y :: Y) s) (hb : b = true → s.chars ≠ y :: Y) (hk : skipSep m = skip b s.chars s.col)
    (hsuf : m.chars <:+ s.chars) : MarkAt (y :: Y) m := by
  obtain ⟨X, hX, hl⟩ := hs
  have hmk : (skipSep m).chars <:+ m.chars := skip_suffix _ _ _
  have hle : (y :: Y).length ≤ (skipSep m).chars.length := by
    rw [hk, hX]
    by_cases h0 : X = []
    · subst h0
      cases b with
      | true => exact absurd (by simpa using hX) (hb rfl)
      | false => rcases hy with rfl | rfl <;> simp [skip]
    · exact Nat.le_of_not_lt fun h => skip_pass hy X b s.col h0
        (fun x hx => by rcases hl with ⟨h, -⟩ | ⟨x', hx', h⟩; exact absurd h h0; rw [hx] at hx'; cases hx'; exact h) h
  have hq : (y :: Y) <:+ m.chars :=
    List.suffix_of_suffix_length_le ⟨X, hX.symm⟩ hsuf (Nat.le_trans hle hmk.length_le)
  obtain ⟨X', hX'⟩ := hq
  refine ⟨X', hX'.symm, ?_⟩
  by_cases h0 : X' = []
  · subst h0
    refine .inl ⟨rfl, ?_⟩
    have hm : m.chars = y :: Y := by simpa using hX'.symm
    have hsm : skipSep m = m := by
      obtain ⟨cs, col⟩ := m; simp only at hm; subst hm
      rcases hy with rfl | rfl <;> simp [skipSep, skip]
    rw [← hsm, hk, hX]
    have hc : (skip b (X ++ y :: Y) s.col).chars = y :: Y := by rw [← hX, ← hk, hsm, hm]
    by_cases hX0 : X = []
    · subst hX0
      cases b with
      | true => exact absurd (by simpa using hX) (hb rfl)
      | false =>
        rcases hl with ⟨-, h⟩ | ⟨x, hx, -⟩
        · rcases hy with rfl | rfl <;> simp [skip, h]
        · simp at hx
    · exact skip_land hy X b s.col hX0 (.inr (hl.resolve_left fun h => hX0 h.1)) hc
  · refine .inr ?_
    obtain ⟨Z, hZ⟩ := hsuf
    have : X = Z ++ X' := List.append_cancel_right (by rw [← hX, ← hZ, ← hX', List.append_assoc])
    rcases hl with ⟨h, -⟩ | ⟨x, hx, h⟩
    · rw [this] at h; exact absurd (List.append_eq_nil_iff.1 h).2 h0
    · refine ⟨x, ?_, h⟩
      rw [this, List.getLast?_append] at hx
      cases hg : X'.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hg) h0
      | some z => rw [hg] at hx; exact hx

/-- A free span leaves a marker behind it. -/
lemma mark_behind_free {s m : SurfPos} {q : List Char} (hf : SCForbidden ⟨q, 0⟩) (hs : MarkAt q s)
    (h : SForbiddenFree s m) (hsuf : m.chars <:+ s.chars) (he : EndShape m) : MarkAt q m := by
  obtain ⟨X, hX, hl⟩ := hs
  have hbr : ∀ x : Char, (x = '\n' ∨ x = '\r') → isLineBreakProp x := by
    rintro x (rfl | rfl) <;> decide
  have hle : q.length ≤ m.chars.length := by
    refine Nat.le_of_not_lt fun hlt => h X q hX ?_ ?_ hf
    · have := hsuf.length_le; rw [hX] at this ⊢; simp only [List.length_append] at this ⊢; omega
    · rcases hl with h | ⟨x, hx, h⟩
      · exact .inl h
      · exact .inr ⟨x, hx, hbr x h⟩
  obtain ⟨X', hX'⟩ := List.suffix_of_suffix_length_le ⟨X, hX.symm⟩ hsuf hle
  refine ⟨X', hX'.symm, ?_⟩
  by_cases h0 : X' = []
  · subst h0
    refine .inl ⟨rfl, he.resolve_right fun hn => ?_⟩
    obtain ⟨cs, col⟩ := m
    simp only [List.nil_append] at hX'; subst hX'
    cases hf <;> exact hn _ (.mk _ _ _ (by unfold isNbChar; decide))
  · refine .inr ?_
    obtain ⟨Z, hZ⟩ := hsuf
    have : X = Z ++ X' := List.append_cancel_right (by rw [← hX, ← hZ, ← hX', List.append_assoc])
    rcases hl with ⟨h, -⟩ | ⟨x, hx, h⟩
    · rw [this] at h; exact absurd (List.append_eq_nil_iff.1 h).2 h0
    · refine ⟨x, ?_, h⟩
      rw [this, List.getLast?_append] at hx
      cases hg : X'.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hg) h0
      | some z => rw [hg] at hx; exact hx

/-- What the stream's derivation says behind the marker `q`. -/
def Marked (q : List Char) (f : SurfPos) : Prop :=
  (∃ rest m e e', q = '-' :: '-' :: '-' :: rest ∧ TLExplicitBody ⟨rest, 3⟩ m e ∧ Chain false m f e') ∨
  (∃ rest m e', q = '.' :: '.' :: '.' :: rest ∧ SSLComments ⟨rest, 3⟩ m ∧ Chain true m f e')

/-- A marker of the text `y y y rest` is at its start or behind its three characters. -/
lemma mark_three {y : Char} {rest q : List Char} (hy : y = '-' ∨ y = '.')
    (h : MarkAt q ⟨y :: y :: y :: rest, 0⟩) : q = y :: y :: y :: rest ∨ (q ≠ rest ∧ MarkAt q ⟨rest, 3⟩) := by
  have hn : ¬ (y = '\n' ∨ y = '\r') := by rcases hy with rfl | rfl <;> decide
  obtain ⟨X, hX, hl⟩ := h
  simp only at hX
  rcases X with _ | ⟨a, _ | ⟨b, _ | ⟨c, X⟩⟩⟩
  · exact .inl (by simpa using hX.symm)
  all_goals
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hX
    right
  · obtain ⟨rfl, -⟩ := hX
    rcases hl with ⟨h, -⟩ | ⟨x, hx, h⟩
    · simp at h
    · simp at hx; subst hx; exact absurd h hn
  · obtain ⟨rfl, rfl, -⟩ := hX
    rcases hl with ⟨h, -⟩ | ⟨x, hx, h⟩
    · simp at h
    · simp at hx; subst hx; exact absurd h hn
  · obtain ⟨rfl, rfl, rfl, hX⟩ := hX
    have h0 : X ≠ [] := by
      rintro rfl
      rcases hl with ⟨h, -⟩ | ⟨x, hx, h⟩
      · simp at h
      · simp at hx; subst hx; exact hn h
    refine ⟨fun h => h0 ?_, X, hX, .inr ?_⟩
    · subst h; simpa using hX
    · rcases hl with ⟨h, -⟩ | ⟨x, hx, h⟩
      · simp at h
      · exact ⟨x, by cases X with
          | nil => exact absurd rfl h0
          | cons _ _ => simpa [List.getLast?_cons_cons] using hx, h⟩

/-- The body of an explicit document leaves the marker behind it. -/
lemma mark_body {rest q : List Char} {m : SurfPos} {e : List Event} {y : Char} {Y : List Char}
    (hq : q = y :: Y) (hy : y = '-' ∨ y = '.') (hf : SCForbidden ⟨q, 0⟩) (hne : q ≠ rest) (h : MarkAt q ⟨rest, 3⟩)
    (hb : TLExplicitBody ⟨rest, 3⟩ m e) : MarkAt q m := by
  subst hq
  rcases body_cases hb with hb | ⟨hc, -⟩
  · cases hb with
    | mk _ _ _ hn hfr => exact mark_behind_free hf h hfr (tBlockNode_suffix hn) (endNode hn)
  · exact mark_behind hy h (fun _ => fun h => hne h.symm) (comments_mode hc (by simp)) (sslComments_suffix hc)

/-- **Every marker of a chain is read as one.** -/
lemma chain_marker {b : Bool} {s f : SurfPos} {ev : List Event} {q : List Char} (h : Chain b s f ev)
    (hf : SCForbidden ⟨q, 0⟩) (hq : MarkAt q s) (hend : f.chars = []) : Marked q f := by
  obtain ⟨y, Y, hy, hqY⟩ : ∃ y Y, (y = '-' ∨ y = '.') ∧ q = y :: Y := by cases hf <;> exact ⟨_, _, by simp, rfl⟩
  have expl : ∀ {s m e e'}, MarkAt q s → TLExplicitDocument s m e → Chain false m f e' →
      (MarkAt q m → Marked q f) → Marked q f := by
    intro s m e e' hq hs ht k
    obtain ⟨rest, ev, rfl, -, hb, -⟩ := explicit_at hs
    rcases mark_three (.inl rfl) hq with rfl | ⟨hne, h⟩
    · exact .inl ⟨rest, m, _, _, rfl, hb, ht⟩
    · exact k (mark_body hqY hy hf hne h hb)
  induction h with
  | nil b s =>
    obtain ⟨X, hX, -⟩ := hq
    rw [hend, hqY] at hX; simp at hX
  | skip b s m s' ev hc _ ih =>
    exact ih (hqY ▸ mark_behind (b := false) hy (hqY ▸ hq) (fun h => by simp at h) (slComment_skip hc).symm (slComment_suffix hc)) hend expl
  | suffix b s m s' e ev hs ht ih =>
    obtain ⟨rest, rfl, -, hc, -⟩ := suffix_at hs
    rcases mark_three (.inr rfl) hq with rfl | ⟨hne, h⟩
    · exact .inr ⟨rest, m, _, rfl, hc, ht⟩
    · exact ih (hqY ▸ mark_behind hy (hqY ▸ h) (fun _ h' => hne (hqY ▸ h'.symm)) (comments_mode hc (by simp))
        (sslComments_suffix hc)) hend expl
  | explicit b s m s' e ev hs ht ih => exact expl hq hs ht fun h => ih h hend expl
  | doc s m s' e ev hs ht ih =>
    cases hs with
    | explicit _ _ _ hs => exact expl hq hs ht fun h => ih h hend expl
    | bare _ _ _ hb =>
      cases hb with
      | mk _ _ _ hn hfr => exact ih (mark_behind_free hf hq hfr (tBlockNode_suffix hn) (endNode hn)) hend expl
    | directive _ _ _ hd =>
      cases hd with
      | mk _ a c _ eD eB hr hdash hb =>
        replace hr := (run_star hr).1
        have hqa : MarkAt q a := by
          clear hdash hb
          induction hr with
          | nil => exact hq
          | cons x z _ _ _ hd _ ih' =>
            refine ih' (hqY ▸ mark_behind hy (hqY ▸ hq) (fun _ h => ?_) (directive_end hd.1) (slDirective_suffix hd.1))
            obtain ⟨ch, r, col, rfl, h'⟩ := directive_head hd.1
            simp only [List.cons.injEq] at h; rcases hy with rfl | rfl <;> exact absurd (h.1.symm.trans h') (by decide)
        exact expl hqa (.withContent _ _ _ _ hdash hb) ht fun h => ih h hend expl

/-- **Every marker at a line start of a string of the language is read as one.**  The cursor's text is the
input behind `pre`; the byte order mark spends no column. -/
lemma traceOf_marker {i : String} {pre q : List Char} (m : ∃ ev, TraceOf i ev) (hi : i.toList = pre ++ q)
    (hp : AtLineStart pre) (hf : SCForbidden ⟨q, 0⟩) : ∃ f, f.chars = [] ∧ Marked q f := by
  obtain ⟨ev, col, h⟩ := m
  obtain ⟨s₀, hpre, k⟩ := stream_chain h
  have hch := k (.nil false _)
  refine ⟨_, rfl, chain_marker hch hf ?_ rfl⟩
  obtain ⟨y, Y, hy, hqY⟩ : ∃ y Y, (y = '-' ∨ y = '.') ∧ q = y :: Y := by cases hf <;> exact ⟨_, _, by simp, rfl⟩
  have comments : ∀ {a b}, GStar SLComment a b → MarkAt q a → MarkAt q b := fun h hq => by
    subst hqY
    exact mark_behind (b := false) hy hq (fun h => by simp at h) (gstar_slComment_skip h).symm (gstar_suffix (fun _ _ => slComment_suffix) h)
  have hbr : ∀ x : Char, isLineBreakProp x → x = '\n' ∨ x = '\r' := fun x h => by
    simpa [isLineBreakProp, isLineFeedProp, isCarriageReturnProp] using h
  generalize i.toList = cs at hi hpre
  cases hpre with
  | comments _ _ hc =>
    refine comments hc ⟨pre, hi, ?_⟩
    rcases hp with rfl | rfl | ⟨x, hx, h⟩
    · exact .inl ⟨rfl, rfl⟩
    · refine (chain_noBom docDet hch rfl ?_).elim
      rw [← gstar_slComment_skip hc]
      subst hi; exact ⟨'\uFEFF', q, 0, by simp +decide [skipSep, skip], rfl⟩
    · exact .inr ⟨x, hx, hbr x h⟩
  | bom rest _ _ hc =>
    have hX : pre ≠ [] := by
      rintro rfl
      rw [List.nil_append] at hi
      subst hi; have := (List.cons.inj hqY).1; subst this; revert hy; decide
    obtain ⟨X, rfl⟩ : ∃ X, pre = '\uFEFF' :: X := by
      cases pre with
      | nil => exact absurd rfl hX
      | cons a X => simp only [List.cons_append, List.cons.injEq] at hi; exact ⟨X, by rw [hi.1]⟩
    refine comments hc ⟨X, by simpa using hi, ?_⟩
    rcases hp with h | h | ⟨x, hx, h⟩
    · simp at h
    · exact .inl ⟨by simpa using h, rfl⟩
    · cases X with
      | nil => obtain rfl : '\uFEFF' = x := by simpa using hx
               exact absurd (hbr _ h) (by decide)
      | cons _ _ => exact .inr ⟨x, by simpa [List.getLast?_cons_cons] using hx, hbr x h⟩

/-! ## The cursor of the state, and the head behind a marker's token -/

lemma dropBytes_append (cs : List Char) : ∀ pre : List Char,
    dropBytes (pre ++ cs) (L4YAML.Proofs.CouplingBridge.listByteSize pre) = cs
  | [] => by cases cs <;> simp [dropBytes, L4YAML.Proofs.CouplingBridge.listByteSize]
  | c :: r => by
    have := Char.utf8Size_pos c
    simp only [List.cons_append, dropBytes, L4YAML.Proofs.CouplingBridge.listByteSize]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]; exact dropBytes_append cs r

/-- The cursor's surface position is the one the scanner corresponds to. -/
lemma surf_of_corr {i : String} {s : ScannerState} {sp : SurfPos} (hi : s.input = i)
    (h : ScannerSurfCorr s sp) : surf i s = sp := by
  obtain ⟨pre, hp, hl⟩ := h.input_prefix
  subst hi
  obtain ⟨cs, col⟩ := sp
  simp only [surf, surfAt, SurfPos.mk.injEq]
  exact ⟨by rw [hp, ← hl]; exact dropBytes_append _ pre, h.col_eq.symm⟩

lemma input_of_prefix {i : String} {s : ScannerState} (h : ScanPrefix i s) : s.input = i := by
  induction h with
  | seed =>
    unfold L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed
    split <;> simp [ScannerState.consumeBOM, ScannerState.advance, ScannerState.emit, ScannerState.mk'] <;> (repeat' split) <;> rfl
  | step path h ih =>
    obtain ⟨sp, hc⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
    exact (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanNextToken_input hc h).trans ih

/-- A marker the scanner reads is `[206]`'s. -/
lemma forbidden_of_boundary {s : ScannerState} {sp : SurfPos} (hcorr : ScannerSurfCorr s sp)
    (hb : atDocumentStart s = true ∨ atDocumentEnd s = true) : SCForbidden ⟨sp.chars, 0⟩ := by
  have hfol : ∀ r : List Char, sp.chars[3]? = r.head? →
      (match s.peekAt? 3 with | none => true | some c => isBlankBool c) = true → Surface.isMarkerFollower r := by
    intro r hr h
    rw [L4YAML.Proofs.CouplingBridge.peekAt_of_corr hcorr 3, hr] at h
    cases r with
    | nil => trivial
    | cons c t =>
      rw [L4YAML.Proofs.Serialization.TraceOf.ForbiddenFree.isMarkerFollower_iff]
      rcases (L4YAML.Proofs.ScannerProofs.isBlank_iff c).1 h with rfl | rfl | rfl | rfl <;> rfl
  rcases hb with hs | he
  · obtain ⟨rest, hch, -⟩ := L4YAML.Proofs.CouplingBridge.atDocumentStart_chars s sp hcorr hs
    simp only [atDocumentStart, Bool.and_eq_true] at hs
    rw [hch]; exact .directivesEnd rest (hfol rest (by rw [hch]; cases rest <;> rfl) hs.2)
  · obtain ⟨rest, hch, -⟩ := L4YAML.Proofs.CouplingBridge.atDocumentEnd_chars s sp hcorr he
    simp only [atDocumentEnd, Bool.and_eq_true] at he
    rw [hch]; exact .documentEnd rest (hfol rest (by rw [hch]; cases rest <;> rfl) he.2)

/-- Behind a last token that is no property and no placeholder: no property, and the token's own park. -/
lemma park_of_last {s : ScannerState} {l : List PT} {t : PT} (ht : s.tokens.toList = l ++ [t]) :
    (t.val = .documentStart → propsOf s = [] ∧ parkOf s = .documentStart) ∧
    (t.val = .documentEnd → propsOf s = [] ∧ parkOf s = .documentEnd) := by
  constructor <;> intro hv
  all_goals
    have hp : propsOf s = [] := by
      simp only [propsOf, ht, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [List.takeWhile_cons_of_neg (by rw [hv]; decide)]; rfl
    refine ⟨hp, ?_⟩
    simp only [parkOf, hp, ht, List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [List.dropWhile_cons_of_neg (by rw [hv]; decide), List.filter_cons_of_pos (by rw [hv]; decide)]
    simp [hv, isDirective]

/-- A step whose arm is the document end's stands at a `...` outside flow. -/
lemma docEnd_boundary {s p s' : ScannerState} {c : Char} (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : scanDocumentEnd p = .ok s') :
    atDocumentEnd p = true ∧ p.inFlow = false := by
  have had : s'.allowDirectives = true := by rw [L4YAML.Proofs.ColFloor.scanDocumentEnd_shape ha]
  have hdp := L4YAML.Proofs.ScanStrictCoupling.scanDocumentEnd_result_dp ha
  have hq : (adOf p).allowDirectives = false := by unfold adOf; split <;> simp_all
  obtain ⟨p', c', hpre', harm⟩ := L4YAML.Tests.Guards.PositionalStepProofs.step_arms h
  rw [hpre] at hpre'; cases hpre'
  rcases harm with hs | hf | hb | ⟨-, hc⟩
  · unfold scanNextToken_dispatchStructural at hs
    simp only [bind, Except.bind, pure, Except.pure] at hs
    repeat' split at hs
    · cases hs
    · cases hs
    · simp only [Except.ok.injEq, Option.some.injEq] at hs; subst hs
      rw [(L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p).2.2.1] at had; cases had
    · cases hs
    · rename_i h2 _ h3 _ _ _
      simp only [Bool.and_eq_true] at h3
      refine ⟨h3.2, ?_⟩
      cases hf : p.inFlow with
      | false => rfl
      | true => exact absurd (by simp [h3.1, h3.2, hf]) h2
    · cases hs
    · rename_i hd
      simp only [Except.ok.injEq, Option.some.injEq] at hs; subst hs
      rw [L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd] at hdp; cases hdp
    · cases hs
  · rw [L4YAML.Proofs.ScannerAllowDirectives.dispatchFlowIndicators_preserves_allowDirectives hf, hq] at had; cases had
  · rw [L4YAML.Proofs.ScannerAllowDirectives.dispatchBlockIndicators_preserves_allowDirectives hb, hq] at had; cases had
  · rw [L4YAML.Proofs.ScannerAllowDirectives.dispatchContent_preserves_allowDirectives _ _ _ hc, hq] at had; cases had

/-- With no level open the cursor relation is the head's production, then the rest of the stream. -/
lemma cursor_of_head {i : String} {s : ScannerState} {sp x f : SurfPos} {e e' : List Event} (hi : s.input = i)
    (hc : ScannerSurfCorr s sp) (hl : levelsOf s = []) (hh : OwedStatement.Head i s sp x e) (hr : Rest x f e') (hf : f.chars = []) :
    Cursor i s :=
  ⟨f, _, by rw [surf_of_corr hi hc, hl]; exact .mk _ _ _ _ _ hh (.mk _ _ _ _ _ ⟨rfl, rfl⟩ hr), hf⟩

/-- **The cursor behind a marker's step**, off membership and the scan's path. -/
lemma cursor_marker {i : String} {s p s' : ScannerState} {c : Char} (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hnf : p.inFlow = false) (hm : MarkerStep p s') :
    Cursor i s' := by
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  obtain ⟨sq, hcq⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcorr p c hpre
  have hin : p.input = i := (L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans
    (input_of_prefix path)
  have hB := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.bundle_of_prefix path
  have hlv : levelsOf s' = [] := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_marker hm
    (L4YAML.Proofs.IndentStackBase.preprocess_base hpre hB.base) (L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hB.mono)
  have hfb := forbidden_of_boundary hcq (hm.imp And.left And.left)
  obtain ⟨pre, hpq, -⟩ := hcq.input_prefix
  have hfl : p.flowLevel = 0 := by simpa [ScannerState.inFlow] using hnf
  rcases hm with ⟨hat, rfl⟩ | ⟨hat, hok⟩
  · obtain ⟨rest, hch, h0⟩ := L4YAML.Proofs.CouplingBridge.atDocumentStart_chars p sq hcq hat
    obtain ⟨f, hf, hmk⟩ := traceOf_marker m (hin ▸ hpq) ((hcq.line_col pre hpq).2.2.1 (hcq.col_eq ▸ h0)) hfb
    obtain ⟨sr, hde, hcr⟩ := L4YAML.Proofs.StructureProduction.scanDocumentStart_prod p sq hcq rest hch h0
    obtain ⟨cs, col⟩ := sq
    simp only at hch h0; subst hch h0
    cases hde
    rcases hmk with ⟨r, x, e, e', hq, hb, hc⟩ | ⟨r, x, e', hq, -⟩
    · obtain rfl : rest = r := by simpa using hq
      obtain ⟨e₂, hr⟩ := (chain_rest hc).1 rfl
      obtain ⟨hp, hk⟩ := (park_of_last (s := scanDocumentStart p) (l := (unwindIndents p (-1)).tokens.toList)
        (t := ⟨(unwindIndents p (-1)).currentPos, .documentStart, (unwindIndents p (-1)).currentPos⟩)
        (by simp [scanDocumentStart, L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_tokens, ScannerState.emit]; rfl)).1 rfl
      have : (scanDocumentStart p).flowLevel = 0 := by
        simp [scanDocumentStart, L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_flowLevel, ScannerState.emit,
          L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_flowLevel, hfl]
      have hh : OwedStatement.Head i (scanDocumentStart p) ⟨rest, 3⟩ x e := by
        simp only [OwedStatement.Head, this, ↓reduceIte, BlockHead, hp, List.isEmpty_nil, hk, reduceCtorEq, Node]
        exact hb
      exact cursor_of_head (input_of_prefix (.step path h)) hcr hlv hh hr hf
    · simp at hq
  · obtain ⟨rest, hch, h0⟩ := L4YAML.Proofs.CouplingBridge.atDocumentEnd_chars p sq hcq hat
    obtain ⟨f, hf, hmk⟩ := traceOf_marker m (hin ▸ hpq) ((hcq.line_col pre hpq).2.2.1 (hcq.col_eq ▸ h0)) hfb
    obtain ⟨sr, hde, hcr⟩ := L4YAML.Proofs.StructureProduction.scanDocumentEnd_prod p sq hcq rest hch h0 s' hok
    obtain ⟨cs, col⟩ := sq
    simp only at hch h0; subst hch h0
    cases hde
    rcases hmk with ⟨r, x, e, e', hq, -⟩ | ⟨r, x, e', hq, hb, hc⟩
    · simp at hq
    · obtain rfl : rest = r := by simpa using hq
      obtain ⟨e₂, hr⟩ := (chain_rest hc).2
      obtain ⟨hp, hk⟩ := (park_of_last (L4YAML.Proofs.IndentReplay.scanDocumentEnd_tokens p s' hok)).2 rfl
      have hsh := L4YAML.Proofs.ColFloor.scanDocumentEnd_shape hok
      cases hr with
      | mk _ _ _ _ _ h₁ h₂ =>
        cases h₂ with
        | mk _ y _ _ _ h₂ h₃ =>
          have : s'.flowLevel = 0 := by 
            rw [hsh]; simp [L4YAML.Proofs.ScannerCorrectness.advanceN_preserves_flowLevel, ScannerState.emit,
              L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_flowLevel, hfl]
          have hh : ∃ e, OwedStatement.Head i s' ⟨rest, 3⟩ y e := by
            simp only [OwedStatement.Head, this, ↓reduceIte, BlockHead, hp, List.isEmpty_nil, hk, reduceCtorEq, Node]
            exact ⟨_, .mk _ _ _ _ _ ⟨hb, rfl⟩ (.mk _ _ _ _ _ h₁ h₂)⟩
          exact cursor_of_head (input_of_prefix (.step path h)) hcr hlv hh.choose_spec h₃ hf

/-- `flowExplicitOpen` of an entry's tokens, last first. -/
def openIn (i : String) (e : List PT) : Bool :=
  (e.getLast?.map fun k => k.val == .key && charAt i k.pos.offset == some '?').getD false && !e.any (·.val == .value)

end L4YAML.Tests.Guards.OwedHere
