/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock
public import L4YAML.Proofs.Serialization.TraceOf.Document

/-!
# Trace uniqueness over the STREAM, from the document step

Capstone chain: Blueprint 7.7 `parse_iff_grammar` ← `IffGap.verdict` ← one trace per
input (`traceOf_unique`) ← the document step `DocDet` ← block span determinism.

A `TLYamlStream` derivation is not unique (an explicit document is `single`'s or
`implicitContinue`'s), so the stream is first flattened into a `Chain` of comment lines,
`...` suffixes and documents; `Chain`'s flag records whether a bare or a directive document
may come next.  Two chains from starts with one `skipSep` and both ending at the input's
end carry one event list, given `DocDet`: two bare documents from such starts, each
followed by the input's end or `[206]`, have one end up to separators and one trace.

`DocDet` is a hypothesis here, not a lemma.
-/

namespace L4YAML.Proofs.Serialization.TraceOf

@[expose] public section

open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)

/-! ## The document follow and the document step -/

/-- What sits behind a document, once separators are skipped: the input's end or `[206]`. -/
def DocFollow (q : SurfPos) : Prop := q.chars = [] ∨ (q.col = 0 ∧ SCForbidden ⟨q.chars, 0⟩)

/-- The document step: bare documents from starts with one `skipSep`, under the document
follow, have one end up to separators and one trace. -/
def DocDet : Prop :=
  ∀ {s₁ s₂ m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}, skipSep s₁ = skipSep s₂ →
    TLBareDocument s₁ m₁ ev₁ → TLBareDocument s₂ m₂ ev₂ →
    DocFollow (skipSep m₁) → DocFollow (skipSep m₂) →
    skipSep m₁ = skipSep m₂ ∧ ev₁ = ev₂

/-! ## The stream as a chain -/

/-- A stream behind its prefix: comment lines, suffixes and documents.  The flag says a bare
or a directive document may come next (the start, or behind a `...`). -/
inductive Chain : Bool → SurfPos → SurfPos → List Event → Prop where
  | nil (b : Bool) (s : SurfPos) : Chain b s s []
  | skip (b : Bool) (s m s' : SurfPos) (ev : List Event) :
      SLComment s m → Chain b m s' ev → Chain b s s' ev
  | suffix (b : Bool) (s m s' : SurfPos) (e ev : List Event) :
      TLDocumentSuffix s m e → Chain true m s' ev → Chain b s s' (e ++ ev)
  | explicit (b : Bool) (s m s' : SurfPos) (e ev : List Event) :
      TLExplicitDocument s m e → Chain false m s' ev → Chain b s s' (e ++ ev)
  | doc (s m s' : SurfPos) (e ev : List Event) :
      TLAnyDocument s m e → Chain false m s' ev → Chain true s s' (e ++ ev)

lemma Chain.mono {b : Bool} {s s' : SurfPos} {ev : List Event} (h : Chain b s s' ev) :
    Chain true s s' ev := by
  induction h with
  | nil b s => exact .nil _ _
  | skip b s m s' ev hc _ ih => exact .skip _ _ _ _ _ hc ih
  | suffix b s m s' e ev hs ht _ => exact .suffix _ _ _ _ _ _ hs ht
  | explicit b s m s' e ev hs ht _ => exact .explicit _ _ _ _ _ _ hs ht
  | doc s m s' e ev hs ht _ => exact .doc _ _ _ _ _ hs ht

lemma Chain.comments {b : Bool} {a m s' : SurfPos} {ev : List Event} (h : GStar SLComment a m)
    (t : Chain b m s' ev) : Chain b a s' ev := by
  induction h with
  | nil => exact t
  | cons _ _ _ h₁ _ ih => exact .skip _ _ _ _ _ h₁ (ih t)

lemma Chain.suffixes {a m s' : SurfPos} {e ev : List Event} (h : TStar TLDocumentSuffix a m e)
    (t : Chain true m s' ev) : Chain true a s' (e ++ ev) := by
  induction h with
  | nil => exact t
  | cons _ _ _ _ _ h₁ _ ih => rw [List.append_assoc]; exact .suffix _ _ _ _ _ _ h₁ (ih t)

lemma Chain.suffixesF {a m s' : SurfPos} {e ev : List Event} (h : TStar TLDocumentSuffix a m e)
    (t : Chain false m s' ev) : Chain false a s' (e ++ ev) := by
  cases h with
  | nil => exact t
  | cons _ _ _ _ _ h₁ h₂ =>
    rw [List.append_assoc]; exact .suffix _ _ _ _ _ _ h₁ (Chain.suffixes h₂ t.mono)

lemma Chain.plusF {a m s' : SurfPos} {e ev : List Event} (h : TPlus TLDocumentSuffix a m e)
    (t : Chain true m s' ev) : Chain false a s' (e ++ ev) := by
  cases h with
  | mk _ _ _ _ _ h₁ h₂ => rw [List.append_assoc]; exact .suffix _ _ _ _ _ _ h₁ (Chain.suffixes h₂ t)

lemma Chain.optAny {a m s' : SurfPos} {e ev : List Event} (h : TOpt TLAnyDocument a m e)
    (t : Chain false m s' ev) : Chain true a s' (e ++ ev) := by
  cases h with
  | none => exact t.mono
  | some _ _ _ h => exact .doc _ _ _ _ _ h t

lemma Chain.optExplicit {a m s' : SurfPos} {e ev : List Event}
    (h : TOpt TLExplicitDocument a m e) (t : Chain false m s' ev) :
    Chain false a s' (e ++ ev) := by
  cases h with
  | none => exact t
  | some _ _ _ h => exact .explicit _ _ _ _ _ _ h t

/-- A stream, continued by anything that may follow a document, is a chain behind its prefix. -/
lemma stream_chain {s s' : SurfPos} {ev : List Event} (h : TLYamlStream s s' ev) :
    ∃ s₀, SLDocumentPrefix s s₀ ∧
      ∀ {s'' : SurfPos} {ev' : List Event}, Chain false s' s'' ev' →
        Chain true s₀ s'' (ev ++ ev') := by
  induction h with
  | single s s₁ s₂ s' e₁ e₂ hp ho hs =>
    refine ⟨s₁, hp, fun t => ?_⟩
    rw [List.append_assoc]
    exact Chain.optAny ho (Chain.suffixesF hs t)
  | suffixContinue s s₁ s₂ s₃ s₄ s' e₀ e₁ e₂ e₃ _ hp hc ho hs ih =>
    obtain ⟨s₀, hpre, k⟩ := ih
    refine ⟨s₀, hpre, fun t => ?_⟩
    have := k (Chain.plusF hp (Chain.comments hc (Chain.optAny ho (Chain.suffixesF hs t))))
    simpa [List.append_assoc] using this
  | implicitContinue s s₁ s₂ s₃ s' e₀ e₁ e₂ _ hc ho hs ih =>
    obtain ⟨s₀, hpre, k⟩ := ih
    refine ⟨s₀, hpre, fun t => ?_⟩
    have := k (Chain.comments hc (Chain.optExplicit ho (Chain.suffixesF hs t)))
    simpa [List.append_assoc] using this

/-! ## Where the pieces start -/

lemma sepHead_follower {rest : List Char} {col : Nat} (h : SepHead ⟨rest, col⟩) (hc : 1 ≤ col) :
    isMarkerFollower rest := by
  cases rest with
  | nil => trivial
  | cons d r =>
    simp only [SepHead] at h
    rcases h with rfl | rfl | rfl | rfl | ⟨-, h0⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · omega

lemma comments_sepHead' {a m : SurfPos} (h : SSLComments a m) (hc : 1 ≤ a.col) : SepHead a := by
  rcases sslComments_shape' h with ⟨-, h0⟩ | hh
  · omega
  · exact hh

lemma body_cases {r m : SurfPos} {ev : List Event} (h : TLExplicitBody r m ev) :
    TLBareDocument r m ev ∨ (SSLComments r m ∧ ev = []) := by
  unfold TLExplicitBody at h
  cases h with
  | left _ _ _ h => exact Or.inl h
  | right _ _ _ h =>
    cases h with
    | mk _ _ _ _ _ hl hr =>
      obtain ⟨hg, rfl⟩ := hl
      obtain ⟨hc, rfl⟩ := hr
      cases hg
      exact Or.inr ⟨hc, rfl⟩

lemma body_sepHead {r m : SurfPos} {ev : List Event} (h : TLExplicitBody r m ev)
    (hc : 1 ≤ r.col) : SepHead r := by
  rcases body_cases h with h | ⟨h, -⟩
  · cases h with
    | mk _ _ _ hn _ => exact node_sepHead hn hc
  · exact comments_sepHead' h hc

lemma suffix_at {s m : SurfPos} {e : List Event} (h : TLDocumentSuffix s m e) :
    ∃ rest, s = ⟨'.' :: '.' :: '.' :: rest, 0⟩ ∧ e = [.endDocument] ∧
      SSLComments ⟨rest, 3⟩ m ∧ isMarkerFollower rest := by
  cases h with
  | mk _ _ _ hd hc =>
    cases hd with
    | mk rest =>
      exact ⟨rest, rfl, rfl, hc, sepHead_follower (comments_sepHead' hc (by simp)) (by simp)⟩

lemma explicit_at {s m : SurfPos} {e : List Event} (h : TLExplicitDocument s m e) :
    ∃ rest ev, s = ⟨'-' :: '-' :: '-' :: rest, 0⟩ ∧ e = .beginDocument :: ev ∧
      TLExplicitBody ⟨rest, 3⟩ m ev ∧ isMarkerFollower rest := by
  cases h with
  | withContent _ _ _ ev hd hb =>
    cases hd with
    | mk rest =>
      exact ⟨rest, ev, rfl, rfl, hb, sepHead_follower (body_sepHead hb (by simp)) (by simp)⟩

lemma follow_self {p : SurfPos} (f : DocFollow p) : skipSep p = p ∧ SSLComments p p := by
  obtain ⟨chars, col⟩ := p
  rcases f with h | ⟨h0, hf⟩
  · simp only at h; subst h
    exact ⟨rfl, .withComment _ _ _ (.noSep _ _ (.eof col)) (.nil _)⟩
  · simp only at h0; subst h0
    refine ⟨?_, .startOfLine chars _ (.nil _)⟩
    cases hf <;> simp [skipSep, skip]

/-- A bare document in front of the document follow is empty. -/
lemma bare_of_follow (hD : DocDet) {s m : SurfPos} {ev : List Event} (h : TLBareDocument s m ev)
    (f₀ : DocFollow (skipSep s)) (f : DocFollow (skipSep m)) :
    skipSep m = skipSep s ∧ ev = [] := by
  obtain ⟨hid, hc⟩ := follow_self f₀
  have e := hD (s₂ := skipSep s) hid.symm h
    (.mk _ _ _ (.emptyNode 0 .blockIn _ _ hc) (fun _ _ _ hlt _ => by omega)) f
    (by rw [hid]; exact f₀)
  rw [hid] at e
  exact e

lemma chain_follow {b : Bool} {s f : SurfPos} {ev : List Event} (h : Chain b s f ev)
    (hb : b = false) (hf : f.chars = []) : DocFollow (skipSep s) := by
  induction h with
  | nil b s =>
    obtain ⟨cs, col⟩ := s
    simp only at hf; subst hf
    exact Or.inl rfl
  | skip b s m s' ev hc _ ih => rw [slComment_skip hc]; exact ih hb hf
  | suffix b s m s' e ev hs _ _ =>
    obtain ⟨rest, rfl, -, -, hfol⟩ := suffix_at hs
    exact Or.inr ⟨by simp [skipSep, skip], by simpa [skipSep, skip] using SCForbidden.documentEnd rest hfol⟩
  | explicit b s m s' e ev hs _ _ =>
    obtain ⟨rest, ev₀, rfl, -, -, hfol⟩ := explicit_at hs
    exact Or.inr ⟨by simp [skipSep, skip], by simpa [skipSep, skip] using SCForbidden.directivesEnd rest hfol⟩
  | doc => cases hb

/-! ## A node's first character -/

/-- The first character of a block node that is not empty: an `ns-char`, not `#`, not `%`. -/
def NodeP (ch : Char) (r : List Char) : Prop := NsP ch r ∧ ch ≠ '%'

lemma Hd.and {P Q : Char → List Char → Prop} {s : SurfPos} (h₁ : Hd P s) (h₂ : Hd Q s) :
    Hd (fun ch r => P ch r ∧ Q ch r) s := by
  obtain ⟨ch, rest, col, rfl, p⟩ := h₁
  obtain ⟨ch', rest', col', e, q⟩ := h₂
  cases e; exact ⟨_, _, _, rfl, p, q⟩

lemma contentHead_pct {c : YamlContext} {s : SurfPos} (h : ContentHead c s) :
    Hd (fun ch _ => ch ≠ '%') s := by
  obtain ⟨chars, col⟩ := s
  cases chars with
  | nil => simp [ContentHead] at h
  | cons ch rest =>
    refine ⟨ch, rest, col, rfl, ?_⟩
    rintro rfl
    simp only [ContentHead] at h
    rcases h with ⟨-, hi⟩ | ⟨hc, -⟩ | h | h | h | h
    · exact hi (by simp [isIndicatorProp])
    · rcases hc with h | h | h <;> exact absurd h (by decide)
    all_goals exact absurd h (by decide)

lemma flowNode_nodeP {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowNode n c s m ev) : Hd NodeP s := by
  have hn := (flowNode_head h).mono fun _ _ => flowP_ns
  refine (hn.and ?_)
  cases h with
  | alias _ _ _ _ _ ha =>
    obtain ⟨r, cl, rfl⟩ := alias_head ha.1
    exact ⟨_, _, _, rfl, (by decide : ('*' : Char) ≠ '%')⟩
  | content _ _ _ _ _ hc => exact contentHead_pct (content_head hc)
  | propsContent _ _ _ _ _ _ _ _ hp _ _ =>
    exact (props_hd hp).mono fun _ _ h => by rcases h with rfl | rfl <;> decide
  | propsEmpty _ _ _ _ _ hp =>
    exact (props_hd hp).mono fun _ _ h => by rcases h with rfl | rfl <;> decide

lemma mapEntry_nodeP {k : Nat} {x m : SurfPos} {ev : List Event} (h : TBlockMapEntry k x m ev) :
    Hd NodeP x := by
  rcases entry_cases h with hh | ⟨u, ev₁, hk, -⟩
  · exact hh.mono fun _ _ h => by
      rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact ⟨⟨by decide, by decide⟩, by decide⟩
  · obtain ⟨m', hn, -⟩ := key_flowNode (n := 0) hk
    exact flowNode_nodeP hn

lemma body_nodeP {n : Nat} {c : YamlContext} {len : Nat} {Q m : SurfPos} {ev : List Event}
    (h : Body n c len Q m ev) : Hd NodeP Q := by
  rcases h with ⟨-, b, -⟩ | ⟨k, s₂, -, -, i, e⟩ | ⟨k, s₂, -, -, i, e⟩
  · exact (scl_head b).mono fun _ _ h => by
      rcases h with rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by decide⟩
  · exact (seq_head_at i e).mono fun _ _ h => by
      obtain ⟨rfl, -⟩ := h; exact ⟨⟨by decide, by decide⟩, by decide⟩
  · obtain ⟨_, _, he⟩ := map_entry_at i e
    exact mapEntry_nodeP he

lemma propP_nodeP {ch : Char} {r : List Char} (h : PropP ch r) : NodeP ch r := by
  rcases h with rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by decide⟩

/-- A top-level block node is empty, or its first character is `NodeP`. -/
lemma node_hd {c : YamlContext} {s m : SurfPos} {ev : List Event} (h : TBlockNode 0 c s m ev) :
    (SSLComments s m ∧ ev = []) ∨ Hd NodeP (skipSep s) := by
  rcases node_shape (Nat.zero_le _) h with h | ⟨-, m₀, hn, -⟩ | b | ⟨-, P, e₁, e₂, p, -⟩
  · exact Or.inl h
  · exact Or.inr (flowNode_nodeP hn)
  · exact Or.inr (body_nodeP b)
  · exact Or.inr ((props_hd p).mono fun _ _ => propP_nodeP)

lemma bare_hd {s m : SurfPos} {ev : List Event} (h : TLBareDocument s m ev) :
    (skipSep m = skipSep s ∧ ev = []) ∨ Hd NodeP (skipSep s) := by
  cases h with
  | mk _ _ _ hn _ =>
    rcases node_hd hn with ⟨hc, rfl⟩ | hh
    · exact Or.inl ⟨(sslComments_skip hc).symm, rfl⟩
    · exact Or.inr hh

/-! ## A directive is one line -/

/-- `b` is behind `a` on `a`'s line: reading on inside a comment lands at one place. -/
def Inl (a b : SurfPos) : Prop :=
  skip true a.chars a.col = skip true b.chars b.col ∧ a.col ≤ b.col

lemma Inl.refl (a : SurfPos) : Inl a a := ⟨rfl, Nat.le_refl _⟩

lemma Inl.trans {a b c : SurfPos} (h₁ : Inl a b) (h₂ : Inl b c) : Inl a c :=
  ⟨h₁.1.trans h₂.1, Nat.le_trans h₁.2 h₂.2⟩

lemma inl_gchar {p : Char → Prop} (hp : ∀ c, p c → ¬ (c = '\n' ∨ c = '\r')) {a b : SurfPos}
    (h : GChar p a b) : Inl a b := by
  cases h with
  | mk c rest col h => exact ⟨by simp [skip, hp c h], by simp⟩

lemma inl_white {a b : SurfPos} (h : SSWhite a b) : Inl a b := by
  cases h <;> exact ⟨by simp [skip], by simp⟩

lemma inl_star {R : SurfPos → SurfPos → Prop} (f : ∀ a b, R a b → Inl a b) {a b : SurfPos}
    (h : GStar R a b) : Inl a b := by
  induction h with
  | nil => exact Inl.refl _
  | cons _ _ _ h₁ _ ih => exact (f _ _ h₁).trans ih

lemma inl_plus {R : SurfPos → SurfPos → Prop} (f : ∀ a b, R a b → Inl a b) {a b : SurfPos}
    (h : GPlus R a b) : Inl a b := by
  cases h with
  | mk _ _ h₁ h₂ => exact (f _ _ h₁).trans (inl_star f h₂)

lemma inl_commentChar {a b : SurfPos} (h : SCommentChar a b) : Inl a b := by
  obtain ⟨c, rest, col, hc⟩ := h
  have hnb : ¬(c = '\n' ∨ c = '\r') := by
    intro hc'
    apply hc
    rcases hc' with h | h <;> simp [h, isLineBreakProp, isLineFeedProp, isCarriageReturnProp]
  exact ⟨by simp [skip, hnb], by simp⟩

lemma sbcomment_mode {z w : SurfPos} (h : SBComment z w) :
    skipSep w = skip true z.chars z.col := by
  cases h with
  | «break» _ _ hb => cases hb <;> simp [skipSep, skip]
  | eof => rfl

/-- Behind text on a line, `[79]` ends where comment-mode reading from its start lands. -/
lemma comments_mode {b x : SurfPos} (h : SSLComments b x) (hc : 1 ≤ b.col) :
    skipSep x = skip true b.chars b.col := by
  cases h with
  | withComment _ s₁ _ h₁ h₂ =>
    rw [← gstar_slComment_skip h₂]
    cases h₁ with
    | withSep =>
      rename_i y z hs ho hb
      have hy : Inl b y := by
        cases hs with
        | whites _ _ hw => exact inl_plus (fun _ _ => inl_white) hw
        | startOfLine => exact Inl.refl _
      rw [hy.1, sbcomment_mode hb]
      cases ho with
      | none => rfl
      | some _ ht =>
        cases ht with
        | mk rest col _ hstar =>
          rw [← (inl_star (fun _ _ => inl_commentChar) hstar).1]
          simp [skip]
    | noSep =>
      rename_i hb
      exact sbcomment_mode hb
  | startOfLine => simp at hc

lemma digit_nb (c : Char) (h : isNsDecDigit c) : ¬ (c = '\n' ∨ c = '\r') := by
  rintro (rfl | rfl) <;> exact absurd h (by unfold isNsDecDigit; decide)

lemma handle_nb (c : Char) (h : isWordCharProp c ∨ c = '!') : ¬ (c = '\n' ∨ c = '\r') := by
  rintro (rfl | rfl) <;> revert h <;> decide

lemma uri_nb (c : Char) (h : isUriCharProp c) : ¬ (c = '\n' ∨ c = '\r') := by
  rintro (rfl | rfl) <;> revert h <;> decide

lemma ns_nb (c : Char) (h : isNsChar c) : ¬ (c = '\n' ∨ c = '\r') := (nsChar_facts h).2

/-- A directive's end, up to separators, is a function of its start. -/
lemma directive_end {s x : SurfPos} (h : SLDirective s x) :
    skipSep x = skip true s.chars s.col := by
  cases h with
  | yaml rest col s₁ s₂ s₃ s₄ _ _ hw hd₁ hdot hd₂ hc =>
    have hi : Inl ⟨rest, col + 5⟩ s₄ :=
      (inl_star (fun _ _ => inl_white) hw).trans
        ((inl_plus (fun _ _ => inl_gchar digit_nb) hd₁).trans
          ((by cases hdot; exact ⟨by simp [skip], by simp⟩ : Inl s₂ s₃).trans
            (inl_plus (fun _ _ => inl_gchar digit_nb) hd₂)))
    rw [comments_mode hc (by have := hi.2; simp at this; omega), ← hi.1]
    simp [skip]
  | tag rest col s₁ s₂ s₃ s₄ _ _ hw hh _ _ hw₂ hu hc _ =>
    have hi : Inl ⟨rest, col + 4⟩ s₄ :=
      (inl_star (fun _ _ => inl_white) hw).trans
        ((inl_star (fun _ _ => inl_gchar handle_nb) hh).trans
          ((inl_star (fun _ _ => inl_white) hw₂).trans
            (inl_star (fun _ _ => inl_gchar uri_nb) hu)))
    rw [comments_mode hc (by have := hi.2; simp at this; omega), ← hi.1]
    simp [skip]
  | reserved rest col s₀ s₁ _ hn _ _ _ hcc hc =>
    have hi : Inl ⟨rest, col + 1⟩ s₁ :=
      (inl_star (fun _ _ => inl_gchar ns_nb) hn).trans
        (inl_star (fun _ _ => inl_commentChar) hcc)
    rw [comments_mode hc (by have := hi.2; simp at this; omega), ← hi.1]
    simp [skip]

lemma directive_head {s x : SurfPos} (h : SLDirective s x) :
    Hd (fun ch _ => ch = '%') s := by
  cases h <;> exact ⟨_, _, _, rfl, rfl⟩

lemma tstar_map {P Q : TRel} (f : ∀ a b e, P a b e → Q a b e) {a b : SurfPos} {e : List Event}
    (h : TStar P a b e) : TStar Q a b e := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ _ _ h₁ _ ih => exact .cons _ _ _ _ _ (f _ _ _ h₁) ih

lemma tstar_append {P : TRel} {a b c : SurfPos} {e₁ e₂ : List Event} (h₁ : TStar P a b e₁)
    (h₂ : TStar P b c e₂) : TStar P a c (e₁ ++ e₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons _ _ _ _ _ h _ ih => rw [List.append_assoc]; exact .cons _ _ _ _ _ h (ih h₂)

lemma run_star {s a : SurfPos} {e : List Event} (h : TLDirectiveRun s a e) :
    TStar TLDirective s a e ∧ Hd (fun ch _ => ch = '%') s := by
  cases h with
  | plain _ _ _ hp =>
    cases hp with
    | mk _ _ _ _ _ h₁ h₂ =>
      exact ⟨.cons _ _ _ _ _ h₁.1 (tstar_map (fun _ _ _ h => h.1) h₂), directive_head h₁.1.1⟩
  | yaml _ x y _ e₁ e₂ e₃ h₁ hy h₃ =>
    refine ⟨?_, ?_⟩
    · rw [List.append_assoc]
      exact tstar_append (tstar_map (fun _ _ _ h => h.1) h₁)
        (.cons _ _ _ _ _ hy.1 (tstar_map (fun _ _ _ h => h.1) h₃))
    · cases h₁ with
      | nil => exact directive_head hy.1.1
      | cons _ _ _ _ _ h _ => exact directive_head h.1.1

lemma pct_dash_stop {x : SurfPos} (h : Hd (fun ch _ => ch = '%' ∨ ch = '-') x) : skipSep x = x := by
  obtain ⟨ch, rest, col, rfl, h | h⟩ := h <;> subst h <;> simp [skipSep, skip]

lemma dirs_head {x a : SurfPos} {e : List Event} (h : TStar TLDirective x a e)
    (ha : Hd (fun ch _ => ch = '-') a) : Hd (fun ch _ => ch = '%' ∨ ch = '-') x := by
  cases h with
  | nil => exact ha.mono fun _ _ => Or.inr
  | cons _ _ _ _ _ h _ => exact (directive_head h.1).mono fun _ _ => Or.inl

/-- A run of directives in front of `---` is read one way. -/
lemma dirs_det {s a a' : SurfPos} {e e' : List Event} (h : TStar TLDirective s a e)
    (h' : TStar TLDirective s a' e') (ha : Hd (fun ch _ => ch = '-') a)
    (ha' : Hd (fun ch _ => ch = '-') a') : a = a' ∧ e = e' := by
  induction h generalizing a' e' with
  | nil =>
    cases h' with
    | nil => exact ⟨rfl, rfl⟩
    | cons _ _ _ _ _ hd _ =>
      exact (ha.clash (directive_head hd.1) fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
  | cons s x a e₁ e₂ hd hrest ih =>
    cases h' with
    | nil =>
      exact (ha'.clash (directive_head hd.1) fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
    | cons _ x' _ e₁' e₂' hd' hrest' =>
      have ex : x = x' := by
        rw [← pct_dash_stop (dirs_head hrest ha), ← pct_dash_stop (dirs_head hrest' ha'),
          directive_end hd.1, directive_end hd'.1]
      subst ex
      obtain ⟨rfl, rfl⟩ := ih hrest' ha ha'
      rw [hd.2, hd'.2]
      exact ⟨rfl, rfl⟩

/-! ## The explicit body and the directive document -/

lemma explicitBody_det (hD : DocDet) {r m₁ m₂ : SurfPos} {e₁ e₂ : List Event}
    (h₁ : TLExplicitBody r m₁ e₁) (h₂ : TLExplicitBody r m₂ e₂)
    (f₁ : DocFollow (skipSep m₁)) (f₂ : DocFollow (skipSep m₂)) :
    skipSep m₁ = skipSep m₂ ∧ e₁ = e₂ := by
  rcases body_cases h₁ with h₁ | ⟨c₁, rfl⟩ <;> rcases body_cases h₂ with h₂ | ⟨c₂, rfl⟩
  · exact hD rfl h₁ h₂ f₁ f₂
  · have e := sslComments_skip c₂
    obtain ⟨em, rfl⟩ := bare_of_follow hD h₁ (by rw [e]; exact f₂) f₁
    exact ⟨em.trans e, rfl⟩
  · have e := sslComments_skip c₁
    obtain ⟨em, rfl⟩ := bare_of_follow hD h₂ (by rw [e]; exact f₁) f₂
    exact ⟨(em.trans e).symm, rfl⟩
  · exact ⟨(sslComments_skip c₁).symm.trans (sslComments_skip c₂), rfl⟩

lemma dirDoc_det (hD : DocDet) {s m₁ m₂ : SurfPos} {e₁ e₂ : List Event}
    (h₁ : TLDirectiveDocument s m₁ e₁) (h₂ : TLDirectiveDocument s m₂ e₂)
    (f₁ : DocFollow (skipSep m₁)) (f₂ : DocFollow (skipSep m₂)) :
    skipSep m₁ = skipSep m₂ ∧ e₁ = e₂ := by
  cases h₁ with
  | mk _ a b _ evD ev hr hd hb =>
    cases h₂ with
    | mk _ a' b' _ evD' ev' hr' hd' hb' =>
      have ha : Hd (fun ch _ => ch = '-') a := by cases hd; exact ⟨_, _, _, rfl, rfl⟩
      have ha' : Hd (fun ch _ => ch = '-') a' := by cases hd'; exact ⟨_, _, _, rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := dirs_det (run_star hr).1 (run_star hr').1 ha ha'
      cases hd; cases hd'
      obtain ⟨em, rfl⟩ := explicitBody_det hD hb hb' f₁ f₂
      exact ⟨em, rfl⟩

/-! ## The first piece of a chain -/

lemma suffix_hd {p m : SurfPos} {e : List Event} (h : TLDocumentSuffix p m e) :
    DocFollow p ∧ Hd (fun ch _ => ch = '.') p := by
  obtain ⟨rest, rfl, -, -, hfol⟩ := suffix_at h
  exact ⟨Or.inr ⟨rfl, .documentEnd rest hfol⟩, _, _, _, rfl, rfl⟩

lemma explicit_hd {p m : SurfPos} {e : List Event} (h : TLExplicitDocument p m e) :
    DocFollow p ∧ Hd (fun ch _ => ch = '-') p := by
  obtain ⟨rest, ev, rfl, -, -, hfol⟩ := explicit_at h
  exact ⟨Or.inr ⟨rfl, .directivesEnd rest hfol⟩, _, _, _, rfl, rfl⟩

lemma dirDoc_hd {p m : SurfPos} {e : List Event} (h : TLDirectiveDocument p m e) :
    Hd (fun ch _ => ch = '%') p := by
  cases h with
  | mk _ _ _ _ _ _ hr _ _ => exact (run_star hr).2

/-- The first piece of a chain that leaves an event or moves past `skipSep`: nothing, a
suffix, an explicit or a directive document at `p`, or a bare document that is not empty. -/
inductive Head (p f : SurfPos) (ev : List Event) : Prop where
  | done : p.chars = [] → ev = [] → Head p f ev
  | suffix (m : SurfPos) (e ev' : List Event) :
      TLDocumentSuffix p m e → Chain true m f ev' → ev = e ++ ev' → Head p f ev
  | explicit (m : SurfPos) (e ev' : List Event) :
      TLExplicitDocument p m e → Chain false m f ev' → ev = e ++ ev' → Head p f ev
  | directive (m : SurfPos) (e ev' : List Event) :
      TLDirectiveDocument p m e → Chain false m f ev' → ev = e ++ ev' → Head p f ev
  | bare (s m : SurfPos) (e ev' : List Event) :
      skipSep s = p → TLBareDocument s m e → Chain false m f ev' → ev = e ++ ev' →
      ¬ DocFollow p → Hd NodeP p → Head p f ev

lemma chain_head (hD : DocDet) {b : Bool} {s f : SurfPos} {ev : List Event}
    (h : Chain b s f ev) (hf : f.chars = []) : Head (skipSep s) f ev := by
  induction h with
  | nil b s =>
    refine .done ?_ rfl
    obtain ⟨cs, col⟩ := s
    simp only at hf; subst hf; rfl
  | skip b s m s' ev hc _ ih => rw [slComment_skip hc]; exact ih hf
  | suffix b s m s' e ev hs ht _ =>
    rw [(follow_self (suffix_hd hs).1).1]; exact .suffix m e ev hs ht rfl
  | explicit b s m s' e ev hs ht _ =>
    rw [(follow_self (explicit_hd hs).1).1]; exact .explicit m e ev hs ht rfl
  | doc s m s' e ev hd ht ih =>
    cases hd with
    | directive _ _ _ hdd =>
      rw [pct_dash_stop ((dirDoc_hd hdd).mono fun _ _ => Or.inl)]
      exact .directive m e ev hdd ht rfl
    | explicit _ _ _ hs =>
      rw [(follow_self (explicit_hd hs).1).1]; exact .explicit m e ev hs ht rfl
    | bare _ _ _ hb =>
      have fm := chain_follow ht rfl hf
      by_cases hfol : DocFollow (skipSep s)
      · obtain ⟨em, rfl⟩ := bare_of_follow hD hb hfol fm
        rw [← em]; simpa using ih hf
      · rcases bare_hd hb with ⟨em, rfl⟩ | hh
        · exact (hfol (em ▸ fm)).elim
        · exact .bare s m e ev rfl hb ht rfl hfol hh

/-! ## One event list -/

lemma explicit_step (hD : DocDet) {s m f : SurfPos} {e ev : List Event}
    (hs : TLExplicitDocument s m e) (ht : Chain false m f ev) (hf : f.chars = [])
    (ih : ∀ (b₂ : Bool) (s₂ f₂ : SurfPos) (ev₂ : List Event), Chain b₂ s₂ f₂ ev₂ →
      f₂.chars = [] → skipSep m = skipSep s₂ → ev = ev₂)
    {b₂ : Bool} {s₂ f₂ : SurfPos} {ev₂ : List Event} (h₂ : Chain b₂ s₂ f₂ ev₂)
    (hf₂ : f₂.chars = []) (e' : skipSep s = skipSep s₂) : e ++ ev = ev₂ := by
  obtain ⟨hfol, hhd⟩ := explicit_hd hs
  have H := chain_head hD h₂ hf₂
  rw [← e', (follow_self hfol).1] at H
  cases H with
  | done hp _ => exact (hhd.ne_nil hp).elim
  | suffix m₂ e₂ ev₂' hs₂ =>
    exact (hhd.clash (suffix_hd hs₂).2 fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
  | explicit m₂ e₂ ev₂' hs₂ ht₂ he =>
    obtain ⟨rest, ev₀, rfl, rfl, hb, -⟩ := explicit_at hs
    obtain ⟨rest₂, ev₀', eq, rfl, hb₂, -⟩ := explicit_at hs₂
    cases eq
    obtain ⟨em, rfl⟩ := explicitBody_det hD hb hb₂ (chain_follow ht rfl hf) (chain_follow ht₂ rfl hf₂)
    rw [he, ih _ _ _ _ ht₂ hf₂ em]
  | directive m₂ e₂ ev₂' hs₂ =>
    exact (hhd.clash (dirDoc_hd hs₂) fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
  | bare _ _ _ _ _ _ _ _ hnf _ => exact (hnf hfol).elim

/-- Two chains from starts with one `skipSep`, both to the input's end, carry one event list. -/
lemma chain_unique (hD : DocDet) {b₁ : Bool} {s₁ f₁ : SurfPos} {ev₁ : List Event}
    (h₁ : Chain b₁ s₁ f₁ ev₁) (hf₁ : f₁.chars = []) :
    ∀ (b₂ : Bool) (s₂ f₂ : SurfPos) (ev₂ : List Event), Chain b₂ s₂ f₂ ev₂ → f₂.chars = [] →
      skipSep s₁ = skipSep s₂ → ev₁ = ev₂ := by
  induction h₁ with
  | nil b s =>
    intro b₂ s₂ f₂ ev₂ h₂ hf₂ e
    have hp : (skipSep s).chars = [] := by
      obtain ⟨cs, col⟩ := s
      simp only at hf₁; subst hf₁; rfl
    have H := chain_head hD h₂ hf₂
    rw [← e] at H
    cases H with
    | done _ h => exact h.symm
    | suffix m e' ev' hs => exact ((suffix_hd hs).2.ne_nil hp).elim
    | explicit m e' ev' hs => exact ((explicit_hd hs).2.ne_nil hp).elim
    | directive m e' ev' hs => exact ((dirDoc_hd hs).ne_nil hp).elim
    | bare _ _ _ _ _ _ _ _ _ hh => exact (hh.ne_nil hp).elim
  | skip b s m s' ev hc _ ih =>
    intro b₂ s₂ f₂ ev₂ h₂ hf₂ e
    exact ih hf₁ _ _ _ _ h₂ hf₂ (by rw [← slComment_skip hc]; exact e)
  | suffix b s m s' e₀ ev hs ht ih =>
    intro b₂ s₂ f₂ ev₂ h₂ hf₂ e
    obtain ⟨hfol, hhd⟩ := suffix_hd hs
    have H := chain_head hD h₂ hf₂
    rw [← e, (follow_self hfol).1] at H
    cases H with
    | done hp _ => exact (hhd.ne_nil hp).elim
    | suffix m₂ e₂ ev₂' hs₂ ht₂ he =>
      obtain ⟨rest, rfl, rfl, c₁, -⟩ := suffix_at hs
      obtain ⟨rest₂, eq, rfl, c₂, -⟩ := suffix_at hs₂
      cases eq
      rw [he, ih hf₁ _ _ _ _ ht₂ hf₂ ((sslComments_skip c₁).symm.trans (sslComments_skip c₂))]
    | explicit m₂ e₂ ev₂' hs₂ =>
      exact (hhd.clash (explicit_hd hs₂).2 fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
    | directive m₂ e₂ ev₂' hs₂ =>
      exact (hhd.clash (dirDoc_hd hs₂) fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
    | bare _ _ _ _ _ _ _ _ hnf _ => exact (hnf hfol).elim
  | explicit b s m s' e₀ ev hs ht ih =>
    intro b₂ s₂ f₂ ev₂ h₂ hf₂ e
    exact explicit_step hD hs ht hf₁ (ih hf₁) h₂ hf₂ e
  | doc s m s' e₀ ev hd ht ih =>
    intro b₂ s₂ f₂ ev₂ h₂ hf₂ e
    have fm := chain_follow ht rfl hf₁
    cases hd with
    | explicit _ _ _ hs => exact explicit_step hD hs ht hf₁ (ih hf₁) h₂ hf₂ e
    | directive _ _ _ hdd =>
      have hhd := dirDoc_hd hdd
      have H := chain_head hD h₂ hf₂
      rw [← e, pct_dash_stop (hhd.mono fun _ _ => Or.inl)] at H
      cases H with
      | done hp _ => exact (hhd.ne_nil hp).elim
      | suffix m₂ e₂ ev₂' hs₂ =>
        exact (hhd.clash (suffix_hd hs₂).2 fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
      | explicit m₂ e₂ ev₂' hs₂ =>
        exact (hhd.clash (explicit_hd hs₂).2 fun _ _ p q => absurd (p.symm.trans q) (by decide)).elim
      | directive m₂ e₂ ev₂' hs₂ ht₂ he =>
        obtain ⟨em, rfl⟩ := dirDoc_det hD hdd hs₂ fm (chain_follow ht₂ rfl hf₂)
        rw [he, ih hf₁ _ _ _ _ ht₂ hf₂ em]
      | bare _ _ _ _ _ _ _ _ _ hh => exact (hhd.clash hh fun _ _ p q => q.2 p).elim
    | bare _ _ _ hb =>
      by_cases hfol : DocFollow (skipSep s)
      · obtain ⟨em, rfl⟩ := bare_of_follow hD hb hfol fm
        simpa using ih hf₁ _ _ _ _ h₂ hf₂ (em.trans e)
      · rcases bare_hd hb with ⟨em, rfl⟩ | hh
        · exact (hfol (em ▸ fm)).elim
        · have H := chain_head hD h₂ hf₂
          rw [← e] at H
          cases H with
          | done hp _ => exact (hh.ne_nil hp).elim
          | suffix m₂ e₂ ev₂' hs₂ => exact (hfol (suffix_hd hs₂).1).elim
          | explicit m₂ e₂ ev₂' hs₂ => exact (hfol (explicit_hd hs₂).1).elim
          | directive m₂ e₂ ev₂' hs₂ =>
            exact ((dirDoc_hd hs₂).clash hh fun _ _ p q => q.2 p).elim
          | bare s' m₂ e₂ ev₂' es hb₂ ht₂ he =>
            obtain ⟨em, rfl⟩ := hD es.symm hb hb₂ fm (chain_follow ht₂ rfl hf₂)
            rw [he, ih hf₁ _ _ _ _ ht₂ hf₂ em]

/-! ## The stream -/

lemma chain_noBom (hD : DocDet) {b : Bool} {s f : SurfPos} {ev : List Event}
    (h : Chain b s f ev) (hf : f.chars = [])
    (hb : Hd (fun ch _ => ch = '\uFEFF') (skipSep s)) : False := by
  have key : ∀ {P : Char → List Char → Prop}, Hd P (skipSep s) →
      (∀ ch r, P ch r → ch ≠ '\uFEFF') → False :=
    fun h' f => hb.clash h' fun _ _ p q => f _ _ q p
  cases chain_head hD h hf with
  | done hp _ => exact hb.ne_nil hp
  | suffix m e ev' hs => exact key (suffix_hd hs).2 fun _ _ p => by rw [p]; decide
  | explicit m e ev' hs => exact key (explicit_hd hs).2 fun _ _ p => by rw [p]; decide
  | directive m e ev' hs => exact key (dirDoc_hd hs) fun _ _ p => by rw [p]; decide
  | bare _ _ _ _ _ _ _ _ _ hh => exact key hh fun _ _ p => p.1.1.2.2.2

/-- Two streams from one start to the input's end carry one event list. -/
lemma stream_unique (hD : DocDet) {s f₁ f₂ : SurfPos} {ev₁ ev₂ : List Event}
    (t₁ : TLYamlStream s f₁ ev₁) (t₂ : TLYamlStream s f₂ ev₂) (hf₁ : f₁.chars = [])
    (hf₂ : f₂.chars = []) : ev₁ = ev₂ := by
  obtain ⟨a₁, p₁, k₁⟩ := stream_chain t₁
  obtain ⟨a₂, p₂, k₂⟩ := stream_chain t₂
  have q₁ := k₁ (.nil false _)
  have q₂ := k₂ (.nil false _)
  rw [List.append_nil] at q₁ q₂
  have bom : ∀ {rest : List Char} {col : Nat} {a : SurfPos} {b : Bool} {f : SurfPos}
      {ev : List Event}, GStar SLComment ⟨'\uFEFF' :: rest, col⟩ a → Chain b a f ev →
      f.chars = [] → False := by
    intro rest col a b f ev hg hc hf
    refine chain_noBom hD hc hf ?_
    rw [← gstar_slComment_skip hg]
    exact ⟨'\uFEFF', rest, col, by simp +decide [skipSep, skip], rfl⟩
  refine chain_unique hD q₁ hf₁ _ _ _ _ q₂ hf₂ ?_
  cases p₁ with
  | comments _ _ g₁ =>
    cases p₂ with
    | comments _ _ g₂ => exact (gstar_slComment_skip g₁).symm.trans (gstar_slComment_skip g₂)
    | bom rest col _ g₂ => exact (bom g₁ q₁ hf₁).elim
  | bom rest col _ g₁ =>
    cases p₂ with
    | comments _ _ g₂ => exact (bom g₂ q₂ hf₂).elim
    | bom _ _ _ g₂ => exact (gstar_slComment_skip g₁).symm.trans (gstar_slComment_skip g₂)

/-- One trace per input, given the document step. -/
lemma traceOf_unique (hD : DocDet) {input : String} {ev₁ ev₂ : List Event}
    (h₁ : TraceOf input ev₁) (h₂ : TraceOf input ev₂) : ev₁ = ev₂ := by
  obtain ⟨-, c₁, t₁⟩ := h₁
  obtain ⟨-, c₂, t₂⟩ := h₂
  exact stream_unique hD t₁ t₂ rfl rfl

end

end L4YAML.Proofs.Serialization.TraceOf
