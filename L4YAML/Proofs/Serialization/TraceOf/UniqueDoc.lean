/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML.Proofs.Serialization.TraceOf.Truncate
public import L4YAML.Proofs.Serialization.TraceOf.UniqueStream

/-!
# The document step

Two bare documents from the same start, each in front of the end of input or a document marker,
end together with one trace (`docDet`).  The markers' lines agree because a bare document holds no
marker line; the text behind them is then cut away and `blockAllDet` reads the rest.
-/

namespace L4YAML.Proofs.Serialization.TraceOf

@[expose] public section

open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan

/-! ## The separator skip on a cut text -/

lemma skip_suffix (b : Bool) (cs : List Char) (col : Nat) : (skip b cs col).chars <:+ cs := by
  induction cs generalizing b col with
  | nil => cases b <;> simp [skip]
  | cons a cs ih =>
    cases b <;> simp only [skip] <;> repeat' split
    all_goals first
      | exact List.suffix_refl _
      | exact (ih _ _).trans (List.suffix_cons _ _)

/-- Where the skip does not move, it keeps the column. -/
lemma skip_stay (b : Bool) (cs : List Char) (col : Nat) :
    (skip b cs col).chars.length = cs.length → (skip b cs col).col = col := by
  cases cs with
  | nil => cases b <;> simp [skip]
  | cons a cs =>
    cases b <;> simp only [skip] <;> repeat' split
    all_goals first
      | exact fun _ => rfl
      | exact fun h => absurd h (Nat.ne_of_lt (Nat.lt_succ_of_le (skip_suffix _ cs _).length_le))

lemma skip_cut (B P : List Char) (c : Nat) : ∀ (A : List Char) (b : Bool) (col : Nat),
    skip b (A ++ B) col = ⟨P ++ B, c⟩ → skip b A col = ⟨P, c⟩ := by
  intro A
  induction A with
  | nil =>
    intro b col h
    simp only [List.nil_append] at h
    have s := skip_suffix b B col
    rw [h] at s
    have hl := s.length_le
    simp only [List.length_append] at hl
    have hP : P = [] := List.length_eq_zero_iff.mp (by omega)
    subst hP
    have := skip_stay b B col (by rw [h]; rfl)
    rw [h] at this
    simp only at this; subst this
    cases b <;> simp [skip]
  | cons a A ih =>
    intro b col
    cases b <;> simp only [List.cons_append, skip] <;> repeat' split
    all_goals first
      | exact ih _ _
      | (intro h
         simp only [SurfPos.mk.injEq] at h ⊢
         exact ⟨List.append_cancel_right (by simpa using h.1), h.2⟩)

/-- The skip does not pass a marker's first character at a line start. -/
lemma skip_pass {y : Char} {Y : List Char} (hy : y = '-' ∨ y = '.') : ∀ (X : List Char) (b : Bool)
    (col : Nat), X ≠ [] → (∀ x, X.getLast? = some x → x = '\n' ∨ x = '\r') →
    (skip b (X ++ y :: Y) col).chars.length < (y :: Y).length → False := by
  intro X
  induction X with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a X ih =>
    intro b col _ hl
    by_cases hX : X = []
    · subst hX
      rcases hl a rfl with rfl | rfl <;> rcases hy with rfl | rfl <;> cases b <;>
        simp [skip]
    · have ih' := fun b col => ih b col hX (fun x hx => hl x (by
        cases X with
        | nil => exact absurd rfl hX
        | cons _ _ => rw [List.getLast?_cons_cons]; exact hx))
      cases b <;> simp only [List.cons_append, skip] <;> repeat' split
      all_goals first
        | exact ih' _ _
        | (intro h; simp only [List.length_cons, List.length_append] at h; omega)

/-- A skip that lands on column 0 has passed a break, or started there. -/
lemma skip_col0 (Y : List Char) : ∀ (pre : List Char) (b : Bool) (col : Nat),
    skip b (pre ++ Y) col = ⟨Y, 0⟩ →
    (pre = [] ∧ col = 0) ∨ ∃ x, pre.getLast? = some x ∧ (x = '\n' ∨ x = '\r') := by
  intro pre
  induction pre with
  | nil =>
    intro b col h
    have := skip_stay b Y col (by rw [List.nil_append] at h; rw [h])
    rw [List.nil_append] at h; rw [h] at this
    exact Or.inl ⟨rfl, this.symm⟩
  | cons a pre ih =>
    intro b col h
    right
    have step : ∀ b' col', skip b' (pre ++ Y) col' = ⟨Y, 0⟩ →
        (col' = 0 → a = '\n' ∨ a = '\r') →
        ∃ x, (a :: pre).getLast? = some x ∧ (x = '\n' ∨ x = '\r') := by
      intro b' col' h' hc
      rcases ih b' col' h' with ⟨rfl, h0⟩ | ⟨x, hx, hb⟩
      · exact ⟨a, rfl, hc h0⟩
      · refine ⟨x, ?_, hb⟩
        cases pre with
        | nil => cases hx
        | cons _ _ => rw [List.getLast?_cons_cons]; exact hx
    have stop : (⟨a :: (pre ++ Y), col⟩ : SurfPos) = ⟨Y, 0⟩ → False := fun h' => by
      have := congrArg (fun p : SurfPos => p.chars.length) h'
      simp only [List.length_cons, List.length_append] at this; omega
    revert h
    cases b <;> simp only [List.cons_append, skip] <;> repeat' split
    all_goals first
      | exact fun h => (stop h).elim
      | exact fun h => step _ _ h (fun h0 => absurd h0 (Nat.succ_ne_zero _))
      | (rename_i hbr; exact fun h => step _ _ h (fun _ => hbr))

lemma skip_good {T : List Char} : ∀ (cs : List Char) (b : Bool) (col : Nat), cs <:+ T →
    Good T ⟨cs, col⟩ → Good T (skip b cs col) := by
  intro cs
  induction cs with
  | nil => intro b col _ g; cases b <;> simpa [skip] using g
  | cons a cs ih =>
    intro b col hs g
    have hs' := (List.suffix_cons a cs).trans hs
    cases b <;> simp only [skip] <;> repeat' split
    all_goals first
      | exact g
      | exact ih _ _ hs' (fun h0 => absurd h0 (Nat.succ_ne_zero _))
      | (rename_i hbr; exact ih _ _ hs' (good_after hs hbr))

lemma skipSep_cut {t : Nat} {x : SurfPos} (ht : t ≤ (skipSep x).chars.length) :
    skipSep (cut t x) = cut t (skipSep x) := by
  obtain ⟨cs, col⟩ := x
  have hs : (skipSep ⟨cs, col⟩).chars <:+ cs := skip_suffix _ _ _
  have hl := hs.length_le
  have e : cs = cs.take (cs.length - t) ++ cs.drop (cs.length - t) :=
    (List.take_append_drop _ _).symm
  have hB : (cs.drop (cs.length - t)).length = t := by rw [List.length_drop]; omega
  generalize cs.take (cs.length - t) = A at e
  generalize cs.drop (cs.length - t) = B at e hB
  subst e; subst hB
  obtain ⟨P, hP⟩ := suffix_split hs ht
  have h : skip false (A ++ B) col = ⟨P ++ B, (skipSep ⟨A ++ B, col⟩).col⟩ := by
    rw [← hP]; rfl
  have h2 := skip_cut B P _ A false col h
  have e1 : skipSep ⟨A ++ B, col⟩ = ⟨P ++ B, (skipSep ⟨A ++ B, col⟩).col⟩ := h
  rw [cut_app, e1, cut_app]
  exact h2

/-! ## Where a block node ends -/

/-- `m` is strictly behind `a`. -/
def Behind (a m : SurfPos) : Prop := m.chars <:+ a.chars ∧ m.chars.length < a.chars.length

lemma Behind.trans_suffix {a m m' : SurfPos} (h : Behind a m) (hs : m'.chars <:+ m.chars) :
    Behind a m' := ⟨hs.trans h.1, Nat.lt_of_le_of_lt hs.length_le h.2⟩

lemma Behind.of_suffix {a a' m : SurfPos} (h : Behind a' m) (hs : a'.chars <:+ a.chars) :
    Behind a m := ⟨h.1.trans hs, Nat.lt_of_lt_of_le h.2 hs.length_le⟩

lemma flowNode_behind {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event}
    (h : TFlowNode n c s m ev) : Behind s m := by
  refine ⟨tFlowNode_suffix h, ?_⟩
  cases h with
  | alias _ _ _ _ _ ha =>
    match ha.1 with
    | .mk rest col _ h0 _ =>
      have := (gplus_suffix (fun _ _ h => gchar_suffix h) h0).length_le
      simp only at this
      simp only [List.length_cons]; omega
  | content _ _ _ _ _ hc => exact content_len hc
  | propsContent _ _ _ _ _ _ _ _ hp hsep _ hc =>
    have := props_len hp; have := content_len hc
    have := (sSeparate_suffix hsep).length_le; omega
  | propsEmpty _ _ _ _ _ hp => exact props_len hp

lemma body_behind {n : Nat} {c : YamlContext} {len : Nat} {Q m : SurfPos} {ev : List Event}
    (h : Body n c len Q m ev) : Behind Q m := by
  rcases h with ⟨-, b, -⟩ | ⟨k, s₂, -, -, i, e⟩ | ⟨k, s₂, -, -, i, e⟩
  · rcases b with b | b
    · refine ⟨sclLiteral_suffix b, ?_⟩
      match b with
      | .mk _ _ rest col s₁ _ h0 h1 =>
        have := ((slLiteralContent_suffix h1).trans (scbBlockHeader_suffix h0)).length_le
        simp only at this
        simp only [List.length_cons]; omega
    · refine ⟨sclFolded_suffix b, ?_⟩
      match b with
      | .mk _ _ rest col s₁ _ h0 h1 =>
        have := ((slLiteralContent_suffix h1).trans (scbBlockHeader_suffix h0)).length_le
        simp only at this
        simp only [List.length_cons]; omega
  · cases e with
    | single _ _ s₁ s₂' _ _ _ hi hl _ hb =>
      cases sindent_det hi i
      exact ⟨(tBlockIndented_suffix hb).trans (glit_suffix hl),
        Nat.lt_of_le_of_lt (tBlockIndented_suffix hb).length_le (glit_len hl)⟩
    | cons _ _ s₁ s₂' s₃ _ _ _ hi hl _ hb ht =>
      cases sindent_det hi i
      have u := (tBlockSeqEntries_suffix ht).trans (tBlockIndented_suffix hb)
      exact ⟨u.trans (glit_suffix hl), Nat.lt_of_le_of_lt u.length_le (glit_len hl)⟩
  · cases e with
    | single _ _ s₁ _ _ hi he =>
      cases sindent_det hi i
      exact ⟨tBlockMapEntry_suffix he, mapEntry_len he⟩
    | cons _ _ s₁ s₂' _ _ _ hi he _ ht =>
      cases sindent_det hi i
      have u := tBlockMapEntries_suffix ht
      exact ⟨u.trans (tBlockMapEntry_suffix he), Nat.lt_of_le_of_lt u.length_le (mapEntry_len he)⟩

/-- A block node ends where its start's separators end, or strictly behind. -/
lemma node_end {n : Nat} {c : YamlContext} {s m : SurfPos} {ev : List Event} (hs : n ≤ s.col)
    (h : TBlockNode n c s m ev) : skipSep m = skipSep s ∨ Behind (skipSep s) m := by
  rcases node_shape hs h with ⟨hc, -⟩ | ⟨-, m₀, hn, hc⟩ | hb | ⟨-, P, e₁, e₂, hp, -, -, hb, -⟩
  · exact Or.inl (sslComments_skip hc).symm
  · exact Or.inr ((flowNode_behind hn).trans_suffix (sslComments_suffix hc))
  · exact Or.inr (body_behind hb)
  · exact Or.inr (((body_behind hb).of_suffix (skip_suffix _ _ _)).of_suffix (tprops_suffix hp))

lemma Body.mono {n : Nat} {c : YamlContext} {len len' : Nat} {Q m : SurfPos} {ev : List Event}
    (h : Body n c len Q m ev) (hl : len ≤ len') : Body n c len' Q m ev := by
  rcases h with h | ⟨k, s₂, c₂, l, i, e⟩ | ⟨k, s₂, c₂, l, i, e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨k, s₂, c₂, Nat.le_trans l hl, i, e⟩)
  · exact Or.inr (Or.inr ⟨k, s₂, c₂, Nat.le_trans l hl, i, e⟩)

/-- `bNode_step` for two starts with one separator end. -/
lemma bNode_two {n : Nat} {c : YamlContext} {s₁ s₂ m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event}
    (e : skipSep s₁ = skipSep s₂) (hs₁ : n ≤ s₁.col) (hs₂ : n ≤ s₂.col)
    (h₁ : TBlockNode n c s₁ m₁ ev₁) (h₂ : TBlockNode n c s₂ m₂ ev₂)
    (f₁ : NodeStop n c (skipSep m₁)) (f₂ : NodeStop n c (skipSep m₂)) :
    skipSep m₁ = skipSep m₂ ∧ ev₁ = ev₂ := by
  have HS : ∀ k (s : SurfPos), s.chars.length ≤ max s₁.chars.length s₂.chars.length →
      BSeqEntriesDet k s := fun k s _ => (blockAllDet s k).2.1
  have HM : ∀ k (s : SurfPos), s.chars.length ≤ max s₁.chars.length s₂.chars.length →
      BMapEntriesDet k s := fun k s _ => (blockAllDet s k).2.2.1
  have stop₁ : ∀ {m : SurfPos}, SSLComments s₁ m → NodeStop n c (skipSep m) →
      NodeStop n c (skipSep s₁) := fun hc f => by rw [sslComments_skip hc]; exact f
  have stop₂ : ∀ {m : SurfPos}, SSLComments s₂ m → NodeStop n c (skipSep m) →
      NodeStop n c (skipSep s₁) := fun hc f => by rw [e, sslComments_skip hc]; exact f
  have N₁ := node_shape hs₁ h₁
  have N₂ := node_shape hs₂ h₂
  unfold NodeShape at N₁ N₂
  rw [← e] at N₂
  rcases N₁ with ⟨c₁, rfl⟩ | ⟨l₁, m₀₁, n₁, c₁⟩ | b₁ | ⟨l₁, P₁, e₁, e₁', p₁, t₁, rfl, b₁, a₁⟩ <;>
    rcases N₂ with ⟨c₂, rfl⟩ | ⟨l₂, m₀₂, n₂, c₂⟩ | b₂ | ⟨l₂, P₂, e₂, e₂', p₂, t₂, rfl, b₂, a₂⟩
  · exact ⟨by rw [← sslComments_skip c₁, ← sslComments_skip c₂, e], rfl⟩
  · exact (bstop_absurd (nodeStop_bstop (stop₁ c₁ f₁)) (flowNode_head n₂).ne_nil l₂).elim
  · exact (body_not_stop b₂ (stop₁ c₁ f₁)).elim
  · exact (bstop_absurd (nodeStop_bstop (stop₁ c₁ f₁)) (props_hd p₂).ne_nil l₂).elim
  · exact (bstop_absurd (nodeStop_bstop (stop₂ c₂ f₂)) (flowNode_head n₁).ne_nil l₁).elim
  · obtain ⟨rfl, rfl⟩ := flowNode_det_end l₁ n₁ n₂ (Or.inl ⟨m₁, c₁, nodeStop_bstop f₁⟩)
      (Or.inl ⟨m₂, c₂, nodeStop_bstop f₂⟩)
    exact ⟨by rw [← sslComments_skip c₁, ← sslComments_skip c₂], rfl⟩
  · exact (body_vs_flow b₂ n₁ c₁ (nodeStop_bstop f₁) l₁).elim
  · exact (flow_vs_props l₁ n₁ c₁ f₁ p₂ t₂ b₂).elim
  · exact (body_not_stop b₁ (stop₂ c₂ f₂)).elim
  · exact (body_vs_flow b₁ n₂ c₂ (nodeStop_bstop f₂) l₂).elim
  · exact body_det HS HM (b₁.mono (Nat.le_max_left _ _)) (b₂.mono (Nat.le_max_right _ _)) f₁ f₂
  · exact (body_vs_props b₁ p₂ t₂ a₂).elim
  · exact (bstop_absurd (nodeStop_bstop (stop₂ c₂ f₂)) (props_hd p₁).ne_nil l₁).elim
  · exact (flow_vs_props l₂ n₂ c₂ f₂ p₁ t₁ b₁).elim
  · exact (body_vs_props b₂ p₁ t₁ a₁).elim
  · rcases props_two p₁ p₂ t₁ t₂ with ⟨rfl, rfl⟩ | ⟨-, h1'⟩ | ⟨-, h1'⟩
    · obtain ⟨e', rfl⟩ := body_det HS HM (b₁.mono (Nat.le_max_left _ _))
        (b₂.mono (Nat.le_max_right _ _)) f₁ f₂
      exact ⟨e', rfl⟩
    · obtain ⟨Pk, y, p, t, hw, hy, -⟩ := body_propKey b₁ (prop1_hd h1')
      cases prop1_det p h1' t t₂
      exact (after_clash a₂ hw hy (prop1_col h1')).elim
    · obtain ⟨Pk, y, p, t, hw, hy, -⟩ := body_propKey b₂ (prop1_hd h1')
      cases prop1_det p h1' t t₁
      exact (after_clash a₁ hw hy (prop1_col h1')).elim

/-! ## The document step -/

lemma getLast?_app {A B : List Char} (h : B ≠ []) : (A ++ B).getLast? = B.getLast? := by
  cases B with
  | nil => exact absurd rfl h
  | cons b B => simp [List.getLast?_append, List.getLast?_cons]

lemma pos_eta {q : SurfPos} (h : q.col = 0) : q = ⟨q.chars, 0⟩ := by
  cases q; simp only at h; rw [h]

lemma lineAt_last {t : Nat} {Z Y : List Char} (h : LineAt t (Z ++ Y)) (hY : Y.length = t)
    (h0 : 0 < t) (hZ : Z ≠ []) : ∃ b, Z.getLast? = some b ∧ (b = '\n' ∨ b = '\r') := by
  have hpos : 0 < Z.length := List.length_pos_iff.mpr hZ
  obtain ⟨b, hb, hbr⟩ := h h0 (by simp only [List.length_append]; omega)
  refine ⟨b, ?_, hbr⟩
  rw [List.getLast?_eq_getElem?, ← hb, List.getElem?_append_left (by
    simp only [List.length_append]; omega)]
  congr 1
  simp only [List.length_append]; omega

/-- The end of a bare document, read behind its separators, starts a line of its text. -/
lemma doc_lineAt {s m : SurfPos} {ev : List Event} (h : TBlockNode 0 .blockIn s m ev)
    (h0 : (skipSep m).col = 0) : LineAt (skipSep m).chars.length s.chars :=
  skip_good _ _ _ (tBlockNode_suffix h)
    (tBlockNode_ls h _ (List.suffix_refl _) (fun _ _ hlt => absurd hlt (Nat.lt_irrefl _))) h0

/-- A bare document does not run past the other's marker line. -/
lemma doc_len_le {s₁ s₂ m₁ m₂ : SurfPos} {ev₁ ev₂ : List Event} (e : skipSep s₁ = skipSep s₂)
    (h₁ : TBlockNode 0 .blockIn s₁ m₁ ev₁) (h₂ : TBlockNode 0 .blockIn s₂ m₂ ev₂)
    (F₂ : SForbiddenFree s₂ m₂) (f₁ : DocFollow (skipSep m₁)) :
    (skipSep m₁).chars.length ≤ (skipSep m₂).chars.length := by
  apply Nat.le_of_not_lt
  intro hlt
  have q1m : (skipSep m₁).chars <:+ m₁.chars := skip_suffix _ _ _
  have S1 : (skipSep s₁).chars <:+ s₁.chars := skip_suffix _ _ _
  have S2 : (skipSep s₁).chars <:+ s₂.chars := by rw [e]; exact skip_suffix _ _ _
  have N₁ := node_end (Nat.zero_le _) h₁
  have N₂ := node_end (Nat.zero_le _) h₂
  rw [← e] at N₂
  have F1 : (skipSep m₁).chars <:+ (skipSep s₁).chars := by
    rcases N₁ with h | h
    · rw [h]; exact List.suffix_refl _
    · exact q1m.trans h.1
  rcases f₁ with hnil | ⟨hcol, hforb⟩
  · rw [hnil] at hlt; exact Nat.not_lt_zero _ hlt
  have LA : LineAt (skipSep m₁).chars.length (skipSep s₁).chars := (doc_lineAt h₁ hcol).suffix S1
  obtain ⟨y, Y, hq, hy⟩ : ∃ y Y, (skipSep m₁).chars = y :: Y ∧ (y = '-' ∨ y = '.') := by
    generalize (skipSep m₁).chars = q at hforb
    cases hforb with
    | directivesEnd rest _ => exact ⟨_, _, rfl, Or.inl rfl⟩
    | documentEnd rest _ => exact ⟨_, _, rfl, Or.inr rfl⟩
  have hpos : 0 < (skipSep m₁).chars.length := by rw [hq]; simp
  rcases N₂ with h | ⟨hm₂, hlt₂⟩
  · rw [h] at hlt; exact absurd F1.length_le (Nat.not_le_of_lt hlt)
  by_cases hc : (skipSep m₁).chars.length ≤ m₂.chars.length
  · obtain ⟨X, hX⟩ := List.suffix_of_suffix_length_le F1 hm₂ hc
    obtain ⟨W, hW⟩ := hm₂
    have hsk : skipSep m₂ = skip false (X ++ y :: Y) m₂.col := by
      rw [← hq, hX]; rfl
    rw [hsk] at hlt
    by_cases hXn : X = []
    · subst hXn
      rcases hy with rfl | rfl <;> simp [skip, hq] at hlt
    · rw [← hW, ← hX, ← List.append_assoc] at LA
      obtain ⟨b, hb, hbr⟩ := lineAt_last LA rfl hpos (by simp [hXn])
      rw [getLast?_app hXn] at hb
      rw [hq] at hlt
      exact skip_pass hy X false _ hXn (fun x hx => by rw [hb] at hx; cases hx; exact hbr) hlt
  · obtain ⟨Z, hZ⟩ := F1
    obtain ⟨pre₂, hp₂⟩ := S2
    refine F₂ (pre₂ ++ Z) (skipSep m₁).chars (by rw [List.append_assoc, hZ, hp₂]) ?_ ?_ hforb
    · have := congrArg List.length hp₂
      have := congrArg List.length hZ
      simp only [List.length_append] at *
      omega
    · have brk : ∀ b : Char, (b = '\n' ∨ b = '\r') → isLineBreakProp b := fun b hb => by
        rcases hb with rfl | rfl <;>
          simp [isLineBreakProp, isLineFeedProp, isCarriageReturnProp]
      by_cases hZn : Z = []
      · subst hZn
        simp only [List.nil_append] at hZ
        rcases N₁ with h | ⟨-, hl⟩
        · have hS : skipSep s₂ = ⟨(skipSep m₁).chars, 0⟩ := by
            rw [← e, ← h]; exact pos_eta hcol
          have this : skip false s₂.chars s₂.col = ⟨(skipSep m₁).chars, 0⟩ := hS
          rw [← hp₂, ← hZ] at this
          rcases skip_col0 _ _ _ _ this with ⟨rfl, h0⟩ | ⟨x, hx, hb⟩
          · exact Or.inl ⟨rfl, h0⟩
          · exact Or.inr ⟨x, by simpa using hx, brk x hb⟩
        · have := q1m.length_le; rw [hZ] at this; omega
      · rw [← hZ] at LA
        obtain ⟨b, hb, hbr⟩ := lineAt_last LA rfl hpos hZn
        exact Or.inr ⟨b, by rw [getLast?_app hZn]; exact hb, brk b hbr⟩

/-- **The document step.**  Two bare documents from one start, each in front of the end of input or
    a marker line, end together with one trace. -/
lemma docDet : DocDet := by
  intro s₁ s₂ m₁ m₂ ev₁ ev₂ e d₁ d₂ f₁ f₂
  cases d₁ with
  | mk _ _ _ h₁ F₁ =>
  cases d₂ with
  | mk _ _ _ h₂ F₂ =>
  have le₁ := doc_len_le e h₁ h₂ F₂ f₁
  have le₂ := doc_len_le e.symm h₂ h₁ F₁ f₂
  have hlen : (skipSep m₁).chars.length = (skipSep m₂).chars.length := Nat.le_antisymm le₁ le₂
  have suf : ∀ {s m : SurfPos} {ev : List Event}, TBlockNode 0 .blockIn s m ev →
      (skipSep m).chars <:+ (skipSep s).chars := fun {s m ev} h => by
    rcases node_end (Nat.zero_le _) h with h' | h'
    · rw [h']; exact List.suffix_refl _
    · exact (skip_suffix _ _ _).trans h'.1
  have u₁ := suf h₁
  have u₂ := suf h₂
  rw [← e] at u₂
  have hch : (skipSep m₁).chars = (skipSep m₂).chars :=
    (List.suffix_of_suffix_length_le u₁ u₂ (Nat.le_of_eq hlen)).eq_of_length hlen
  have la : ∀ {s m : SurfPos} {ev : List Event}, TBlockNode 0 .blockIn s m ev →
      DocFollow (skipSep m) → LineAt (skipSep m).chars.length s.chars := fun {s m ev} h f => by
    rcases f with hnil | ⟨hcol, -⟩
    · rw [hnil]; exact fun h0 => absurd h0 (Nat.lt_irrefl _)
    · exact doc_lineAt h hcol
  have c₁ := tBlockNode_cut h₁
    (show (skipSep m₁).chars.length ≤ m₁.chars.length from (skip_suffix _ _ _).length_le) (la h₁ f₁)
  have c₂ := tBlockNode_cut h₂
    (show (skipSep m₂).chars.length ≤ m₂.chars.length from (skip_suffix _ _ _).length_le) (la h₂ f₂)
  rw [← hlen] at c₂
  have es : skipSep (cut (skipSep m₁).chars.length s₁) = skipSep (cut (skipSep m₁).chars.length s₂) := by
    rw [skipSep_cut u₁.length_le, skipSep_cut (by rw [← e]; exact u₁.length_le), e]
  have k₁ : skipSep (cut (skipSep m₁).chars.length m₁) = cut (skipSep m₁).chars.length (skipSep m₁) :=
    skipSep_cut (Nat.le_refl _)
  have k₂ : skipSep (cut (skipSep m₁).chars.length m₂) = cut (skipSep m₁).chars.length (skipSep m₂) :=
    skipSep_cut (Nat.le_of_eq hlen)
  have nil₁ : (cut (skipSep m₁).chars.length (skipSep m₁)).chars = [] := by simp [cut]
  have nil₂ : (cut (skipSep m₁).chars.length (skipSep m₂)).chars = [] := by simp [cut, hlen]
  obtain ⟨em, rfl⟩ := bNode_two es (Nat.zero_le _) (Nat.zero_le _) c₁ c₂
    (Or.inl (by rw [k₁]; exact nil₁)) (Or.inl (by rw [k₂]; exact nil₂))
  refine ⟨?_, rfl⟩
  rw [k₁, k₂] at em
  have hcol : (skipSep m₁).col = (skipSep m₂).col := by
    have h := congrArg SurfPos.col em
    simpa [cut] using h
  clear em k₁ k₂ nil₁ nil₂ c₁ c₂ es
  generalize skipSep m₁ = q₁ at hch hcol
  generalize skipSep m₂ = q₂ at hch hcol
  cases q₁; cases q₂; simp only at hch hcol; rw [hch, hcol]

/-- **An input has at most one trace.** -/
lemma traceOf_det {input : String} {ev₁ ev₂ : List Event}
    (h₁ : TraceOf input ev₁) (h₂ : TraceOf input ev₂) : ev₁ = ev₂ := traceOf_unique docDet h₁ h₂

end

end L4YAML.Proofs.Serialization.TraceOf
