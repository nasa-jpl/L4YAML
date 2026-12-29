module

public import Tests.Guards.Proofs.ScalarReadSkeleton

/-!
# Item 1008 — the no-property pieces of `ScalarRead`

Proved here, each as stated in `ScalarReadSkeleton`: `SurfBar`, `StopBar`, `FinishedBar`, `IndentBar true`,
`BareCut`, `SepsBar`.  No leaf of `OwedStepSplit` is
paid: `PropBar`, `PropCut` and `IndentBar false` stay hypotheses of `scalarRead_of`.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.ScalarReadSkeleton
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.OwedStepFacts L4YAML.Tests.Guards.ScalarReadPrice L4YAML.Tests.Guards.HereBlockPrice
open L4YAML.Proofs.StepFacts (cutLevels)
open L4YAML.Proofs.PreprocessIndentStable (minContentIndentOf)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling

/-- `SurfBar`: `surf_preprocess` at `|` or `>`. -/
lemma surfBar : SurfBar := by
  intro i s p c path hpre hc
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  have hi := input_of_prefix path
  obtain ⟨u, k, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s _ _ hpre
  obtain ⟨q, hq, hs⟩ := skipToContentLoop_skip s sp _ k hcorr (Nat.le_refl _) hsk
  have hki : k.input = i := (L4YAML.Proofs.TabIndentBridge.skipToContent_input s k hsk).trans hi
  have huk : u.peek? = k.peek? ∧ u.offset = k.offset ∧ u.col = k.col := by
    rcases hu with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨L4YAML.Proofs.ColFloor.unwindIndents_peek _ _,
        L4YAML.Proofs.ScannerCorrectness.unwindIndents_offset_eq _ _, L4YAML.Proofs.ColFloor.unwindIndents_col _ _⟩
  rw [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_peek,
    L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek, huk.1] at hpk
  have h1 : surf i (closeStaleExplicitKey (saveSimpleKey u)) = surf i k := by
    simp [surf, huk.2.1, huk.2.2]
  rw [h1, surf_of_corr hki hq, surf_of_corr hi hcorr]
  rcases hs with hs | hn | hh
  · obtain ⟨r, hr⟩ := peek_some_chars k q _ hq hpk
    rw [← hs]
    exact (skipSep_stop (by unfold SepStop; rw [hr]; rcases hc with rfl | rfl <;> exact ⟨by decide, by decide, by decide⟩)).symm
  · rw [hn] at hpk; cases hpk
  · rw [hh] at hpk; cases hpk; exact absurd hc (by decide)

/-- `StopBar`: the content dispatch at `|` or `>` ends at the computed stop. -/
lemma stopBar : StopBar := by
  intro i s s' p c path h hpre ha
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  obtain ⟨sp', hc'⟩ := corr_of_prefix (path.step h)
  obtain ⟨-, -, sp_prep, -, -, -, hcp, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
  have hca : ScannerSurfCorr (adOf p) sp_prep := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcp
  have hb := L4YAML.Proofs.IndentStackBase.preprocess_base hpre (bundle_of_prefix path).base
  have hlo := currentIndent_ge_of_base hb hcp
  have hst := dispatchContent_blockScalar_at hca hc'
    (by unfold adOf; split <;> exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre) ha.1
    (by unfold adOf; split <;> exact hlo) ha.2
  have hm : (max 0 ((adOf p).currentIndent + 1)).toNat = minContentIndentOf p := by unfold adOf; split <;> rfl
  rw [surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans (input_of_prefix path)) hcp,
    surf_of_corr (input_of_prefix (path.step h)) hc']
  exact hm ▸ hst

/-- No `:` of an implicit key where the separations end at `|` or `>`. -/
lemma colonVal_bar {k : Nat} {a b : SurfPos} {e : List Event} (h : ColonVal k a b e)
    (hq : Hd BarP (skipSep a)) : False := by
  cases h; rename_i hl _
  obtain ⟨⟨m, ho, hc⟩, -⟩ := hl
  cases hc; rename_i r col hv
  have : skipSep a = ⟨':' :: r, col⟩ := by
    cases ho with
    | none => exact skipSep_stop (s := ⟨':' :: r, col⟩) (by simp [SepStop])
    | some _ hs => rw [sepInLine_skip hs]; exact skipSep_stop (s := ⟨':' :: r, col⟩) (by simp [SepStop])
  rw [this] at hq
  exact bar_clash (P := fun ch _ => ch = ':') hq ⟨_, _, _, rfl, rfl⟩ (by rintro _ _ rfl; decide)

/-- `FinishedBar`: behind a finished node the head reads separations only. -/
lemma finishedBar : FinishedBar := by
  intro i s b e hp hk hq hH
  simp only [BlockHead, hp, hk, ↓reduceIte] at hH
  cases hH with
  | left _ _ _ h => exact (done_skip h).1
  | right _ _ _ h => exact (colonVal_bar h.2 hq).elim

/-- With no level open the stack is at its sentinel. -/
lemma nil_cur {x : ScannerState} (hb : L4YAML.Proofs.IndentStackBase.SentinelBase x) (h : levelsOf x = []) :
    x.currentIndent = -1 := by
  have := congrArg List.length (levelsOf_eq_nil_iff.mp h)
  exact hb.currentIndent_of_size_le_one (by simp at this; omega)

/-- A `:` outside flow leaves a level open. -/
lemma value_open {s s' : ScannerState} (h : scanValue s = .ok s') (hnf : s.inFlow = false) : 0 ≤ s'.currentIndent := by
  rw [L4YAML.Proofs.PreprocessIndentStable.currentIndent_of_indents_eq
    (L4YAML.Proofs.StreamAccum.ValueTail.scanValue_indents_eq h)]
  have hx := fun k => L4YAML.Proofs.ExplicitKeyCoupling.scanValue_explicit_at_indent (ekLine := k) h hnf
  have hfl : s.flowLevel = 0 := by simpa [ScannerState.inFlow] using hnf
  rcases L4YAML.Proofs.IndentStackCover.scanValueClearKey_id_or_clear s with hq | hq <;> rw [hq] at hx ⊢ <;>
    unfold scanValuePrepare pushMappingIndent <;> cases hek : s.explicitKeyLine <;>
    simp only [ScannerState.inFlow, hfl, hek] at hx ⊢ <;> (repeat' split) <;>
    simp_all [ScannerState.currentIndent, ScannerState.emit] <;> omega

open L4YAML.Proofs.DirectiveRuns L4YAML.Proofs.StreamAccum L4YAML.Proofs.ScannerCorrectness L4YAML.Proofs.StepFacts in
/-- A last `:` outside flow stands over an open level. -/
lemma colon_open {i : String} {s : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    {v : Positioned YamlToken} (hv : v ∈ s.tokens.back?) (hval : v.val = .value) : 0 ≤ s.currentIndent := by
  have hl : (vals s).getLast? = some .value := by rw [← back_vals, Option.mem_def.mp hv, Option.map_some, hval]
  have no : ∀ {l : List YamlToken} {t : YamlToken}, vals s = l ++ [t] → t ≠ .value → False := fun h ht => by
    rw [h, List.getLast?_concat] at hl; exact ht (Option.some.inj hl)
  have noq : L4YAML.Proofs.StepFacts.Quiet s → False := fun h => by have := h _ hl; cases this
  cases path with
  | seed => exact (noq (seed_quiet i).1).elim
  | @step s₀ _ q h =>
    obtain ⟨p, c, hpre, hk⟩ := step_kind h
    rcases hk with ⟨-, -, -, hd⟩ | (⟨hat, rfl⟩ | ⟨hat, he⟩) | ⟨-, hfi⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
    · exact (noq (quiet_directive (behind_of_prefix q).2 hpre hd).1).elim
    · exact (no (scanDocumentStart_fields p).1 (by decide)).elim
    · exact (no (scanDocumentEnd_fields p s he).1 (by decide)).elim
    · rcases L4YAML.Proofs.StepFacts.flow_elim hfi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hx⟩
      · exact (no (scanFlowSequenceStart_vals _) (by decide)).elim
      · exact (no (scanFlowSequenceEnd_vals _) (by decide)).elim
      · exact (no (scanFlowMappingStart_vals _) (by decide)).elim
      · exact (no (scanFlowMappingEnd_vals _) (by decide)).elim
      · exact (no (L4YAML.Proofs.BlockBalance.scanFlowEntry_vals _ _ hx) (by decide)).elim
    · rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
      · exact (no (by rw [vals, scanBlockEntry_tokens _ _ hx]; exact vals_emit _ _) (by decide)).elim
      · exact (no (by rw [vals, scanKey_tokens _ _ hx]; exact vals_emit _ _) (by decide)).elim
      · have hfp : (adOf p).flowLevel = 0 := (scanValue_preserves_flowLevel _ _ hx).symm.trans hf
        exact value_open hx (by simp [ScannerState.inFlow, hfp])
    · refine (noq ?_).elim
      by_cases ha : c = '&'
      · subst ha; obtain ⟨n, hn⟩ := dispatchContent_anchor_tokens hc
        exact quiet_of_push hn rfl
      by_cases hb : c = '!'
      · subst hb; obtain ⟨a, b, hn⟩ := dispatchContent_tag_tokens hc
        exact quiet_of_push hn rfl
      obtain ⟨t, ht, hn⟩ := dispatchContent_tokens_push hc ha hb
      exact quiet_of_push hn (by cases t <;> simp_all [YamlToken.isNodeBody, indicator])

/-- `IndentBar true`: the scalar's floor is the node's indentation. -/
lemma indentBar_true : IndentBar true := by
  intro i s p c path hf hp hpre hk ho hcut
  have hb := bundle_of_prefix path
  have hbp := L4YAML.Proofs.IndentStackBase.preprocess_base hpre hb.base
  have hL : levelsOf p = levelsOf s :=
    ((L4YAML.Proofs.StepFacts.levelsPre_step hb hpre).trans (by rw [ite_eq_left hf])).trans hcut
  unfold minContentIndentOf nodeN
  by_cases hi : parkOf s = .value ∨ parkOf s = .blockEntry ∨ parkOf s = .key
  · have h0 : 0 ≤ s.currentIndent := by
      obtain ⟨L₀, v, hl, hv⟩ : ∃ L₀ v, s.tokens.toList = L₀ ++ [v] ∧
          (v.val = .value ∨ v.val = .blockEntry ∨ v.val = .key) := by
        rcases hi with h | h | h <;> obtain ⟨L₀, v, hl, hv⟩ := park_last path (List.isEmpty_iff.mp hp) rfl h
        · exact ⟨L₀, v, hl, .inl hv⟩
        · exact ⟨L₀, v, hl, .inr (.inl hv)⟩
        · exact ⟨L₀, v, hl, .inr (.inr hv)⟩
      have hm : v ∈ s.tokens.back? := by rw [← Array.getLast?_toList, hl]; simp
      rcases hv with hv | hv | hv
      · exact colon_open path hf hm hv
      all_goals
        have := (L4YAML.Proofs.StepFacts.atIndent_of_prefix path hf v hm (by rw [hv]; rfl)).2.2 (by rw [hv]; simp)
        omega
    simp only [hi, ↓reduceIte, topWidth_eq path]
    cases hl : levelsOf s with
    | nil => have := nil_cur hb.base hl; omega
    | cons l ks =>
      have h1 := levelsOf_head_width hb.base hb.mono hl
      have h2 := levelsOf_head_width hbp (L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hb.mono) (hL.trans hl)
      omega
  · simp only [hi, ↓reduceIte, nil_cur hbp (hL.trans (doc_levels path hp (by cases hpk : parkOf s <;> simp_all)))]; rfl

/-- A scalar read from `|` or `>` ends past it: comments alone do not reach its end. -/
lemma bar_past {n : Nat} {a b : SurfPos} (hq : Hd BarP (skipSep a)) (hc : SSLComments a b)
    (hB : BarAt n (skipSep a) b) : False := by
  obtain ⟨p, hp, hpb⟩ := hB
  obtain ⟨ch, r, col, e, -⟩ := hq
  rw [e] at hp
  have h1 := (blockScalarStop_suffix hp).1.length_le
  have h2 := (L4YAML.Proofs.SurfaceSpan.sslComments_suffix hpb).length_le
  have h3 : (skipSep b).chars <:+ b.chars := skip_suffix _ _ _
  rw [← sslComments_skip hc, e] at h3
  have h4 := h3.length_le
  simp only [List.length_cons] at h4; omega

/-- A block node read at `|` or `>` is comments, or stands at its indentation or right of it. -/
lemma node_colB {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hn : n ≤ a.col)
    (h : TBlockNode n c a b e) (hq : Hd BarP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ n ≤ (skipSep a).col := by
  rcases node_shape hn h with hc | ⟨hge, -⟩ | hb | ⟨hge, -⟩
  · exact .inl hc
  · exact .inr hge
  · rcases hb with ⟨hge, -, -⟩ | ⟨k, s₂, -, -, hi, he⟩ | ⟨k, s₂, -, -, hi, he⟩
    · exact .inr hge
    · exact (bar_clash hq (seq_head_at hi he) fun _ _ h => by rw [h.1]; decide).elim
    · obtain ⟨m', ev', hen⟩ := map_entry_at hi he
      exact (bar_clash hq (mapEntry_head hen) mapP_bar).elim
  · exact .inr hge

/-- A block-indented production read at `|` or `>` is comments, or stands right of its indicator's column. -/
lemma indented_colB {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (hcol : a.col = n + 1)
    (h : TBlockIndented n c a b e) (hq : Hd BarP (skipSep a)) : (SSLComments a b ∧ e = []) ∨ n ≤ (skipSep a).col := by
  cases h with
  | compactSeq _ _ m _ s₁ _ _ hi hs =>
    rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((compactSeq_head hs).mono fun _ _ =>
      indP_ns ⟨by decide, by decide⟩))] at hq
    exact (bar_clash hq (compactSeq_head hs) fun _ _ h => by rw [h.1]; decide).elim
  | compactMap _ _ m _ s₁ _ _ hi hs =>
    obtain ⟨_, _, he⟩ := compactMap_entry hs
    rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))] at hq
    exact (bar_clash hq (mapEntry_head he) mapP_bar).elim
  | node _ _ _ _ _ hn => exact (node_colB (by omega) hn hq).imp id fun h => by omega
  | empty _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

/-- `BareCut`: the scalar a park's production reads stands at the top level's column or right of it. -/
lemma bareCut : BareCut := by
  intro i s b e path hf hp hq hN hB
  have hp0 := List.isEmpty_iff.mp hp
  have htw := topWidth_eq path
  have hcol : (surf i s).col = s.col := rfl
  have fin : (SSLComments (surf i s) b ∧ e = []) ∨ topWidth s ≤ (skipSep (surf i s)).col →
      cutLevels (skipSep (surf i s)).col (levelsOf s) = levelsOf s := fun h =>
    cut_top _ (h.resolve_left fun hc => bar_past hq hc.1 hB)
  cases hpk : parkOf s <;> simp only [Node, hpk] at hN
  · rw [doc_levels path hp (by simp [hpk])]; rfl
  · rw [doc_levels path hp (by simp [hpk])]; rfl
  · rw [doc_levels path hp (by simp [hpk])]; rfl
  · rw [doc_levels path hp (by simp [hpk])]; rfl
  · obtain ⟨L, v, hl, hv⟩ := park_last path hp0 (k := .value) rfl hpk
    have hm : v ∈ s.tokens.back? := by rw [← Array.getLast?_toList, hl]; simp
    have h1 := (L4YAML.Proofs.StepFacts.offset_behind_indicator path hl (wd := 1) (by rw [hv]; rfl)).2.2
    have h2 := surf_col_behind_value path hf hl hv
    split at hN
    · rename_i hx
      rcases L4YAML.Proofs.KeySlot.colonAtIndent_of_prefix path hf v hm hv with h3 | h3
      · exact fin (indented_colB (by omega) hN hq)
      · rw [← htw, explicit_not_implicit hx] at h3; cases h3
    · cases hN with
      | left _ _ _ h => exact fin ((node_colB (by omega) h hq).imp id fun h => by omega)
      | right _ _ _ h => exact fin (.inl h)
  · obtain ⟨L, v, hl, hv⟩ := park_last path hp0 (k := .blockEntry) rfl hpk
    have h1 := (L4YAML.Proofs.StepFacts.offset_behind_indicator path hl (wd := 1) (by rw [hv]; rfl)).2.2
    have h2 := surf_col_behind_indicator path hf hl (.inl hv)
    exact fin (indented_colB (by omega) hN hq)
  · obtain ⟨L, v, hl, hv⟩ := park_last path hp0 (k := .key) rfl hpk
    have h1 := (L4YAML.Proofs.StepFacts.offset_behind_indicator path hl (wd := 1) (by rw [hv]; rfl)).2.2
    have h2 := surf_col_behind_indicator path hf hl (.inr hv)
    exact fin (indented_colB (by omega) hN hq)
  · simp [Nope] at hN
  · simp [Nope] at hN

/-- No `-` or `:` indicator stands, behind its indentation, where the separations end at `|` or `>`. -/
lemma ind_bar {n : Nat} {d : Char} {a s₁ s₂ : SurfPos} (hi : SIndent n a s₁) (hl : GLit d s₁ s₂)
    (hd : d = '-' ∨ d = ':') (hq : Hd BarP (skipSep a)) : False := by
  cases hl
  rcases hd with rfl | rfl
  · rw [sindent_skip hi, skipSep_stop (by simp [SepStop])] at hq
    exact bar_clash (P := fun ch _ => ch = '-') hq ⟨_, _, _, rfl, rfl⟩ (by rintro _ _ rfl; decide)
  · rw [sindent_skip hi, skipSep_stop (by simp [SepStop])] at hq
    exact bar_clash (P := fun ch _ => ch = ':') hq ⟨_, _, _, rfl, rfl⟩ (by rintro _ _ rfl; decide)

/-- No other entry of an open mapping starts where the separations end at `|` or `>`. -/
lemma mapTail_bar {w : Nat} {a b : SurfPos} {e : List Event} (h : TCompactMapTail w a b e)
    (hq : Hd BarP (skipSep a)) : b = a := by
  cases h with
  | nil => rfl
  | cons _ _ s₁ s₂ _ ev1 ev2 hi hl he ht =>
    rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))] at hq
    exact (bar_clash hq (mapEntry_head he) mapP_bar).elim

/-- The open levels' tails read nothing where the separations end at `|` or `>`. -/
lemma tails_bar {i : String} {s : ScannerState} : ∀ (ls : List L4YAML.Proofs.IndentStackCover.FrameLevel)
    {a b : SurfPos} {e : List Event}, Tails i s ls a b e → Hd BarP (skipSep a) → b = a
  | [], _, _, _, h, _ => h.1
  | l :: ls, a, b, e, h, hq => by
    cases h; rename_i a₁ e₁ e₂ hl ht
    have ha : a₁ = a := by
      unfold LevelTail at hl
      split at hl
      · cases hl with
        | nil => rfl
        | cons _ _ s₁ s₂ _ _ _ _ hi hd => exact (ind_bar hi hd (.inl rfl) hq).elim
      · split at hl
        · cases hl; rename_i a₂ k₁ k₂ ho hm
          cases ho with
          | left _ _ _ hh =>
            obtain ⟨rfl, -⟩ := hh
            exact mapTail_bar hm hq
          | right _ _ _ hx =>
            obtain ⟨x₁, x₂, hi, hd, -⟩ := hx
            exact (ind_bar hi hd (.inr rfl) hq).elim
        · exact mapTail_bar hl hq
    subst ha
    exact tails_bar ls ht hq

/-- No document suffix starts where the separations end at `|` or `>`. -/
lemma suffix_bar {a b : SurfPos} {e : List Event} (h : TLDocumentSuffix a b e) (hq : Hd BarP (skipSep a)) : False := by
  have hd := (suffix_hd h).2.mono (Q := fun ch _ => ch = '%' ∨ ch = '-' ∨ ch = '.') fun _ _ h => .inr (.inr h)
  have hst : skipSep a = a := by
    obtain ⟨ch, r, col, rfl, h | h | h⟩ := hd <;> subst h <;> exact skipSep_stop (by simp [SepStop])
  exact bar_clash (hst ▸ hq) hd (by rintro _ _ (rfl | rfl | rfl) <;> decide)

/-- The rest of the stream reads separations only where they end at `|` or `>`. -/
lemma rest_bar {a b : SurfPos} {e : List Event} (h : Rest a b e) (hq : Hd BarP (skipSep a)) :
    skipSep b = skipSep a := by
  have suf : ∀ {a b : SurfPos} {e : List Event}, TStar TLDocumentSuffix a b e → Hd BarP (skipSep a) → b = a := by
    intro a b e h hq
    cases h with
    | nil => rfl
    | cons _ _ _ _ _ hs => exact (suffix_bar hs hq).elim
  cases h; rename_i a₁ e₁ e₂ hs ht
  cases suf hs hq
  clear hs
  induction ht with
  | nil => rfl
  | cons s₁ s₂ s₃ _ _ hstep _ ih =>
    have h12 : skipSep s₂ = skipSep s₁ := by
      cases hstep with
      | left _ _ _ h =>
        cases h; rename_i hp _
        cases hp; rename_i hs _
        exact (suffix_bar hs hq).elim
      | right _ _ _ h =>
        cases h; rename_i x _ _ hc h
        cases h; rename_i y _ _ ho hs
        have hx : skipSep x = skipSep s₁ := (gstar_slComment_skip hc.1).symm
        cases ho with
        | none => rw [suf hs (hx ▸ hq), hx]
        | some _ _ _ he =>
          have hd := (explicit_hd he).2.mono (Q := fun ch _ => ch = '%' ∨ ch = '-') fun _ _ => Or.inr
          rw [← pct_dash_stop hd, hx] at hd
          exact (bar_clash hq hd (by rintro _ _ (rfl | rfl) <;> decide)).elim
    rw [ih (h12 ▸ hq), h12]

/-- `SepsBar`: the tails and the rest of the stream do not end the input in front of a `|` or `>`. -/
lemma sepsBar : SepsBar := by
  intro i s b m fin e₂ e₃ hq ht hr hfin
  cases tails_bar _ ht hq
  rw [← rest_bar hr hq] at hq
  obtain ⟨ch, r, col, e, -⟩ := hq
  have h : (skipSep fin).chars <:+ fin.chars := skip_suffix _ _ _
  rw [e, hfin] at h
  simpa using h.length_le

/-- `ScalarRead` from the three property pieces alone; the leaf stays open until they are proved. -/
lemma scalarRead_props (P : PropBar) (C' : PropCut) (I' : IndentBar false) : ScalarRead :=
  scalarRead_of sepsBar finishedBar bareCut surfBar stopBar indentBar_true P C' I'

end L4YAML.Tests.Guards.ScalarReadSkeleton
