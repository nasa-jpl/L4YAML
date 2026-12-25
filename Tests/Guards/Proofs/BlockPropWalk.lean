import Tests.Guards.Proofs.BlockBareWalk

/-!
# `BlockProp`: the cursor's walk outside flow behind a property (item 933)

`blockProp` proves the second of the three goals `QuoteReadingAt` is derived from (`quoteReadingAt_of_walks`); `blockBare`
is the first.  `FlowWalk` stays open, so `QuoteReadingAt` is still derived behind it and no leaf is paid.

Behind a property the head is one of six readings.  At a quote: it reads nothing and a tail reads the quote as its next key
(`tail_opens`); the node's content opens there (`sep_opens`); a collection's first key does (`coll_opens`); the park's
production does (`parkProp_opens`); an implicit key behind its properties does (`propKey_opens`); a `:` cannot stand there.
The cursor stands behind the property, not behind the indicator, so `park_opens`'s column premises do not hold:
`blockNode_opens` and `blockIndented_opens` are `node_opens` and `indented_opens` without them.  At the stream's start and
at a marker the levels are none behind a property too (`levels_docProp`, along the scan).

The indices (Rule 8): `a`, `a₁`, `a₂`, `b`, `m`, `x`, `fin` are surface positions; `e` the reading's events and `n`, `k`,
`k'` the production's own indentation (obligations); `i`, `s` the input and the scanner state; `vals s`, `parkOf s`,
`propsOf s`, `levelsOf s`, `floor s`, `surf i s` projections of it; `L`, `t` in `docProp` a token list and a token (a
projection, `vals s`).  None ranges over the scan's history; no lemma has a `TraceOf` premise.
-/

namespace L4YAML.Tests.Guards.QuoteReadingAt
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix levelsOf)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.OwedStepFacts
open L4YAML.Proofs.StepFacts
open L4YAML.Proofs.IndentStackCover (FrameLevel)
open L4YAML.Proofs.DirectiveRuns (vals toks isDirTok)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (adOf)
open L4YAML.Tests.Guards.OwedStepSplit (arm_last)
open L4YAML.Tests.Guards.PositionalStepFacts (PT)

/-- The last token that is no property and no placeholder is the stream's start or a document marker. -/
def docProp (L : List YamlToken) : Bool :=
  match (L.reverse.dropWhile fun t => t.isNodeProperty || t == .placeholder).head? with
  | some .streamStart | some .documentStart | some .documentEnd => true
  | _ => false

/-- A flow node behind its separation opens where the cursor's separations end. -/
lemma sep_opens {n : Nat} {a a₁ a₂ : SurfPos} {e : List Event} (hs : SSeparate n .flowOut a a₁)
    (h : TFlowNode n .flowOut a₁ a₂ e) : Opens n (skipSep a) := by
  rw [sep_skip hs, skipSep_stop (nsP_sepStop ((flowNode_head h).mono fun _ _ => flowP_ns))]
  exact ⟨n, _, a₂, e, h, .inl (Nat.le_refl _)⟩

/-- No quote where the separations end at a property, a block scalar's indicator or a `-`. -/
lemma quote_clash {P : Char → List Char → Prop} {a x : SurfPos} (hq : Hd Q (skipSep a)) (hs : skipSep a = skipSep x)
    (hx : Hd P x) (hP : ∀ ch r, P ch r → NsP ch r ∧ ¬ Q ch r) : False := by
  rw [hs, skipSep_stop (nsP_sepStop (hx.mono fun _ _ h => (hP _ _ h).1))] at hq
  exact hq.clash hx fun _ _ q p => (hP _ _ p).2 q

/-- Block entries behind comments, at a quote: a mapping's, and its first key opens there. -/
lemma coll_opens {n k k' : Nat} {a a₁ b : SurfPos} {e : List Event} (hc : SSLComments a a₁)
    (h : TBlockSeqEntries k a₁ b e ∨ TBlockMapEntries k' a₁ b e) (hq : Hd Q (skipSep a)) : Opens n (skipSep a) := by
  rcases h with h | h
  · obtain ⟨x, hx, hd⟩ := seqEntries_first h
    exact (quote_clash hq ((sslComments_skip hc).trans (sindent_skip hx)) hd fun _ _ p =>
      ⟨indP_ns ⟨by decide, by decide⟩ p, by rintro (h | h) <;> exact absurd (p.1 ▸ h) (by decide)⟩).elim
  · obtain ⟨x, m', ev', hx, he⟩ := mapEntries_first h
    have hs : skipSep a = x := by
      rw [sslComments_skip hc, sindent_skip hx,
        skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    rw [hs] at hq ⊢
    obtain ⟨u, e₁, e₂, hk, -, -⟩ := entry_key he (hq.mono fun _ _ => q_cp)
    exact key_opens hk hq

/-- An implicit key behind its properties opens as a key. -/
lemma propKey_opens {n k : Nat} {a b : SurfPos} {e : List Event} (h : PropKey k a b e) : Opens n (skipSep a) := by
  cases h; rename_i a₁ e₁ e₂ hs h
  cases h; rename_i a₂ e₂ e₃ hn _
  rw [sepInLine_skip hs.1, skipSep_stop (nsP_sepStop ((flowNode_head hn).mono fun _ _ => flowP_ns))]
  exact ⟨0, .blockKey, a₂, e₂, hn, .inr (.inl rfl)⟩

/-- `node_opens` without its column premise. -/
lemma blockNode_opens {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (h : TBlockNode n c a b e)
    (hq : Hd Q (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Opens n (skipSep a) := by
  have prop : ∀ {P : Char → List Char → Prop}, (∀ ch r, P ch r → ch = '&' ∨ ch = '!' ∨ ch = '|' ∨ ch = '>') →
      ∀ ch r, P ch r → NsP ch r ∧ ¬ Q ch r := fun hP ch r p => by
    rcases hP ch r p with rfl | rfl | rfl | rfl <;> exact ⟨⟨by decide, by decide⟩, by rintro (h | h) <;> cases h⟩
  have scalar : ∀ {s₁ s₂ : SurfPos} {ev : List Event}, SSeparate n c a s₁ →
      TOpt (TSeq (TCNsProperties n c) (Lift (SSeparate n c))) s₁ s₂ ev → Hd BarP s₂ → False := fun hsep ho hb => by
    cases ho with
    | none => exact quote_clash hq (sep_skip hsep) hb (prop fun _ _ p => .inr (.inr p))
    | some _ _ _ h =>
      cases h; rename_i hp _
      exact quote_clash hq (sep_skip hsep) (props_hd hp) (prop fun _ _ p => by rcases p with p | p <;> simp [p])
  have coll : ∀ {s₁ s₂ : SurfPos} {ev₁ ev₂ : List Event} {k k' : Nat},
      TOpt (TSeq (Lift (SSeparate n c)) (TCNsProperties n c)) a s₁ ev₁ → SSLComments s₁ s₂ →
      TBlockSeqEntries k s₂ b ev₂ ∨ TBlockMapEntries k' s₂ b ev₂ → Opens n (skipSep a) := fun ho hc he => by
    cases ho with
    | none => exact coll_opens hc he hq
    | some _ _ _ h =>
      cases h; rename_i hsep hp
      exact (quote_clash hq (sep_skip hsep.1) (props_hd hp) (prop fun _ _ p => by rcases p with p | p <;> simp [p])).elim
  cases h with
  | blockLiteral _ _ _ _ _ _ _ hsep ho _ hl _ => exact (scalar hsep ho (scl_head (.inl hl))).elim
  | blockFolded _ _ _ _ _ _ _ hsep ho _ hl _ => exact (scalar hsep ho (scl_head (.inr hl))).elim
  | blockSeq _ _ _ _ _ _ _ _ _ ho hc he => exact .inr (coll ho hc (.inl he) (k' := 0))
  | blockMap _ _ _ _ _ _ _ _ _ ho hc he => exact .inr (coll ho hc (.inr he) (k := 0))
  | flowInBlock _ _ _ _ _ _ _ hs _ hn _ => exact .inr (sep_opens hs hn)
  | emptyNode _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

/-- `indented_opens` without its column premise. -/
lemma blockIndented_opens {n : Nat} {c : YamlContext} {a b : SurfPos} {e : List Event} (h : TBlockIndented n c a b e)
    (hq : Hd Q (skipSep a)) : (SSLComments a b ∧ e = []) ∨ Opens (n + 1) (skipSep a) := by
  have hc := hq.mono fun _ _ => q_cp
  cases h with
  | compactSeq _ _ m _ s₁ _ _ hi hs =>
    cases hs; rename_i hl _
    exact (ind_clash hi hl (.inl rfl) hc).elim
  | compactMap _ _ m _ s₁ _ _ hi hs =>
    cases hs; rename_i x e₁ e₂ he ht
    have hs₁ : skipSep a = s₁ := by
      rw [sindent_skip hi, skipSep_stop (nsP_sepStop ((mapEntry_head he).mono fun _ _ => mapP_ns))]
    rw [hs₁] at hq hc ⊢
    obtain ⟨u, k₁, k₂, hk, -, -⟩ := entry_key he hc
    exact .inr (key_opens hk hq)
  | node _ _ _ _ _ hn => exact blockNode_opens hn hq
  | empty _ _ _ _ hc => exact .inl ⟨hc, rfl⟩

/-- The open levels' tails and the rest of the stream, read to the end at a quote: a tail's next key opens there. -/
lemma tail_opens {i : String} {s : ScannerState} {n : Nat} {ls : List FrameLevel} {m b fin : SurfPos}
    {e₁ e₂ : List Event} (hT : Tails i s ls m b e₁) (hR : Rest b fin e₂) (hfin : fin.chars = [])
    (hq : Hd Q (skipSep m)) : Opens n (skipSep m) := by
  have hcp : Hd CP (skipSep m) := hq.mono fun _ _ => q_cp
  rcases tails_land ls hT hcp with ⟨rfl, -⟩ | ⟨pre, l, post, a₀, m₁, m₂, k₁, k₂, k₃, -, -, -, -, -, ⟨u, x₁, x₂, hk, -, -⟩, -⟩
  · have hr := rest_land hR hcp
    obtain ⟨cs, col⟩ := fin
    obtain rfl : cs = [] := hfin
    rw [skipSep_stop (by simp [SepStop])] at hr
    obtain ⟨ch, r, c, heq, -⟩ := hq
    rw [← hr] at heq; cases heq
  · exact key_opens hk hq

/-- **The park's production read at a quote behind a property** (`park_opens` without its column premises): it reads
nothing, or a flow node opens there at the open levels' indentation or deeper, or as a key. -/
lemma parkProp_opens {i : String} {s : ScannerState} {a b : SurfPos} {e : List Event}
    (hp : (propsOf s).isEmpty = false) (h : Node i s a b e) (hq : Hd Q (skipSep a))
    (hd : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd → levelsOf s = [])
    (hdir : parkOf s ≠ .directive) : (skipSep b = skipSep a ∧ e = []) ∨ Opens (floor s) (skipSep a) := by
  have hcp := hq.mono fun _ _ => q_cp
  have fromC : ∀ {n : Nat}, floor s ≤ n → (SSLComments a b ∧ e = []) ∨ Opens n (skipSep a) →
      (skipSep b = skipSep a ∧ e = []) ∨ Opens (floor s) (skipSep a) := by
    rintro n hn (⟨hc, rfl⟩ | ho)
    · exact .inl ⟨(sslComments_skip hc).symm, rfl⟩
    · exact .inr (ho.mono hn)
  have hw : floor s ≤ topWidth s + 1 := by unfold floor; split <;> omega
  have doc : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd →
      (SSLComments a b ∧ e = []) ∨ Land a b e → (skipSep b = skipSep a ∧ e = []) ∨ Opens (floor s) (skipSep a) :=
    fun hk h => fromC (n := 0) (by simp [floor, hd hk]) (h.imp_right fun hl => land_opens hl hq)
  cases hpk : parkOf s <;> simp only [Node, hpk] at h
  case streamStart => simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; exact doc (.inl hpk) (bare_land h hcp)
  case documentStart =>
    rcases body_cases h with hb | hc
    · exact doc (.inr (.inl hpk)) (bare_land hb hcp)
    · exact doc (.inr (.inl hpk)) (.inl hc)
  case documentEnd =>
    cases h; rename_i a₁ e₁ e₂ hc h
    obtain ⟨hc, rfl⟩ := hc
    cases h; rename_i a₂ e₂ e₃ hc' hdoc
    obtain ⟨hc', rfl⟩ := hc'
    have hs : skipSep a₂ = skipSep a := ((sslComments_skip hc).trans (gstar_slComment_skip hc')).symm
    rcases optAny_land hdoc (hs ▸ hcp) with ⟨h1, rfl⟩ | hl
    · exact .inl ⟨h1.trans hs, rfl⟩
    · exact .inr ((land_opens (hl.of_skip hs) hq).mono (by simp [floor, hd (.inr (.inr hpk))]))
  case directive => exact (hdir hpk).elim
  case value =>
    split at h
    · exact fromC hw (blockIndented_opens h hq)
    · cases h with
      | left _ _ _ h => exact fromC hw (blockNode_opens h hq)
      | right _ _ _ h => exact .inl ⟨(sslComments_skip h.1).symm, h.2⟩
  case blockEntry => exact fromC hw (blockIndented_opens h hq)
  case key => exact fromC hw (blockIndented_opens h hq)
  case finished => exact h.elim
  case other => exact h.elim

lemma docProp_snoc (L : List YamlToken) (t : YamlToken) : docProp (L ++ [t]) =
    if (t.isNodeProperty || t == .placeholder) = true then docProp L
    else (t == .streamStart || t == .documentStart || t == .documentEnd) := by
  unfold docProp
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons]
  by_cases hc : (t.isNodeProperty || t == .placeholder) = true
  · simp [hc]
  · simp only [hc]; cases t <;> rfl

/-- **No level is open behind the properties of a document's first node**: where the last token that is no property
and no placeholder is the stream's start or a document marker (`levels_at_doc`, behind a property). -/
lemma levels_docProp {i : String} {s : ScannerState} (path : ScanPrefix i s) (h : docProp (vals s) = true) :
    levelsOf s = [] := by
  induction path with
  | seed =>
    rw [L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_eq_nil_iff]
    unfold L4YAML.Proofs.Serialization.TraceOf.StreamBridge.scanSeed
    split <;> simp [L4YAML.Proofs.DirectiveRuns.consumeBOM_indents, ScannerState.mk']
  | @step s t q hs ih =>
    have hB := L4YAML.Proofs.IndentReplay.scanBundle_of_prefix q
    obtain ⟨p, c, hpre, hk⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.step_kind hs
    have last : ∀ {l : List YamlToken} {v : YamlToken}, vals t = l ++ [v] → (v.isNodeProperty || v == .placeholder ||
        v == .streamStart || v == .documentStart || v == .documentEnd) = false → False := by
      intro l v hl hv; rw [hl, docProp_snoc] at h; cases v <;> simp_all [YamlToken.isNodeProperty]
    -- behind the preprocessing the tokens are those in front: no block end, and the levels in front are none
    have back : docProp (vals p) = true → levelsOf s = [] := fun hp => by
      obtain ⟨E, P, he, hE, hP⟩ := L4YAML.Proofs.PropsAdjacent.preprocess_preExt hpre
      have hs' : docProp (vals s ++ E) = true := by
        rcases hP with rfl | rfl
        · simpa [he] using hp
        · rw [he, show vals s ++ E ++ [YamlToken.placeholder, .placeholder] =
            (vals s ++ E ++ [.placeholder]) ++ [.placeholder] by simp, docProp_snoc, docProp_snoc] at hp
          simpa using hp
      rcases List.eq_nil_or_concat E with rfl | ⟨E', e, rfl⟩
      · exact ih (by simpa using hs')
      · obtain rfl := hE e (by simp)
        rw [List.concat_eq_append, ← List.append_assoc, docProp_snoc] at hs'; simp [YamlToken.isNodeProperty] at hs'
    rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, -, hc⟩
    · have hp : docProp (vals p) = true := by
        rcases (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p t hd).1 with h1 | ⟨d, h1, hd'⟩
        · rwa [h1] at h
        · exact (last h1 (by cases d <;> simp_all [isDirTok, YamlToken.isNodeProperty])).elim
      have h0 := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_eq_nil_iff.1 (back hp)
      rw [L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_eq_nil_iff,
        L4YAML.Proofs.IndentStackBase.scanDirective_preserves_indents hd,
        L4YAML.Proofs.StreamAccum.preprocess_indents_of_size_le_one (by
          have := congrArg List.length h0; simp at this; omega) hpre]
      exact h0
    · exact L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf_marker hm
        (L4YAML.Proofs.IndentStackBase.preprocess_base hpre hB.base)
        (L4YAML.Proofs.IndentStackMono.preprocess_mono hpre hB.mono)
    · exfalso
      rcases OwedStepSplit.flow_elim hf with h1 | h1 | h1 | h1 | h1
      · obtain ⟨l, hl⟩ := arm_last (a := .seqStart) (c := c) h1 rfl; exact last hl rfl
      · exact last (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _) rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .mapStart) (c := c) h1 rfl; exact last hl rfl
      · exact last (h1 ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _) rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .flowEntry) (c := c) h1 rfl; exact last hl rfl
    · exfalso
      rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with h1 | h1 | h1
      · obtain ⟨l, hl⟩ := arm_last (a := .blockEntry) h1 rfl; exact last hl rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .key) h1 rfl; exact last hl rfl
      · obtain ⟨l, hl⟩ := arm_last (a := .value) h1 rfl; exact last hl rfl
    · obtain ⟨v, hv, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_node hc
      have hl : vals t = vals p ++ [v] := by
        rw [vals, hn, toks, Array.toList_push, List.map_append, List.map_singleton,
          L4YAML.Proofs.PropsAdjacent.adOf_tokens]; rfl
      rcases hv with hv | hv
      · exact (last hl (by cases v <;> simp_all [YamlToken.isNodeBody, YamlToken.isNodeProperty])).elim
      · rw [hl, docProp_snoc, hv] at h
        rw [levels_content_of_prefix q hpre hc, back (by simpa using h)]; split <;> rfl

/-- A directive park has no property in front. -/
lemma directive_bare {s : ScannerState} (h : parkOf s = .directive) : (propsOf s).isEmpty = true := by
  cases hp : (propsOf s).isEmpty with
  | true => rfl
  | false =>
    unfold parkOf at h
    simp only [hp, Bool.not_false, Bool.and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · split at h <;> first | cases h | (split at h <;> cases h)

/-- Behind a property, a park at the stream's start or a document marker is `docProp`. -/
lemma docProp_of_park {s : ScannerState} (hp : (propsOf s).isEmpty = false)
    (hk : parkOf s = .streamStart ∨ parkOf s = .documentStart ∨ parkOf s = .documentEnd) : docProp (vals s) = true := by
  have key : docProp (vals s) = match ((s.tokens.toList.reverse.dropWhile fun t =>
      t.val.isNodeProperty || t.val == .placeholder).head?.map (·.val)) with
      | some .streamStart | some .documentStart | some .documentEnd => true
      | _ => false := by
    simp only [docProp, vals, toks, ← List.map_reverse, List.dropWhile_map, List.head?_map]; rfl
  rw [key]
  unfold parkOf at hk
  simp only [hp, Bool.not_false, Bool.and_true, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hk
  have hx := List.head?_dropWhile_not (fun t : PT => t.val.isNodeProperty || t.val == YamlToken.placeholder)
    s.tokens.toList.reverse
  generalize List.dropWhile _ s.tokens.toList.reverse = D at hk hx ⊢
  rcases D with _ | ⟨x, R⟩
  · simp at hk
  · simp only [List.head?_cons] at hx
    have hph : (x.val != .placeholder) = true := by simp_all
    simp only [List.filter_cons, hph, ↓reduceIte, List.head?_cons, Option.map_some, Option.getD_some] at hk ⊢
    cases hv : x.val <;> simp_all [isDirective] <;> (try split at hk <;> simp_all)

/-- **`BlockProp`**: outside flow behind a property, where the cursor's separations end at a quote the grammar reads that
quoted scalar, a double-quoted one at the open levels' indentation. -/
lemma blockProp : BlockProp := by
  intro i s path hC ⟨hf, hp0⟩
  have hp : (propsOf s).isEmpty = false := by simpa using hp0
  have hd : ∀ (q : SurfPos) (c : Char), c = '"' ∨ c = '\'' → q.chars.head? = some c → Hd Q q := by
    rintro ⟨_ | ⟨ch, r⟩, col⟩ c hc hq
    · cases hq
    · obtain rfl : ch = c := by simpa using hq
      exact ⟨_, _, _, rfl, hc⟩
  suffices h : Hd Q (skipSep (surf i s)) → Opens (floor s) (skipSep (surf i s)) from
    ⟨fun hq => (h (hd _ _ (.inl rfl) hq)).reads.1 hq, fun hq => (h (hd _ _ (.inr rfl) hq)).reads.2 hq⟩
  intro hq
  obtain ⟨fin, ev, hC, hfin⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hTR
  cases hTR; rename_i b e₃ e₄ hTl hR
  have tail : skipSep m = skipSep (surf i s) → Opens (floor s) (skipSep (surf i s)) := fun hsk =>
    hsk ▸ tail_opens hTl hR hfin (hsk ▸ hq)
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp, Bool.false_eq_true] at hH
  obtain ⟨-, hH⟩ := hH
  rcases hH with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact tail (done_skip h).1
  rcases h with ⟨_, _, _, ⟨a₁, a₂, hs, -, hn, -⟩⟩ | ⟨_, _, _, h⟩
  · exact sep_opens hs hn
  rcases h with ⟨_, _, _, ⟨a₁, k, hc, he⟩⟩ | ⟨_, _, _, h⟩
  · exact coll_opens hc he hq
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · rcases parkProp_opens hp h hq (fun hk => levels_docProp path (docProp_of_park hp hk))
        (fun hk => by simp [directive_bare hk] at hp) with ⟨hsk, -⟩ | ho
    · exact tail hsk
    · exact ho
  rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact propKey_opens h.2
  · exact (colonVal_clash h (hq.mono fun _ _ => q_cp)).elim

end L4YAML.Tests.Guards.QuoteReadingAt
