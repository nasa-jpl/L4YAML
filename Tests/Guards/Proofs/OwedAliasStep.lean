/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Tests.Guards.Proofs.OwedAliasBridges
public import Tests.Guards.Proofs.OwedHereAlias
public import L4YAML.Proofs.Scanner.KeySlot

/-!
# The alias step outside flow with no property in front (item 910)

`cursor_alias`'s premises off the scan, for the part of `Leaf .here .alias` it covers:

* `Armed`, a state-only fact along `ScanPrefix` (the bare step is false: a state at a `*` with no simple key
  allowed is preprocessed to one): outside flow a simple key is allowed, or a directive is pending, or a
  property is the last token, or the cursor is off a line start behind a finished node's token.  The directive
  disjunct stands in for a lemma the tree lacks; on the rows (`P910` D) it never holds alone;
* `content_allowed`: with the cursor relation in front, a simple key is allowed at the preprocessed state;
* `alias_step`: the step's own facts (`hf'`, `hp'`, `hpk'`, `ha`, `hE`);
* `cursor_alias_block`: the assembly, on the single premise `ColonAtIndent s`; `cursor_alias_block_of_prefix`
  discharges it by `KeySlot.colonAtIndent_of_prefix`.

The leaf also quantifies over flow states and over states with a property in front; neither is covered here.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.OwedStepFacts
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs StepFacts
open L4YAML.Proofs.DirectiveRuns (vals toks)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedHere (CP PlainP)

/-- **(b), state-only**: outside flow a simple key is allowed, a directive is pending, a property is the last
token, or the cursor is off a line start behind a finished node's token. -/
def Armed (s : ScannerState) : Prop :=
  s.flowLevel = 0 → s.simpleKeyAllowed = true ∨ s.directivesPresent = true ∨
    ∃ t ∈ (vals s).getLast?, t.isNodeProperty = true ∨ (0 < s.col ∧ finished t = true)

lemma Armed.of_push {s : ScannerState} {a : Array PT} {q : PT} (h : s.tokens = a.push q)
    (hq : q.val.isNodeProperty = true ∨ (0 < s.col ∧ finished q.val = true)) : Armed s := fun _ =>
  .inr (.inr ⟨q.val, by simp [vals, toks, h], hq⟩)

lemma Armed.of_vals {s : ScannerState} {L : List YamlToken} {t : YamlToken} (h : vals s = L ++ [t])
    (hc : 0 < s.col) (ht : finished t = true) : Armed s := fun _ =>
  .inr (.inr ⟨t, by simp [h], .inr ⟨hc, ht⟩⟩)

lemma armed_step {s s' : ScannerState} (h : scanNextToken s = .ok (some s')) : Armed s' := by
  obtain ⟨p, c, hpre, hk⟩ := step_kind h
  have hpk := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p c hpre
  rcases hk with ⟨-, -, -, hd⟩ | (⟨hat, rfl⟩ | ⟨hat, he⟩) | ⟨-, hf⟩ | ⟨-, -, hb⟩ | ⟨-, -, -, hnd, hc⟩
  · exact fun _ => .inr (.inl (L4YAML.Proofs.ScanStrictCoupling.scanDirective_directivesPresent hd))
  · exact fun _ => .inl (L4YAML.Proofs.LineOpenGuard.scanDocumentStart_simpleKeyAllowed p)
  · exact fun _ => .inl (L4YAML.Proofs.LineOpenGuard.scanDocumentEnd_simpleKeyAllowed he)
  · have hpk' : (adOf p).peek? = some c := by unfold adOf; split <;> exact hpk
    rcases StepFacts.flow_elim hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hx⟩
    · exact fun h0 => by rw [L4YAML.Proofs.ScannerContracts.scanFlowSequenceStart_flowLevel] at h0; omega
    · exact .of_vals (L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _)
        (by rw [(L4YAML.Proofs.StaleCursorFloor.scanFlowSequenceEnd_cursor hpk').2]; omega) rfl
    · exact fun h0 => by rw [L4YAML.Proofs.ScannerContracts.scanFlowMappingStart_flowLevel] at h0; omega
    · exact .of_vals (L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _)
        (by rw [(L4YAML.Proofs.StaleCursorFloor.scanFlowMappingEnd_cursor hpk').2]; omega) rfl
    · intro h0
      rw [L4YAML.Proofs.ScannerCorrectness.scanFlowEntry_preserves_flowLevel _ _ hx] at h0
      rcases flow_dispatch_bracket hf h0 with h | h <;> cases h
  · replace hb : scanNextToken_dispatchBlockIndicators (adOf p) c = .ok (some s') := hb
    rcases L4YAML.Proofs.PropsAdjacent.dispatchBlock_elim hb with ⟨-, hx⟩ | ⟨-, hx⟩ | ⟨-, hx⟩
    · exact fun _ => .inl (L4YAML.Proofs.PreprocessIndentStable.scanBlockEntry_simpleKeyAllowed hx)
    · exact fun _ => .inl (L4YAML.Proofs.PreprocessIndentStable.scanKey_simpleKeyAllowed hx)
    · exact fun _ => .inl (L4YAML.Proofs.PreprocessIndentStable.scanValue_simpleKeyAllowed hx)
  · replace hc : scanNextToken_dispatchContent (adOf p) c = .ok s' := hc
    have hpk' : (adOf p).peek? = some c := by unfold adOf; split <;> exact hpk
    intro h0
    have hfl : (adOf p).inFlow = false := by
      have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc
      simp [ScannerState.inFlow, ← this, h0]
    by_cases ha : c = '&'
    · subst ha; obtain ⟨n, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_anchor_tokens hc
      exact Armed.of_push hn (.inl rfl) h0
    by_cases hb : c = '!'
    · subst hb; obtain ⟨a, b, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tag_tokens hc
      exact Armed.of_push hn (.inl rfl) h0
    obtain ⟨t, ht, hn⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push hc ha hb
    rcases L4YAML.Proofs.LineOpenGuard.dispatchContent_col_pos_or_armed hfl ha hb hpk' hnd hc with ⟨-, h1, -⟩ | h1
    · exact .inl h1
    · exact Armed.of_push hn (.inr ⟨h1, by cases t <;> simp_all [YamlToken.isNodeBody, finished]⟩) h0

/-- **(b) along a scan.** -/
lemma armed_of_prefix {i : String} {s : ScannerState} (path : ScanPrefix i s) : Armed s := by
  cases path with
  | seed => exact fun _ => .inl (by
      unfold scanSeed; split
      · simp [ScannerState.consumeBOM, L4YAML.Proofs.ScannerCorrectness.advance_preserves_simpleKeyAllowed,
          ScannerState.emit, ScannerState.mk']
      · rfl)
  | step _ h => exact armed_step h

/-- A state whose last token is a finished node's has no property in front and is parked behind it. -/
lemma park_finished {s : ScannerState} {L : List PT} {v : PT} (h : s.tokens.toList = L ++ [v])
    (hv : finished v.val = true) : (propsOf s).isEmpty = true ∧ parkOf s = .finished := by
  have h1 : v.val.isNodeProperty = false ∧ (v.val == .placeholder) = false ∧ isDirective v.val = false := by
    cases hx : v.val <;> simp_all [finished, YamlToken.isNodeProperty, isDirective]
  have hp : propsOf s = [] := by simp [propsOf, h, h1.1, h1.2.1]
  refine ⟨by simp [hp], ?_⟩
  simp only [parkOf, hp, h, List.reverse_append, List.reverse_singleton, List.singleton_append]
  cases hx : v.val <;> simp_all [finished, YamlToken.isNodeProperty, isDirective]

/-- **allowed**, on the three facts its proof reads off the character: outside flow with no property in front, with
the cursor relation in front, no directive pending and the preprocessed state standing where the separations in front
of the cursor end, at an ns character that is neither `#` nor `:`, a simple key is allowed at the preprocessed state.
`&` and `!` are such characters. -/
lemma content_allowed_of {c : Char} {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hdp : p.directivesPresent = false)
    (hland : surf i p = skipSep (surf i s)) (hns : isNsChar c ∧ c ≠ '#')
    (hcol : c = ':' → Hd PlainP (skipSep (surf i s))) : p.simpleKeyAllowed = true := by
  rcases armed_of_prefix path hf with h | h | ⟨t, ht, h⟩
  · exact L4YAML.Proofs.StreamAccum.preprocess_simpleKeyAllowed_mono h hpre
  · rw [← L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent s p _ hpre, hdp] at h
    cases h
  obtain ⟨L, v, hl, rfl⟩ : ∃ L v, s.tokens.toList = L ++ [v] ∧ v.val = t := by
    simp only [vals, toks, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at ht
    obtain ⟨v, hv, rfl⟩ := ht
    obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.mp hv
    exact ⟨L, v, hL, rfl⟩
  rcases h with h | ⟨hcol, hfin⟩
  · simp [propsOf, hl, h] at hp
  obtain ⟨-, hpk⟩ := park_finished hl hfin
  obtain ⟨sp, hcorr⟩ := corr_of_prefix path
  have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  have hs : surf i s = sp := L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcorr
  have hnf : p.inFlow = false := by
    simp [ScannerState.inFlow, L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre, hf]
  obtain ⟨sp_mid, sp_ws, sp_prep, hd, hws, -, hcp, hor, -⟩ :=
    L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p c hcorr hpre
  have hpeek := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre
  have hscol : sp.col = s.col := by rw [← hs]; rfl
  rcases hd with ⟨-, -, -, hre⟩ | ⟨rfl, -⟩
  · exact (hre (by omega) hnf).2.2.1
  obtain rfl : sp_prep = sp_ws := hor.resolve_right (by rw [hpeek]; simp)
  obtain ⟨r, hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars p sp_prep _ hcp hpeek
  have hsp : skipSep (surf i s) = sp_prep := by
    rw [← hland]
    exact L4YAML.Tests.Guards.OwedHere.surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans hi) hcp
  have hstar : ∀ {x : SurfPos} {ch : Char}, x.chars.head? = some ch → ch ≠ ' ' → ch ≠ '\t' → ch ≠ c →
      GStar SSWhite x sp_prep → False := by
    intro x ch hx h1 h2 h3 hg
    cases hg with
    | nil => rw [hr] at hx; cases hx; exact h3 rfl
    | cons _ _ _ hw => cases hw <;> cases hx <;> simp at h1 h2
  obtain ⟨fin, ev, hC, -⟩ := hC
  cases hC; rename_i m e₁ e₂ hH hTR
  simp only [OwedStatement.Head, hf, ↓reduceIte, BlockHead, hp, hpk] at hH
  cases hH with
  | right _ _ _ h =>
    have h0 := h.2
    generalize surf i s = a at h hsp
    obtain ⟨-, h⟩ := h
    cases h; rename_i hl _
    obtain ⟨⟨m', ho, hc⟩, -⟩ := hl
    cases hc; rename_i r' col' hv
    have : skipSep a = ⟨':' :: r', col'⟩ := by
      cases ho with
      | none => exact skipSep_stop (s := ⟨':' :: r', col'⟩) (by simp [SepStop])
      | some _ hs => rw [sepInLine_skip hs]; exact skipSep_stop (s := ⟨':' :: r', col'⟩) (by simp [SepStop])
    rw [hsp] at this; rw [this] at hr; cases hr; exact (L4YAML.Tests.Guards.OwedHere.colonVal_clash h0 (hcol rfl)).elim
  | left _ _ _ h =>
    rw [hs] at h
    obtain ⟨-, h, h3⟩ := h
    rcases h with rfl | h | ⟨-, m₁, ht, -⟩
    · rcases h3 with h3 | h3 | h3
      · exact (h3 rfl).elim
      · cases hws with
        | nil => rw [hr] at h3; cases h3
        | cons _ _ _ hw => cases hw <;> simp at h3
      · omega
    · exact (comments_whites_clash h (by omega) hws ⟨c, r, sp_prep.col, by rw [← hr], hns⟩).elim
    · cases ht
      exact (hstar (ch := '#') rfl (by decide) (by decide) (Ne.symm hns.2) hws).elim

/-- **allowed** at a non-space character that is neither `#` nor `:`: `content_allowed_of` where the `:` is not asked. -/
lemma content_allowed_ns {c : Char} {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hdp : p.directivesPresent = false)
    (hland : surf i p = skipSep (surf i s)) (hns : isNsChar c ∧ c ≠ '#') (hcol : c ≠ ':') : p.simpleKeyAllowed = true :=
  content_allowed_of path hf hp hC hpre hdp hland hns fun h => (hcol h).elim

/-- **allowed** at a character that starts a node and no property (`PlainP`): `content_allowed_ns` at it. -/
lemma content_allowed {c : Char} {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hdp : p.directivesPresent = false)
    (hland : surf i p = skipSep (surf i s)) (hch : ∀ r, PlainP c r) : p.simpleKeyAllowed = true :=
  content_allowed_ns path hf hp hC hpre hdp hland ⟨(hch []).1.1, (hch []).1.2.1⟩ fun h => by
    simpa [blankHead] using (hch []).1.2.2.2.2 (.inr (.inl h))

/-! ### (c) The step's own facts -/

/-- The tokens an unwind adds are block ends at the cursor. -/
lemma unwind_added (col : Int) (fuel : Nat) : ∀ s : ScannerState, ∃ E : List PT,
    (unwindIndentsLoop s col fuel).tokens.toList = s.tokens.toList ++ E ∧
      ∀ t ∈ E, t.val = .blockEnd ∧ t.pos.offset = s.offset := by
  induction fuel with
  | zero => exact fun s => ⟨[], by simp [unwindIndentsLoop]⟩
  | succ n ih =>
    intro s
    unfold unwindIndentsLoop
    split
    · obtain ⟨E, hE, hE'⟩ := ih _
      refine ⟨⟨s.currentPos, .blockEnd, s.currentPos⟩ :: E, by rw [hE]; simp [ScannerState.emit], ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨rfl, rfl⟩
      · exact hE' t ht
    · exact ⟨[], by simp⟩

/-- The token a step at a `*` pushes is an alias. -/
lemma alias_token {s s' : ScannerState} (hok : scanNextToken_dispatchContent s '*' = .ok s') :
    ∃ n, s'.tokens = s.tokens.push ⟨s.currentPos, .alias n, s.currentPos⟩ := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i h_eq; exact absurd h_eq (by decide)
  · split at hok
    · split at hok
      · simp at hok
      · split at hok
        · simp at hok
        · generalize h_al : scanAnchorOrAlias s false = al_result at hok
          cases al_result with
          | error => simp at hok
          | ok s_al =>
            dsimp only [] at hok
            split at hok
            · simp at hok
            · have h := Except.ok.inj hok; subst h
              obtain ⟨n, hn⟩ := L4YAML.Proofs.StreamAccum.scanAnchorOrAlias_tokens h_al
              exact ⟨n, by simpa using hn⟩
    · rename_i h; exact absurd rfl h

/-- **added**: a step that pushes one token at the cursor behind preprocessing adds block ends and placeholders,
then that token, none in front of the cursor. -/
lemma content_added {c : Char} {tv : YamlToken} {s p s' : ScannerState}
    (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (htok : s'.tokens = (adOf p).tokens.push ⟨(adOf p).currentPos, tv, (adOf p).currentPos⟩) : ∃ (N : List PT) (v : PT),
    s'.tokens.toList = s.tokens.toList ++ N ++ [v] ∧ v.val = tv ∧ s.offset ≤ v.pos.offset ∧
      ∀ t ∈ N, (t.val = .blockEnd ∨ t.val = .placeholder) ∧ s.offset ≤ t.pos.offset := by
  obtain ⟨u, k, hsk, rfl, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have hko := L4YAML.Proofs.ScannerCorrectness.preprocess_offset_ge s _ _ hpre
  have hkt := L4YAML.Proofs.ScannerCorrectness.skipToContent_preserves_tokens s k hsk
  have huo : u.offset = (closeStaleExplicitKey (saveSimpleKey u)).offset := by
    simp [L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_offset, saveSimpleKey]
    split <;> (try split) <;> rfl
  obtain ⟨E, hE, hE'⟩ : ∃ E : List PT, u.tokens.toList = s.tokens.toList ++ E ∧
      ∀ t ∈ E, t.val = .blockEnd ∧ t.pos.offset = u.offset := by
    rcases hu with rfl | rfl
    · exact ⟨[], by simp [hkt], nofun⟩
    · obtain ⟨E, h1, h2⟩ := unwind_added k.col k.indents.size k
      exact ⟨E, by rw [← hkt]; exact h1, fun t ht => by
        rw [show ({ unwindIndents k k.col with needIndentCheck := false } : ScannerState).offset = k.offset from
          L4YAML.Proofs.ScannerCorrectness.unwindIndents_offset_eq _ _]; exact h2 t ht⟩
  obtain ⟨S, hS, hS'⟩ : ∃ S : List PT, (saveSimpleKey u).tokens.toList = u.tokens.toList ++ S ∧
      ∀ t ∈ S, t.val = .placeholder ∧ t.pos.offset = u.offset := by
    unfold saveSimpleKey
    split
    · exact ⟨[], by simp, nofun⟩
    · split
      · exact ⟨[⟨u.currentPos, .placeholder, u.currentPos⟩, ⟨u.currentPos, .placeholder, u.currentPos⟩], by simp,
          fun t ht => by simp at ht; subst ht; exact ⟨rfl, rfl⟩⟩
      · exact ⟨[], by simp, nofun⟩
  have hn := htok
  have hat : (adOf (closeStaleExplicitKey (saveSimpleKey u))).tokens = (saveSimpleKey u).tokens := by
    unfold adOf; split <;> simp
  refine ⟨E ++ S, { pos := (adOf (closeStaleExplicitKey (saveSimpleKey u))).currentPos, val := tv }, by
    rw [hn, Array.toList_push, hat, hS, hE]; simp, ?_, ?_, ?_⟩
  · rfl
  · show s.offset ≤ (adOf _).offset
    unfold adOf; split <;> exact hko
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨.inl (hE' x hx).1, by rw [(hE' x hx).2, huo]; exact hko⟩
    · exact ⟨.inr (hS' x hx).1, by rw [(hS' x hx).2, huo]; exact hko⟩

/-- The `?` state of a level is unchanged by tokens that are neither `?` nor `:` and do not sit on a `?` that
is the last token in front. -/
lemma explicitOpen_append (i : String) {s s' : ScannerState} {M : List PT} (w : Nat)
    (h : s'.tokens.toList.reverse = M ++ s.tokens.toList.reverse) (hne : M ≠ [])
    (hM : ∀ t ∈ M, t.val ≠ .key ∧ t.val ≠ .value)
    (hk : ∀ k ∈ s.tokens.toList.reverse.head?, k.val = .key → ∀ t ∈ M, t.pos.offset ≠ k.pos.offset) :
    explicitOpen i s' w = explicitOpen i s w := by
  unfold explicitOpen explicitKey
  simp only [h]
  generalize s.tokens.toList.reverse = R at hk ⊢
  have ht : ∀ (M : List PT), (∀ t ∈ M, t.val ≠ .key ∧ t.val ≠ .value) →
      (M ++ R).takeWhile (fun t => !(t.val == .key && t.pos.col == w)) =
        M ++ R.takeWhile (fun t => !(t.val == .key && t.pos.col == w)) := by
    intro M hM
    induction M with
    | nil => rfl
    | cons a M ih =>
      have := (hM a (by simp)).1
      rw [List.cons_append, List.takeWhile_cons_of_pos (by simp [this]), ih fun t ht => hM t (by simp [ht])]; rfl
  have hv : M.any (fun t => t.val == .value && t.pos.col == w) = false := by
    simp only [List.any_eq_false]; intro t ht; simp [(hM t ht).2]
  simp only [ht M hM, List.length_append, List.any_append, hv, Bool.false_or]
  rw [show List.drop (M.length + (R.takeWhile fun t => !(t.val == .key && t.pos.col == w)).length) (M ++ R) =
    List.drop (R.takeWhile fun t => !(t.val == .key && t.pos.col == w)).length R by simp [List.drop_append]]
  generalize hA : R.takeWhile (fun t => !(t.val == .key && t.pos.col == w)) = A
  rcases A with _ | ⟨a, A⟩
  · simp only [List.append_nil, List.length_nil, List.drop_zero, List.getLast?_nil, Option.map_none,
      Option.getD_none, Bool.and_true, List.any_nil, Bool.not_false]
    rcases R with _ | ⟨k, R⟩
    · rfl
    · have hkk : k.val = .key := by
        simp only [List.takeWhile_cons] at hA
        split at hA
        · cases hA
        · rename_i hx; simp at hx; exact hx.1
      obtain ⟨m, hm⟩ : ∃ m, M.getLast? = some m := by
        cases hx : M.getLast? with
        | none => exact (hne (List.getLast?_eq_none_iff.mp hx)).elim
        | some m => exact ⟨m, rfl⟩
      simp [hm, hk k rfl hkk m (List.mem_of_getLast? hm)]
  · rw [List.getLast?_append, show (a :: A).getLast? = some ((a :: A).getLast (by simp)) from
      List.getLast?_eq_some_getLast (by simp), Option.some_or]

/-- **no directive**: a step at a character other than `%` whose last token is no document marker has no directive
pending at the preprocessed state. -/
lemma content_no_directive {c : Char} {s p s' : ScannerState} (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hne : c ≠ '%')
    (hlast : ∀ t, (vals s').getLast? = some t → t ≠ .documentStart ∧ t ≠ .documentEnd) : p.directivesPresent = false := by
  obtain ⟨p', c', hpre', hk⟩ := step_kind h
  rw [hpre] at hpre'
  obtain ⟨rfl, rfl⟩ : p = p' ∧ c = c' := by simpa using hpre'
  rcases hk with ⟨hx, -⟩ | (⟨-, rfl⟩ | ⟨-, he⟩) | ⟨hdp, -⟩ | ⟨-, hdp, -⟩ | ⟨-, -, hdp, -⟩
  · exact (hne hx).elim
  · exact ((hlast _ (by rw [(L4YAML.Proofs.DirectiveRuns.scanDocumentStart_fields p).1]; simp)).1 rfl).elim
  · exact ((hlast _ (by rw [(L4YAML.Proofs.DirectiveRuns.scanDocumentEnd_fields p s' he).1]; simp)).2 rfl).elim
  all_goals exact hdp

/-- **(c)**: the alias step's own facts outside flow: it stays outside flow, leaves no property in front, parks
behind a finished node, reads an alias node from the separation's end, and changes no level's `?` state. -/
lemma alias_step {i : String} {s p s' : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') :
    s'.flowLevel = 0 ∧ (propsOf s').isEmpty = true ∧ parkOf s' = .finished ∧
      SCNsAliasNode (skipSep (surf i s)) (surf i s') ∧ ∀ w, explicitOpen i s' w = explicitOpen i s w := by
  obtain ⟨n, hn⟩ := alias_token hc
  obtain ⟨N, v, hl, hv, hvo, hN⟩ := content_added hpre hn
  obtain ⟨hp', hpk'⟩ := park_finished (L := s.tokens.toList ++ N) hl (by rw [hv]; rfl)
  have hfa : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
  refine ⟨by rw [L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc, hfa,
    L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre, hf], hp', hpk', ?_, fun w => ?_⟩
  · obtain ⟨sp, hcorr⟩ := corr_of_prefix path
    have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
    obtain ⟨-, -, sp_prep, -, -, -, hcp, -⟩ :=
      L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p '*' hcorr hpre
    have hca : ScannerSurfCorr (adOf p) sp_prep := L4YAML.Proofs.StreamAccum.corr_of_allowDirectives_update hcp
    obtain ⟨sp', hal, -, hc'⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_aliasNode_prod (adOf p) sp_prep hca
      (by unfold adOf; split <;> exact L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre) hc
    rw [← surf_preprocess path hpre, L4YAML.Tests.Guards.OwedHere.surf_of_corr
      ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans hi) hcp,
      L4YAML.Tests.Guards.OwedHere.surf_of_corr
        (L4YAML.Tests.Guards.OwedHere.input_of_prefix (path.step h)) hc']
    exact hal
  · refine explicitOpen_append i w (M := v :: N.reverse) (by simp [hl]) (by simp) ?_ ?_
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · rw [hv]; exact ⟨nofun, nofun⟩
      · rcases (hN t (List.mem_reverse.mp ht)).1 with e | e <;> rw [e] <;> exact ⟨nofun, nofun⟩
    · intro k hk hkk t ht
      obtain ⟨L, hL⟩ : ∃ L, s.tokens.toList = L ++ [k] := by
        rw [List.head?_reverse] at hk; exact List.getLast?_eq_some_iff.mp hk
      have ho := (offset_behind_indicator path hL (wd := 1) (by rw [hkk]; rfl)).1
      rcases List.mem_cons.mp ht with rfl | ht
      · omega
      · have := (hN t (List.mem_reverse.mp ht)).2; omega

/-- A `?` entry's `:` is not an implicit key's. -/
lemma explicit_not_implicit {i : String} {s : ScannerState} {w : Nat} (h : explicitKey i s w = true) :
    implicitKeyAt s.tokens.toList w = false := by
  unfold explicitKey at h
  unfold implicitKeyAt
  dsimp only at h ⊢
  generalize s.tokens.toList.reverse = R at h ⊢
  generalize R.takeWhile (fun t => !(t.val == .key && t.pos.col == w)) = A at h ⊢
  cases hd : (R.drop A.length).head? <;> cases hg : A.getLast? <;> simp_all

/-! ### (d) The assembly -/

/-- **The alias step outside flow with no property in front keeps the cursor**, on `ColonAtIndent s` alone (the
`:` of a `?` entry sits at its level's column: swept over the scans of `P910`, not proved).  This is not
`Leaf .here .alias`: the leaf also quantifies over flow states and over states with a property in front. -/
lemma cursor_alias_block {i : String} {s p s' : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s) (hCI : ColonAtIndent s)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') : Cursor i s' := by
  obtain ⟨hf', hp', hpk', ha, hE⟩ := alias_step path hf h hpre hc
  have hp0 : propsOf s = [] := List.isEmpty_iff.mp hp
  have hpf : p.flowLevel = 0 := by rw [L4YAML.Proofs.FlowSync.preprocess_preserves_flowLevel s p _ hpre, hf]
  have hsp := surf_preprocess path hpre
  have hpc : (skipSep (surf i s)).col = p.col := by rw [← hsp]; rfl
  have htw := topWidth_eq path
  refine L4YAML.Tests.Guards.OwedHere.cursor_alias hf hp hC ?_ ?_ ?_ (doc_levels path hp) hf' hp' hpk' ha
    (fun l _ => hE l.width)
    (by rw [hpc]; exact alias_levels path hf hpre hc) ?_
  · obtain ⟨sp, hcorr⟩ := corr_of_prefix path
    obtain ⟨-, -, sp_prep, -, -, -, hcp, -⟩ :=
      L4YAML.Proofs.StreamAccum.preprocess_some_ssl_comments_anyCol s sp p '*' hcorr hpre
    obtain ⟨r, hr⟩ := L4YAML.Proofs.ScannerCoupling.peek_some_chars p sp_prep _ hcp
      (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq s p _ hpre)
    rw [← hsp, L4YAML.Tests.Guards.OwedHere.surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans
      (L4YAML.Tests.Guards.OwedHere.input_of_prefix path)) hcp, hr]; rfl
  · intro hk _
    obtain ⟨L, v, hl, hv⟩ := park_last path hp0 (k := .value) rfl hk
    have := surf_col_behind_value path hf hl hv
    have h1 := (offset_behind_indicator path hl (wd := 1) (by rw [hv]; rfl)).2.2
    have h2 : (surf i s).col = s.col := rfl
    rw [htw]; omega
  · rintro (hk | hk | ⟨hk, he⟩)
    · obtain ⟨L, v, hl, hv⟩ := park_last path hp0 (k := .blockEntry) rfl hk
      have := surf_col_behind_indicator path hf hl (.inl hv)
      have h1 := (offset_behind_indicator path hl (wd := 1) (by rw [hv]; rfl)).2.2
      have h2 : (surf i s).col = s.col := rfl
      rw [htw]; omega
    · obtain ⟨L, v, hl, hv⟩ := park_last path hp0 (k := .key) rfl hk
      have := surf_col_behind_indicator path hf hl (.inr hv)
      have h1 := (offset_behind_indicator path hl (wd := 1) (by rw [hv]; rfl)).2.2
      have h2 : (surf i s).col = s.col := rfl
      rw [htw]; omega
    · obtain ⟨L, v, hl, hv⟩ := park_last path hp0 (k := .value) rfl hk
      have h1 := (offset_behind_indicator path hl (wd := 1) (by rw [hv]; rfl)).2.2
      have h2 : (surf i s).col = s.col := rfl
      rcases hCI hf v (by rw [← Array.getLast?_toList, hl]; simp) hv with h3 | h3
      · rw [htw]; omega
      · rw [← htw, explicit_not_implicit he] at h3; cases h3
  · intro u e r col _ _
    rw [hpc]
    obtain ⟨n, hn⟩ := alias_token hc
    exact alias_key_saved hpre hpf (content_allowed path hf hp hC hpre (content_no_directive h hpre (by decide)
      fun t ht => by
        obtain rfl : YamlToken.alias n = t := by simpa [vals, toks, hn] using ht
        exact ⟨nofun, nofun⟩) (surf_preprocess path hpre) fun r => by
      simp [PlainP, FlowP, PropP, isNsChar] <;> decide) hc

/-- **The same with no premise**: `ColonAtIndent s` is the library's `colonAtIndent_of_prefix`, from the saved
key's slot (`kept_along`) and `LiveKeyTop` along the scan.  Still not `Leaf .here .alias`: flow states and states
with a property in front are not covered. -/
lemma cursor_alias_block_of_prefix {i : String} {s p s' : ScannerState} (path : ScanPrefix i s)
    (hf : s.flowLevel = 0) (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (h : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') : Cursor i s' :=
  cursor_alias_block path hf hp hC (L4YAML.Proofs.KeySlot.colonAtIndent_of_prefix path) h hpre hc

end L4YAML.Tests.Guards.OwedStepFacts
