import Tests.Guards.Proofs.OwedAliasStep
import Tests.Guards.Proofs.BlockBareWalk

/-!
# Item 958 — the alias step's three scanner facts over the leading character (a price, not a replacement)

`alias_added`, `star_no_directive` and `alias_allowed` (`OwedAliasStep.lean`) are stated at a `*`; item 956 copied them
at a `"`.  Here each is stated once over the character the step's preprocessing stops at, with what the character
gave as a hypothesis.  Nothing calls these yet and no proved lemma is edited: the file measures what the
generalisation costs.
-/

namespace L4YAML.Tests.Guards.OwedStepFacts
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs StepFacts
open L4YAML.Proofs.DirectiveRuns (vals toks)
open L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Tests.Guards.OwedHere (CP)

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

/-- **allowed**: outside flow with no property in front, with the cursor relation in front, no directive pending and
the preprocessed state standing where the separations in front of the cursor end, at a character that starts a
node and no property (`CP`), a simple key is allowed at the preprocessed state. -/
lemma content_allowed {c : Char} {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hdp : p.directivesPresent = false)
    (hland : surf i p = skipSep (surf i s)) (hch : ∀ r, CP c r) : p.simpleKeyAllowed = true := by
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
  have hq := hch r
  have hcp' : Hd CP (skipSep (surf i s)) := ⟨c, r, sp_prep.col, by rw [hsp, ← hr], hq⟩
  have hns : isNsChar c ∧ c ≠ '#' := ⟨hq.1.1, hq.1.2.1⟩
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
    exact (L4YAML.Tests.Guards.OwedHere.colonVal_clash h.2 hcp').elim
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

/-! ## The statements at `*`, `"`, `'`, and where a hypothesis fails

At `*` each gives the alias statement back, so a caller of the three would not change.  At a quote the hypotheses are
`QuoteReadingAt.landing`, `BlockBareWalk.q_cp` and the scalar's token.  At `-` `.` `%` `?` `:` `&` `!` `CP` fails, and
`content_no_directive`'s `c ≠ '%'` fails at `%`: the rows (`LeadingCharRows.lean`) show the conclusions failing there. -/

example {s p s' : ScannerState} (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') : ∃ (N : List PT) (v : PT),
    s'.tokens.toList = s.tokens.toList ++ N ++ [v] ∧ (∃ n, v.val = .alias n) ∧ s.offset ≤ v.pos.offset ∧
      ∀ t ∈ N, (t.val = .blockEnd ∨ t.val = .placeholder) ∧ s.offset ≤ t.pos.offset := by
  obtain ⟨n, hn⟩ := alias_token hc
  obtain ⟨N, v, h1, h2, h3⟩ := content_added hpre hn
  exact ⟨N, v, h1, ⟨n, h2⟩, h3⟩

example {s p s' : ScannerState} (h : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, '*')))
    (hc : scanNextToken_dispatchContent (adOf p) '*' = .ok s') : p.directivesPresent = false := by
  obtain ⟨n, hn⟩ := alias_token hc
  refine content_no_directive h hpre (by decide) fun t ht => ?_
  obtain rfl : YamlToken.alias n = t := by simpa [vals, toks, hn] using ht
  exact ⟨nofun, nofun⟩

example {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, '*'))) (hdp : p.directivesPresent = false) :
    p.simpleKeyAllowed = true := by
  exact content_allowed path hf hp hC hpre hdp (surf_preprocess path hpre) fun r => by
    simp [CP, FlowP, PropP, isNsChar] <;> decide

/-- at either quote: the landing and `CP` are proved, for any state -/
example {c : Char} {i : String} {s p : ScannerState} (path : ScanPrefix i s) (hf : s.flowLevel = 0)
    (hp : (propsOf s).isEmpty = true) (hC : Cursor i s) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (hdp : p.directivesPresent = false) (hc : c = '"' ∨ c = '\'') {q : SurfPos} (hq : ScannerSurfCorr p q) :
    p.simpleKeyAllowed = true := by
  obtain ⟨h1, -⟩ := L4YAML.Tests.Guards.QuoteReadingAt.landing path hpre hq hc
  refine content_allowed path hf hp hC hpre hdp ?_ fun r => L4YAML.Tests.Guards.QuoteReadingAt.q_cp hc
  rw [h1]
  exact L4YAML.Tests.Guards.OwedHere.surf_of_corr ((L4YAML.Proofs.TabIndentBridge.preprocess_input hpre).trans
    (L4YAML.Tests.Guards.OwedHere.input_of_prefix path)) hq

example (r : List Char) : ∀ c ∈ ['-', '.', '%', '?', ':', '&', '!'], ¬ CP c r := by
  simp [CP, PropP]

end L4YAML.Tests.Guards.OwedStepFacts
