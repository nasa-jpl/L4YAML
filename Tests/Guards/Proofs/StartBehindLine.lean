module

public import Tests.Guards.Proofs.StartBehindColon

/-! # Item 1052 — behind a scalar or an alias a content step stands on a later line: a fact of the scanner,
true off the language too (`G` along the scan, read by `behind_body`, which also feeds item 1053).  Nothing is paid. -/

@[expose] public section
namespace L4YAML.Tests.Guards.StartBehindLine
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed levelsOf adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedLeafOrder
open L4YAML.Tests.Guards.OwedAliasRest (lastIs)
open L4YAML.Tests.Guards.StartRestSplit L4YAML.Tests.Guards.StartBehindNode L4YAML.Tests.Guards.StartBehindScan
open L4YAML.Tests.Guards.StartBehindColon
open L4YAML.Tests.Guards.PositionalStepFacts (PT cursorOf)
open L4YAML.Proofs.DirectiveRuns (vals toks)
open L4YAML.Proofs.ScalarWalkColFloor L4YAML.Proofs.ColFloor

/-- What ends a node on its line: the end of input, `:`, `#`, a break, or a character no plain scalar holds. -/
def Stop (q : ScannerState) : Prop :=
  q.peek? = none ∨ ∃ c, q.peek? = some c ∧
    (c = ':' ∨ c = '#' ∨ isLineBreakBool c = true ∨ isPrintableBool c = false ∨ c = '\uFEFF')

lemma stop_of_trailing {s : ScannerState} {ie : Nat} (h : TrailingFollower s ie) : Stop (skipWhitespace s) := by
  rcases TrailingFollower.skipWhitespace_peek h with h | ⟨c, hc, h | h | h⟩
  · exact .inl h
  · exact .inr ⟨c, hc, .inr (.inr (.inl h))⟩
  · exact .inr ⟨c, hc, .inr (.inl h)⟩
  · exact .inr ⟨c, hc, .inl h⟩

/-- Restates `ColFloor.PlainFollower.keyFollower` for `Stop`. -/
lemma stop_of_plain {s : ScannerState} (hp : PlainFollower s)
    (hnb : ¬ (s.col = 0 ∧ atDocumentBoundary s = true)) : Stop (skipWhitespace s) := by
  rcases hp with h | ⟨c, hc, hset⟩ | h
  · left; rw [skipWhitespace_eq_of_peek_none h]; exact h
  · have hws : isWhiteSpaceBool c = false := by
      rcases hset with h | h | h | h | h
      · subst h; decide
      · subst h; decide
      · exact isWhiteSpaceBool_false_of_break h
      · cases hw : isWhiteSpaceBool c with
        | false => rfl
        | true =>
          exfalso
          simp only [isWhiteSpaceBool, isSpaceBool, isTabBool, Bool.or_eq_true, beq_iff_eq] at hw
          rcases hw with rfl | rfl <;> (revert h; decide)
      · subst h; decide
    exact .inr ⟨c, by rw [skipWhitespace_eq_of_not_ws hc hws]; exact hc, hset⟩
  · exact (hnb h).elim

/-- A skip that stays on its line keeps the owed indent check (restates `StreamBridge.skipToContentLoop_allowed_of_line_eq`). -/
lemma loop_nic (fuel : Nat) : ∀ {s s' : ScannerState}, skipToContentLoop s fuel = .ok s' → s'.line = s.line →
    s'.needIndentCheck = s.needIndentCheck := by
  induction fuel with
  | zero =>
    intro s s' h _
    unfold skipToContentLoop at h
    injection h with h_eq; subst h_eq; rfl
  | succ fuel' ih =>
    intro s s' h h_line
    unfold skipToContentLoop at h
    split at h
    · cases h
    · rename_i s1 hws
      have h_l1 : s1.line = s.line := L4YAML.Scanner.skipToContentWs_preserves_line s s1 hws
      have h_l2 : (skipToContentComment s1).line = s1.line :=
        L4YAML.Scanner.skipToContentComment_preserves_line s1
      have h_a : (skipToContentComment s1).needIndentCheck = s.needIndentCheck :=
        (L4YAML.Scanner.skipToContentComment_preserves_needIndentCheck s1).trans
          (L4YAML.Scanner.skipToContentWs_preserves_needIndentCheck s s1 hws)
      dsimp only [] at h
      split at h
      · rename_i c hpk
        split at h
        · rename_i hlb
          exfalso
          have h_l3 := L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ
            (skipToContentComment s1) c hpk hlb
          split at h
          · have h_rec0 := L4YAML.Proofs.StaleCursorFloor.skipToContentLoop_line_ge fuel' h
            have h_rec : (consumeNewline (skipToContentComment s1)).line ≤ s'.line := h_rec0
            omega
          · have h_rec := L4YAML.Proofs.StaleCursorFloor.skipToContentLoop_line_ge fuel' h
            omega
        · injection h with h_eq; subst h_eq; exact h_a
      · injection h with h_eq; subst h_eq; exact h_a

lemma body_end {s_orig s_nl s' : ScannerState} {chomp : ChompStyle}
    {expl : Option Nat} {isLit : Bool} {startPos : YamlPos} (hs : s_nl.peek? = none)
    (h : scanBlockScalarBody s_orig s_nl chomp expl isLit startPos = .ok s') : s'.peek? = none := by
  unfold scanBlockScalarBody at h
  simp only [] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h; (try dsimp only))
  all_goals (rw [L4YAML.Proofs.LineOpenGuard.collectBlockScalarLoop_atEnd hs]; exact hs)

/-- A block scalar ends on a later line, or at the end of input. -/
lemma block_line {q s' : ScannerState} {c : Char} (hpk : q.peek? = some c) (hnb : isLineBreakBool c = false)
    (hok : scanBlockScalar q = .ok s') : q.line ≤ s'.line ∧ (q.line < s'.line ∨ s'.peek? = none) := by
  have hl_hdr : (scanBlockScalarSkipComment
      (skipWhitespace (parseBlockHeaderLoop q.advance .clip none 2).2.2)).line = q.line := by
    rw [scanBlockScalarSkipComment_line, skipWhitespace_preserves_line, parseBlockHeaderLoop_line,
      (Forward.advance_of_nb hpk hnb).1]
  unfold scanBlockScalar at hok
  dsimp only [] at hok
  split at hok
  · cases hok
  · rename_i s_nl hnl
    have hf_body : s_nl.line ≤ s'.line := by
      rcases scanBlockScalarBody_forward hok with h | h
      · omega
      · omega
    unfold scanBlockScalarConsumeNewline at hnl
    split at hnl
    · rename_i c₀ hpk₀
      split at hnl
      · rename_i hbr₀
        have := Except.ok.inj hnl; subst this
        have := L4YAML.Proofs.ScalarProduction.consumeNewline_line_succ _ c₀ hpk₀ hbr₀
        exact ⟨by omega, .inl (by omega)⟩
      · split at hnl
        · rename_i hnomore
          have hs_eq := Except.ok.inj hnl
          refine ⟨by rw [← hs_eq] at hf_body; omega, .inr (body_end ?_ hok)⟩
          rw [← hs_eq]
          unfold ScannerState.peek?; rw [ite_eq_right]
          simp only [Bool.not_eq_true', ScannerState.hasMore, decide_eq_false_iff_not] at hnomore
          exact hnomore
        · cases hnl
    · rename_i hpk₀
      have hs_eq := Except.ok.inj hnl
      exact ⟨by rw [← hs_eq] at hf_body; omega, .inr (body_end (by rw [← hs_eq]; exact hpk₀) hok)⟩

lemma content_printable {q s' : ScannerState} {c : Char} (hok : scanNextToken_dispatchContent q c = .ok s') :
    isPrintableBool c = true ∧ c ≠ '\uFEFF' := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i h; obtain rfl : c = '&' := by simpa using h
    exact ⟨by decide, by decide⟩
  split at hok
  · rename_i h; obtain rfl : c = '*' := by simpa using h
    exact ⟨by decide, by decide⟩
  split at hok
  · rename_i h; obtain rfl : c = '!' := by simpa using h
    exact ⟨by decide, by decide⟩
  split at hok
  · rename_i h
    have : c = '|' ∨ c = '>' := by simpa using h
    rcases this with rfl | rfl <;> exact ⟨by decide, by decide⟩
  split at hok
  · rename_i h; obtain rfl : c = '"' := by simpa using h
    exact ⟨by decide, by decide⟩
  split at hok
  · rename_i h; obtain rfl : c = '\'' := by simpa using h
    exact ⟨by decide, by decide⟩
  split at hok
  · rename_i h
    unfold canStartPlainScalarBool at h
    split at h
    · rename_i h3
      rcases h3 with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact ⟨h.1.2, h.2⟩
  · simp at hok

/-- Restates `StreamAccum.dispatchContent_blockScalar_ska`'s dispatcher split. -/
lemma content_block {q s' : ScannerState} {c : Char} (hbs : c = '|' ∨ c = '>')
    (hok : scanNextToken_dispatchContent q c = .ok s') : scanBlockScalar q = .ok s' := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i heq
    have : c = '&' := by simpa using heq
    rcases hbs with rfl | rfl <;> simp at this
  split at hok
  · rename_i heq
    have : c = '*' := by simpa using heq
    rcases hbs with rfl | rfl <;> simp at this
  split at hok
  · rename_i heq
    have : c = '!' := by simpa using heq
    rcases hbs with rfl | rfl <;> simp at this
  split at hok
  · exact L4YAML.Proofs.BlockScalarFlowGuard.peel_blockScalarGuard hok
  · rename_i h; rcases hbs with rfl | rfl <;> simp at h

/-- What a scalar or an alias outside flow leaves behind it (restates `ColFloor.dispatchContent_LiveKeyTop`'s split). -/
lemma body_follow {q s' : ScannerState} {c : Char} (hpk : q.peek? = some c) (hnb : isLineBreakBool c = false)
    (hok : scanNextToken_dispatchContent q c = .ok s') (hin : q.inFlow = false)
    (hnd : (q.col == 0 && atDocumentBoundary q) = false)
    (hc : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>') :
    q.line ≤ s'.line ∧ ((q.line < s'.line ∧ s'.col = 0) ∨ Stop (skipWhitespace s')) := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i h; simp [hc.1] at h
  split at hok
  · split at hok
    · simp at hok
    split at hok
    · simp at hok
    · generalize h_al : scanAnchorOrAlias q false = al at hok
      cases al with
      | error e => simp at hok
      | ok s_a =>
        have hv : validateAliasClose s_a = .ok () ∧ s_a = s' := by
          split at hok
          all_goals first
            | (rename_i u h_u
               have hu : s_a = u := Except.ok.inj h_u
               subst hu
               split at hok
               all_goals first
                 | (rename_i v h_v; exact ⟨by rw [h_v], Except.ok.inj hok⟩)
                 | cases hok)
            | cases hok
        obtain ⟨h_v, rfl⟩ := hv
        obtain ⟨hl, -, -⟩ := L4YAML.Proofs.StaleCursorFloor.scanAnchorOrAlias_cursor hpk hnb h_al
        have hfl := L4YAML.Proofs.ScannerCorrectness.scanAnchorOrAlias_preserves_flowLevel q false s_a h_al
        have hflow : s_a.inFlow = false := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
        exact ⟨Nat.le_of_eq hl.symm, .inr (stop_of_trailing (validateAliasClose_follower h_v hflow))⟩
  split at hok
  · rename_i h; simp [hc.2.1] at h
  split at hok
  · rename_i h; simp [hc.2.2.1, hc.2.2.2] at h
  split at hok
  · rename_i h_c
    split at hok
    · simp at hok
    · rename_i s_dq h_dq
      have h_cq : c = '"' := by simpa using h_c
      subst h_cq
      have hs'' := (Except.ok.inj hok).symm
      have hfields : s'.line = s_dq.line ∧ s'.input = s_dq.input ∧ s'.offset = s_dq.offset ∧
          s'.inputEnd = s_dq.inputEnd := by
        subst hs''; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨h5, h7, h8, h9⟩ := hfields
      exact ⟨by rw [h5]; exact scanDoubleQuoted_line_ge hpk h_dq,
        .inr (stop_of_trailing ((scanDoubleQuoted_follower h_dq hin).congr h7.symm h8.symm h9.symm))⟩
  split at hok
  · rename_i h_c
    split at hok
    · simp at hok
    · rename_i s_sq h_sq
      have h_cq : c = '\'' := by simpa using h_c
      subst h_cq
      have hs'' := (Except.ok.inj hok).symm
      have hfields : s'.line = s_sq.line ∧ s'.input = s_sq.input ∧ s'.offset = s_sq.offset ∧
          s'.inputEnd = s_sq.inputEnd := by
        subst hs''; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨h5, h7, h8, h9⟩ := hfields
      exact ⟨by rw [h5]; exact scanSingleQuoted_line_ge hpk h_sq,
        .inr (stop_of_trailing ((scanSingleQuoted_follower h_sq hin).congr h7.symm h8.symm h9.symm))⟩
  split at hok
  · have hline : q.line ≤ s'.line := by
      unfold scanPlainScalar at hok
      simp only [bind, Except.bind] at hok
      split at hok
      · cases hok
      · rename_i r h_loop
        have h_eq := Except.ok.inj hok
        have h_line : s'.line = r.state.line := by rw [← h_eq]; rfl
        rw [h_line]
        exact L4YAML.Proofs.ScalarProduction.collectPlainScalarLoop_line_le q "" "" _ q.inFlow _
          q.inputEnd h_loop
    refine ⟨hline, ?_⟩
    by_cases hl : s'.line = q.line
    · right
      apply stop_of_plain (scanPlainScalar_follower hok hin)
      rintro ⟨hc0, hb⟩
      have hcge := scanPlainScalar_sameline_col_ge hin hok hl
      have hcol : s'.col = q.col := by omega
      have hc0' : q.col = 0 := by omega
      obtain ⟨ho, hi, he⟩ := scanPlainScalar_sameline_samecol hin hok hl hcol
      rw [atDocumentBoundary_congr ho hi he hcol] at hb
      simp [hc0', hb] at hnd
    · by_cases h0 : s'.col = 0
      · left; exact ⟨by omega, h0⟩
      · right; exact stop_of_plain (scanPlainScalar_follower hok hin) fun h => h0 h.1
  · simp at hok

def G (s : ScannerState) (v : PT) : Prop :=
  v.pos.line ≤ s.line ∧ ((v.pos.line < s.line ∧ (s.col = 0 ∨ L4YAML.Proofs.LineOpenGuard.RestStop L4YAML.Proofs.LineOpenGuard.OffLine s)) ∨ (skipWhitespace s).peek? = none ∨
    (s.simpleKeyAllowed = false ∧ s.needIndentCheck = false ∧ Stop (skipWhitespace s)))

lemma content_struct {a : Arm} (hm : a ∈ OwedStart.content) {s p s' : ScannerState} {c : Char}
    (hstep : scanNextToken s = .ok (some s')) (hpre : scanNextToken_preprocess s = .ok (some (p, c)))
    (ha : a.At p c s') : scanNextToken_dispatchStructural p c = .ok none := by
  obtain ⟨t, ht, hT⟩ := content_last (content_ok hm ha)
  have no : ¬ scanNextToken_dispatchStructural p c = .ok (some s') := fun h => by
    rcases other_last (.inl h) with h1 | ⟨l, u, h1, h2, h3⟩
    · rw [ht] at h1; simpa using congrArg List.length h1
    · rw [ht] at h1
      obtain ⟨-, h4⟩ := List.append_inj' h1 rfl
      obtain rfl : t = u := by simpa using h4
      rcases hT with h | h <;> simp_all
  unfold scanNextToken at hstep
  simp only [bind, Except.bind, pure, Except.pure, hpre] at hstep
  split at hstep
  · cases hstep
  split at hstep
  · cases hstep
  split at hstep
  · cases hstep
  rename_i r hs
  cases r with
  | some r => simp only [Except.ok.injEq, Option.some.injEq] at hstep; subst hstep; exact (no hs).elim
  | none => exact hs

lemma body_step {s s' : ScannerState} (h : scanNextToken s = .ok (some s')) {L : List PT} {v : PT}
    (hl : s'.tokens.toList = L ++ [v]) (hv : v.val.isNodeBody = true) (hf : s'.flowLevel = 0)
    (hend : s'.inputEnd = s'.input.utf8ByteSize) : s'.directivesPresent = true ∨ G s' v := by
  obtain ⟨p, c, a, hpre, ha⟩ := step_arm h
  have hvals : vals s' = L.map (·.val) ++ [v.val] := by simp [vals, toks, hl]
  have last : ∀ {u : YamlToken}, a.last = some u → u.isNodeBody = false → False := fun {u} hu hb => by
    obtain ⟨l', hl'⟩ := arm_last ha hu
    have : v.val = u := by simpa using (List.append_inj' (hvals.symm.trans hl') rfl).2
    rw [this, hb] at hv; cases hv
  have closer : ∀ {l : List YamlToken} {u : YamlToken}, vals s' = l ++ [u] → u.isNodeBody = false → False :=
    fun {l u} hl' hb => by
      have : v.val = u := by simpa using (List.append_inj' (hvals.symm.trans hl') rfl).2
      rw [this, hb] at hv; cases hv
  have prop : scanNextToken_dispatchContent (adOf p) c = .ok s' → c = '&' ∨ c = '!' → False := fun hc hp => by
    obtain ⟨u, hu, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hc hp
    have h2 : vals s' = vals (adOf p) ++ [u] := by simp [vals, toks, hpush]
    exact closer h2 (by cases u <;> simp [YamlToken.isNodeProperty] at hu <;> rfl)
  have main : a ∈ OwedStart.content → c ≠ '&' ∧ c ≠ '!' → G s' v := fun hm hc => by
    obtain ⟨N, T, ht, -, -, hTl, -, -⟩ := content_pos hm hpre ha
    have hT : v = T := by
      have : L ++ [v] = (s.tokens.toList ++ N) ++ [T] := by rw [← hl, ht, List.append_assoc]
      exact (List.append_inj' this rfl).2 |> List.singleton_inj.1
    subst hT
    obtain ⟨_, _, _, _, _, hfl, -⟩ := OwedStart.content_step hm hpre ha
    have hin : s.inFlow = false := by simp [ScannerState.inFlow, ← hfl, hf]
    have hok := content_ok hm ha
    have had : (adOf p).peek? = p.peek? ∧ (adOf p).line = p.line ∧ (adOf p).inFlow = p.inFlow ∧
        (adOf p).col = p.col ∧ atDocumentBoundary (adOf p) = atDocumentBoundary p ∧
        (adOf p).needIndentCheck = p.needIndentCheck := by
      unfold adOf; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hpk : (adOf p).peek? = some c :=
      had.1.trans (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hpre)
    have hnb := preprocess_not_break hpre
    have hpin : (adOf p).inFlow = false := by
      have h1 := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre
      rw [had.2.2.1]; simpa [ScannerState.inFlow, h1] using hin
    have hn : (adOf p).needIndentCheck = false :=
      had.2.2.2.2.2.trans (L4YAML.Proofs.PropsRunLineCoupling.preprocess_some_needIndentCheck_false hin hpre)
    by_cases hb : c = '|' ∨ c = '>'
    · have hbl := block_line hpk hnb (content_block hb hok)
      rw [had.2.1] at hbl
      obtain ⟨hle, g | g⟩ := hbl
      · exact ⟨by omega, .inl ⟨by omega,
          L4YAML.Proofs.LineOpenGuard.scanBlockScalar_restOffLine hend (content_block hb hok)⟩⟩
      · exact ⟨by omega, .inr (.inl (by rw [skipWhitespace_eq_of_peek_none g]; exact g))⟩
    · have hc4 : c ≠ '&' ∧ c ≠ '!' ∧ c ≠ '|' ∧ c ≠ '>' := ⟨hc.1, hc.2, fun h => hb (.inl h), fun h => hb (.inr h)⟩
      have hnd : ((adOf p).col == 0 && atDocumentBoundary (adOf p)) = false := by
        rw [had.2.2.2.1, had.2.2.2.2.1]
        exact dispatchStructural_none_not_boundary (content_struct hm h hpre ha)
      obtain ⟨g1, g2⟩ := body_follow hpk hnb hok hpin hnd hc4
      obtain ⟨f1, f2⟩ := content_flags hok hc4 hn
      rw [had.2.1] at g1 g2
      refine ⟨by omega, ?_⟩
      rcases g2 with ⟨g, g0⟩ | g
      · left; exact ⟨by omega, .inl g0⟩
      · right; right; exact ⟨f1, f2, g⟩
  cases a
  case directive => exact .inl (L4YAML.Proofs.DirectiveRuns.scanDirective_fields p s' ha).2.1
  case seqEnd => exact (closer (ha ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _) rfl).elim
  case mapEnd => exact (closer (ha ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _) rfl).elim
  case anchor => exact (prop ha.2 (.inl ha.1)).elim
  case tag => exact (prop ha.2 (.inr ha.1)).elim
  case blockScalar => exact .inr (main (by decide) (by rcases ha.1 with h | h <;> rw [h] <;> decide))
  case alias => exact .inr (main (by decide) (by rw [ha.1]; decide))
  case doubleQuoted => exact .inr (main (by decide) (by rw [ha.1]; decide))
  case singleQuoted => exact .inr (main (by decide) (by rw [ha.1]; decide))
  case plain => exact .inr (main (by decide) ⟨ha.2.1.1, ha.2.1.2.2.1⟩)
  all_goals exact (last rfl (by decide)).elim

lemma body_line {i : String} {s : ScannerState} (path : ScanPrefix i s) {L₀ : List PT} {v : PT}
    (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val.isNodeBody = true) (hf : s.flowLevel = 0)
    (hd : s.directivesPresent = false) : G s v := by
  obtain ⟨_, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  cases path with
  | seed =>
    have h1 : (scanSeed i).tokens.toList = [⟨(ScannerState.mk' i).currentPos, .streamStart, (ScannerState.mk' i).currentPos⟩] := by
      unfold scanSeed; split
      · rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]; rfl
      · rfl
    rw [h1] at hl
    rcases L₀ with _ | ⟨_, _ | _⟩ <;> simp at hl
    rw [← hl] at hv; cases hv
  | step _ h0 =>
    rcases body_step h0 hl hv hf hcorr.end_eq with h | h
    · rw [hd] at h; cases h
    · exact h

/-- **R3**: behind a scalar or an alias outside flow, a content step stands on a later line; and where preprocessing
crossed no break, the state stood at a line start. -/
lemma behind_body {a : Arm} (hm : a ∈ OwedStart.content) {i : String} {s p s' : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hstep : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s')
    {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val.isNodeBody = true)
    (hf : s.flowLevel = 0) :
    v.pos.line < p.line ∧ (p.line = s.line → s.col = 0) := by
  obtain ⟨-, -, hadj, hdp⟩ := content_path hm hstep hpre ha
  have hd : s.directivesPresent = false :=
    (L4YAML.Proofs.ScannerDirectivesPresent.preprocess_preserves_directivesPresent _ _ _ hpre).symm.trans hdp
  obtain ⟨hle, hcase⟩ := body_line path hl hv hf hd
  obtain ⟨u, kk, hsk, hp, hu⟩ := L4YAML.Proofs.EntryBoundaryLayout.preprocess_save_elim hpre
  have hpp := L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hpre
  have hcl : ∀ q : ScannerState, (closeStaleExplicitKey q).line = q.line := fun q => by
    rcases L4YAML.Proofs.CloseStaleExplicitKey.closeStaleExplicitKey_cases q with h | ⟨_, _, h⟩ <;> rw [h] <;> rfl
  have hul : u.line = kk.line ∧ u.peek? = kk.peek? := by
    rcases hu with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨L4YAML.Proofs.ScannerCorrectness.unwindIndents_preserves_line _ _, unwindIndents_peek _ _⟩
  have hpl : p.line = kk.line := by
    rw [hp, hcl, L4YAML.Proofs.PropsRunLineCoupling.saveSimpleKey_line]; exact hul.1
  have hpk : kk.peek? = some c := by
    rw [← hul.2, ← L4YAML.Proofs.ScanStrictCoupling.saveSimpleKey_peek,
      ← L4YAML.Proofs.PendingKeySound.closeStaleExplicitKey_peek, ← hp]; exact hpp
  have hge : s.line ≤ kk.line := by
    unfold skipToContent at hsk; exact L4YAML.Proofs.StaleCursorFloor.skipToContentLoop_line_ge _ hsk
  by_cases hlk : kk.line = s.line
  case neg => exact ⟨by omega, fun h => (hlk (by omega)).elim⟩
  rcases hcase with h | h | ⟨h1, h2, h3⟩
  · refine ⟨by omega, fun _ => h.2.elim id fun hr => ?_⟩
    have hcs : (skipWhitespace s).peek? = some c := by
      rcases skipToContent_same_line_peek hsk hlk with e | ⟨-, e⟩
      · rw [← e]; exact hpk
      · rw [e] at hpk; cases hpk
    obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
    obtain ⟨sp', hws, hc'⟩ := L4YAML.Proofs.ScannerCoupling.skipWhitespace_corr s sp hcorr
    have hnw : ¬(c = ' ' ∨ c = '\t') := fun h => by
      have := L4YAML.Proofs.ColFloor.skipWhitespace_peek_not_ws hcs
      rcases h with rfl | rfl <;> cases this
    have hoff := (hr.to_surface hcorr).across_whites hws
      ((L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hc').symm.trans hcs) hnw
    obtain ⟨n4, n5⟩ := content_printable (content_ok hm ha)
    rcases hoff with h | h
    · rw [n4] at h; cases h
    · exact (n5 h).elim
  · exfalso
    rcases skipToContent_same_line_peek hsk hlk with e | ⟨e, -⟩
    · rw [e, h] at hpk; cases hpk
    · rw [h] at e; cases e
  · exfalso
    have hfin : finished v.val = true := by cases h : v.val <;> simp [h, YamlToken.isNodeBody] at hv <;> rfl
    have hcs : (skipWhitespace s).peek? = some c := by
      rcases skipToContent_same_line_peek hsk hlk with e | ⟨-, e⟩
      · rw [← e]; exact hpk
      · rw [e] at hpk; cases hpk
    have hok := content_ok hm ha
    by_cases hc : c = ':'
    · subst hc
      have k1 : kk.simpleKeyAllowed = false := by
        unfold skipToContent at hsk
        exact (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.skipToContentLoop_allowed_of_line_eq _ hsk hlk).trans h1
      have k2 : kk.needIndentCheck = false := by
        unfold skipToContent at hsk; exact (loop_nic _ hsk hlk).trans h2
      obtain ⟨ht, hall⟩ := pre_stay hsk hpre k1 k2
      have had : (adOf p).tokens = p.tokens ∧ (adOf p).simpleKeyAllowed = p.simpleKeyAllowed := by
        unfold adOf; split <;> exact ⟨rfl, rfl⟩
      have hs : s.tokens = (L₀ ++ [v]).toArray := by rw [← hl]
      have hph : (v.val == YamlToken.placeholder) = false := by cases h : v.val <;> simp [h, finished] at hfin ⊢
      have hlast : lastRealTokenVal? (adOf p).tokens = some v.val := by
        rw [had.1, ht, hs]; simp [lastRealTokenVal?, hph]
      have hin : (adOf p).inFlow = false := by
        have h1 := L4YAML.Proofs.StreamAccum.preprocess_preserves_flowLevel _ _ _ hpre
        have h2 : (adOf p).flowLevel = p.flowLevel := by unfold adOf; split <;> rfl
        simp [ScannerState.inFlow, h2, h1, hf]
      have hcomp : v.val.completesFlowValue = true := by
        cases h : v.val <;> simp [h, finished] at hfin <;> rfl
      simp [scanNextToken_checkAdjacentValue, hin, had.2.trans hall, hlast, hcomp] at hadj
    · obtain ⟨-, n2, n3⟩ := content_char hok hc
      obtain ⟨n4, n5⟩ := content_printable hok
      rcases h3 with e | ⟨c', e, hset⟩
      · rw [e] at hcs; cases hcs
      · rw [hcs] at e; cases e
        rcases hset with h | h | h | h | h
        · exact hc h
        · exact n3 h
        · exact n2 (by simpa [isLineBreakBool, isLineFeedBool, isCarriageReturnBool] using h)
        · rw [n4] at h; cases h
        · exact n5 h

lemma line_behind_body {a : Arm} (hm : a ∈ OwedStart.content) {i : String} {s p s' : ScannerState} {c : Char}
    (path : ScanPrefix i s) (hstep : scanNextToken s = .ok (some s'))
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (ha : a.At p c s')
    {L₀ : List PT} {v : PT} (hl : s.tokens.toList = L₀ ++ [v]) (hv : v.val.isNodeBody = true)
    (hf : s.flowLevel = 0) : v.pos.line < p.line := (behind_body hm path hstep hpre ha hl hv hf).1
end L4YAML.Tests.Guards.StartBehindLine
