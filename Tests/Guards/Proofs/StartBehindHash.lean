module

public import Tests.Guards.Proofs.StartBehindGap

/-!
# Item 1056 — `CommentBlank`, on one named premise for the plain kind (`PlainBack`)

Capstone: `parse_iff_grammar`, through `Owed.start` (`StartBehindNode`).  At `#` off column 0 with the comment
gate open, behind a scalar or an alias outside flow, a blank stands behind the cursor.  The gate leaves a blank
or a byte order mark; the mark is refuted per kind of body.  `comment_blank` is CONDITIONAL on `PlainBack`
(a `def … : Prop`: behind a plain scalar's step outside flow and off column 0 no byte order mark stands behind
the cursor), which item 1057 owns.  Nothing is paid here.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.StartBehindHash
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix scanSeed adOf)
open L4YAML.Proofs.DirectiveRuns (vals toks)
open L4YAML.Tests.Guards.StartBehindScan
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.PositionalStepFacts (PT)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.ScannerCoupling

open L4YAML.Tests.Guards.StartBehindGap (blankOf CommentBlank)

/-- (b) the gate's own condition: off a line start, a blank or the byte-order mark stands behind the cursor. -/
lemma gate_back {i : String} {s : ScannerState} (path : ScanPrefix i s) (h : CommentOk s) (hcol : 0 < s.col) :
    blankOf i s = true ∨ s.peekBack? = some '\uFEFF' := by
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  have hi := L4YAML.Tests.Guards.OwedHere.input_of_prefix path
  obtain rfl := L4YAML.Tests.Guards.OwedHere.surf_of_corr hi hcorr
  obtain ⟨pre, hsplit, hoff⟩ := hcorr.input_prefix
  obtain ⟨h0, hbr, -⟩ := hcorr.line_col pre hsplit
  have hne : pre ≠ [] := fun e => by have := h0 e; omega
  have hpb := peekBack_eq_last_prefix hsplit hoff hne
  have hcb : charBefore i s.offset = some (pre.getLast hne) := by
    rw [hi] at hsplit
    have hlen : i.toList.length - (dropBytes i.toList s.offset).length = pre.length := by
      have : (dropBytes i.toList s.offset) = (surf i s).chars := rfl
      rw [this, hsplit]; simp
    unfold charBefore; rw [hlen, hsplit, List.take_left']; · exact List.getLast?_eq_some_getLast hne
    rfl
  rcases h with h | h | ⟨c, hc, hflag⟩
  · omega
  · rw [hpb] at h; cases h
  · rw [hpb] at hc; cases hc
    have hnb : isLineBreakBool (pre.getLast hne) = false := by
      cases hb : isLineBreakBool (pre.getLast hne) with
      | false => rfl
      | true =>
        have := hbr _ (List.getLast?_eq_some_getLast hne) (by simpa [isLineBreakProp, isLineBreakBool, isLineFeedProp, isCarriageReturnProp, isLineFeedBool, isCarriageReturnBool] using hb)
        omega
    rw [hnb] at hflag
    simp only [Bool.or_false, Bool.or_eq_true] at hflag
    rcases hflag with hw | hb
    · left; unfold blankOf; rw [hcb]; simpa [isWhiteSpaceBool, isSpaceBool, isTabBool] using hw
    · right; rw [hpb]; simpa using hb

lemma get_past : ∀ (l : List Char) (i p : String.Pos.Raw), p.byteIdx < i.byteIdx →
    String.Pos.Raw.utf8GetAux l i p = default
  | [], _, _, _ => rfl
  | c :: cs, i, p, h => by
    rw [String.Pos.Raw.utf8GetAux.eq_2]
    have hne : i ≠ p := fun e => by subst e; omega
    simp only [hne, ite_false]
    exact get_past cs (i + c) p (by have := Char.utf8Size_pos c; simp; omega)

/-- A read in the middle of a character's bytes returns the default character. -/
lemma mid_get (pre : List Char) (d : Char) (suf : List Char) (k : Nat) (hk : 0 < k) (hk2 : k < d.utf8Size) :
    ∀ base : String.Pos.Raw, String.Pos.Raw.utf8GetAux (pre ++ d :: suf) base
      ⟨base.byteIdx + listByteSize pre + k⟩ = default := by
  induction pre with
  | nil =>
    intro base
    simp only [List.nil_append, listByteSize, Nat.add_zero]
    rw [String.Pos.Raw.utf8GetAux.eq_2]
    have hne : base ≠ ⟨base.byteIdx + k⟩ := fun e => by
      have := congrArg String.Pos.Raw.byteIdx e; simp at this; omega
    simp only [hne, ite_false]
    exact get_past suf _ _ (by simp; omega)
  | cons p ps ih =>
    intro base
    simp only [List.cons_append, listByteSize]
    rw [String.Pos.Raw.utf8GetAux.eq_2]
    have hne : base ≠ ⟨base.byteIdx + (p.utf8Size + listByteSize ps) + k⟩ := fun e => by
      have := congrArg String.Pos.Raw.byteIdx e; simp at this; omega
    simp only [hne, ite_false]
    rw [show (⟨base.byteIdx + (p.utf8Size + listByteSize ps) + k⟩ : String.Pos.Raw) =
      ⟨(base + p).byteIdx + listByteSize ps + k⟩ from by ext; simp; omega]
    exact ih (base + p)

/-- Behind an advance over a quote the quote stands, given the correspondence after it only. -/
lemma adv_back {t : ScannerState} {q : Char} (hq : q = '"' ∨ q = '\'') (hpk : t.peek? = some q)
    (hcorr : ∃ pre suf, t.advance.input.toList = pre ++ suf ∧ listByteSize pre = t.advance.offset) :
    t.advance.peekBack? = some q := by
  have hmore := L4YAML.Proofs.ScalarProduction.peek_some_has_more hpk
  have hget : String.Pos.Raw.get t.input ⟨t.offset⟩ = q := by
    unfold ScannerState.peek? at hpk; simp only [hmore, ite_true] at hpk; exact Option.some.inj hpk
  have hq1 : q.utf8Size = 1 := by rcases hq with rfl | rfl <;> rfl
  have hqd : q ≠ default := by rcases hq with rfl | rfl <;> decide
  have hoffa : t.advance.offset = t.offset + 1 := by
    rw [advance_offset_eq t hmore, next_byteIdx, hget, hq1]
  obtain ⟨pre, suf, hsplit, hoff⟩ := hcorr
  rw [advance_input] at hsplit
  have hne : pre ≠ [] := fun e => by subst e; simp [listByteSize] at hoff; omega
  have hpb := peekBack_eq_last_prefix (sc := t.advance) (sp := ⟨suf, 0⟩) (by rw [advance_input]; exact hsplit) hoff hne
  rw [hpb]; congr 1
  obtain ⟨pre0, d, rfl⟩ : ∃ pre0 d, pre = pre0 ++ [d] := ⟨pre.dropLast, pre.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  have hd : (pre0 ++ [d]).getLast hne = d := by simp
  rw [hd]
  rw [listByteSize_append, hoffa] at hoff
  simp only [listByteSize, Nat.add_zero] at hoff
  rw [get_eq_utf8GetAux, hsplit, List.append_assoc] at hget
  by_cases h1 : d.utf8Size = 1
  · have := utf8GetAux_at_boundary pre0 d suf 0
    rw [show (⟨(0 : String.Pos.Raw).byteIdx + listByteSize pre0⟩ : String.Pos.Raw) = ⟨t.offset⟩ from by
      ext; simp; omega] at this
    exact this.symm.trans hget
  · have hp := Char.utf8Size_pos d
    have := mid_get pre0 d suf (d.utf8Size - 1) (by omega) (by omega) 0
    rw [show (⟨(0 : String.Pos.Raw).byteIdx + listByteSize pre0 + (d.utf8Size - 1)⟩ : String.Pos.Raw) = ⟨t.offset⟩ from by
      ext; simp; omega] at this
    exact absurd (hget.symm.trans this) hqd

lemma dq_close (fuel : Nat) :
    ∀ (p : Nat) (s : ScannerState) (content : String) (startPos : YamlPos)
      (inFlow : Bool) (ci : Int) (ie : Nat) (rc : String) (s' : ScannerState),
    collectDoubleQuotedLoop s content fuel startPos inFlow ci ie p = .ok (rc, s') →
    ∃ t : ScannerState, s' = t.advance ∧ t.peek? = some '"' := by
  induction fuel with
  | zero => intro p s content startPos inFlow ci ie rc s' hok; simp [collectDoubleQuotedLoop] at hok
  | succ fuel' ih =>
    intro p s content startPos inFlow ci ie rc s' hok
    unfold collectDoubleQuotedLoop at hok
    split at hok
    · exact absurd hok (by simp)
    · rename_i hpk
      simp only [Except.ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨-, rfl⟩ := hok
      exact ⟨_, rfl, hpk⟩
    · dsimp only [] at hok
      split at hok
      · split at hok
        · simp only [bind, Except.bind] at hok
          repeat' split at hok
          all_goals first
            | exact ih _ _ _ _ _ _ _ _ _ hok
            | simp at hok
        · simp only [bind, Except.bind] at hok
          split at hok
          · exact absurd hok (by simp)
          · exact ih _ _ _ _ _ _ _ _ _ hok
      · exact absurd hok (by simp)
    · split at hok
      · simp only [bind, Except.bind] at hok
        split at hok
        · exact absurd hok (by simp)
        · repeat' split at hok
          all_goals first
            | exact ih _ _ _ _ _ _ _ _ _ hok
            | simp at hok
      · split at hok
        · simp at hok
        · exact ih _ _ _ _ _ _ _ _ _ hok

lemma sq_close (fuel : Nat) :
    ∀ (s : ScannerState) (content : String) (startPos : YamlPos) (inFlow : Bool)
      (ci : Int) (ie : Nat) (rc : String) (s' : ScannerState),
    collectSingleQuotedLoop s content fuel startPos inFlow ci ie = .ok (rc, s') →
    ∃ t : ScannerState, s' = t.advance ∧ t.peek? = some '\'' := by
  induction fuel with
  | zero => intro s content startPos inFlow ci ie rc s' hok; simp [collectSingleQuotedLoop] at hok
  | succ fuel' ih =>
    intro s content startPos inFlow ci ie rc s' hok
    unfold collectSingleQuotedLoop at hok
    split at hok
    · exact absurd hok (by simp)
    · rename_i hpk
      dsimp only [] at hok
      split at hok
      · exact ih _ _ _ _ _ _ _ _ hok
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hok
        obtain ⟨-, rfl⟩ := hok
        exact ⟨_, rfl, hpk⟩
    · rename_i c hpk hnq
      split at hok
      · simp only [bind, Except.bind] at hok
        split at hok
        · exact absurd hok (by simp)
        · repeat' split at hok
          all_goals first
            | exact ih _ _ _ _ _ _ _ _ hok
            | simp at hok
      · split at hok
        · simp at hok
        · exact ih _ _ _ _ _ _ _ _ hok

lemma dq_back {s s' : ScannerState} (hx : ∃ sp, ScannerSurfCorr s' sp)
    (hok : scanDoubleQuoted s = .ok s') : s'.peekBack? = some '"' := by
  unfold scanDoubleQuoted at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · simp at hok
  · rename_i pair hloop
    obtain ⟨content, s_after_close⟩ := pair
    simp only [] at hloop hok
    obtain ⟨t, rfl, hpk⟩ := dq_close _ _ _ _ _ _ _ _ _ _ hloop
    have key : ∀ x : ScannerState, x.input = t.advance.input → x.offset = t.advance.offset →
        (∃ sp₁, ScannerSurfCorr x sp₁) → x.peekBack? = some '"' := fun x hi ho ⟨sp₁, hx⟩ => by
      obtain ⟨pre, h1, h2⟩ := hx.input_prefix
      have := adv_back (q := '"') (by simp) hpk ⟨pre, sp₁.chars, hi ▸ h1, ho ▸ h2⟩
      unfold ScannerState.peekBack? at this ⊢; rw [hi, ho]; exact this
    split at hok
    · split at hok
      · simp at hok
      · have h := Except.ok.inj hok; subst h; exact key _ rfl rfl hx
    · have h := Except.ok.inj hok; subst h; exact key _ rfl rfl hx

lemma sq_back {s s' : ScannerState} (hx : ∃ sp, ScannerSurfCorr s' sp)
    (hok : scanSingleQuoted s = .ok s') : s'.peekBack? = some '\'' := by
  unfold scanSingleQuoted at hok
  simp only [bind, Except.bind] at hok
  split at hok
  · simp at hok
  · rename_i pair hloop
    obtain ⟨content, s_after_close⟩ := pair
    simp only [] at hloop hok
    obtain ⟨t, rfl, hpk⟩ := sq_close _ _ _ _ _ _ _ _ _ hloop
    have key : ∀ x : ScannerState, x.input = t.advance.input → x.offset = t.advance.offset →
        (∃ sp₁, ScannerSurfCorr x sp₁) → x.peekBack? = some '\'' := fun x hi ho ⟨sp₁, hx⟩ => by
      obtain ⟨pre, h1, h2⟩ := hx.input_prefix
      have := adv_back (q := '\'') (by simp) hpk ⟨pre, sp₁.chars, hi ▸ h1, ho ▸ h2⟩
      unfold ScannerState.peekBack? at this ⊢; rw [hi, ho]; exact this
    split at hok
    · split at hok
      · simp at hok
      · have h := Except.ok.inj hok; subst h; exact key _ rfl rfl hx
    · have h := Except.ok.inj hok; subst h; exact key _ rfl rfl hx

/-- The plain kind, as ONE named premise (item 1057 discharges it): behind a plain scalar's step outside flow and off a
line start no byte-order mark stands. -/
def PlainBack : Prop := ∀ (i : String) (s s' p : ScannerState) (c : Char), ScanPrefix i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → Arm.plain.At p c s' →
  s'.flowLevel = 0 → 0 < s'.col → s'.peekBack? ≠ some '\uFEFF'

/-- Which scanner a content step ran, up to the fields the cursor reads (restates the split of
`scanNextToken_dispatchContent`). -/
lemma content_cases {q s' : ScannerState} {c : Char} (hok : scanNextToken_dispatchContent q c = .ok s')
    (hc : c ≠ '&' ∧ c ≠ '!') : ∃ r : ScannerState,
      (s'.input = r.input ∧ s'.offset = r.offset ∧ s'.inputEnd = r.inputEnd ∧ s'.col = r.col ∧
        s'.indents = r.indents ∧ s'.line = r.line) ∧
      ((c = '*' ∧ scanAnchorOrAlias q false = .ok r) ∨ scanBlockScalar q = .ok r ∨
        scanDoubleQuoted q = .ok r ∨ scanSingleQuoted q = .ok r ∨
        (c ≠ '*' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'')) := by
  unfold scanNextToken_dispatchContent at hok
  simp only [bind, Except.bind, pure, Except.pure] at hok
  split at hok
  · rename_i h; simp [hc.1] at h
  split at hok
  · rename_i h_c
    split at hok
    · simp at hok
    split at hok
    · simp at hok
    · generalize h_al : scanAnchorOrAlias q false = al at hok
      cases al with
      | error e => simp at hok
      | ok s_a =>
        have hv : s_a = s' := by
          split at hok
          all_goals first
            | (rename_i u h_u
               have hu : s_a = u := Except.ok.inj h_u
               subst hu
               split at hok
               all_goals first
                 | exact Except.ok.inj hok
                 | cases hok)
            | cases hok
        subst hv
        exact ⟨s_a, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl ⟨by simpa using h_c, rfl⟩⟩
  split at hok
  · rename_i h; simp [hc.2] at h
  split at hok
  · exact ⟨s', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr (.inl (L4YAML.Proofs.BlockScalarFlowGuard.peel_blockScalarGuard hok))⟩
  split at hok
  · split at hok
    · simp at hok
    · rename_i r h_r
      refine ⟨r, ?_, .inr (.inr (.inl h_r))⟩
      have hs := (Except.ok.inj hok).symm; subst hs; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  split at hok
  · split at hok
    · simp at hok
    · rename_i r h_r
      refine ⟨r, ?_, .inr (.inr (.inr (.inl h_r)))⟩
      have hs := (Except.ok.inj hok).symm; subst hs; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rename_i n1 n2 n3 n4 n5 n6
  exact ⟨s', ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr (.inr (.inr (.inr (by simp at n2 n4 n5 n6; exact ⟨n2, n4.1, n4.2, n5, n6⟩))))⟩

/-- One step: a body last, outside flow, at `#` off a line start, has no byte-order mark behind it. -/
lemma step_back (hP : PlainBack) {i : String} {s s' : ScannerState} (path : ScanPrefix i s)
    (h : scanNextToken s = .ok (some s'))
    {L : List PT} {v : PT} (hl : s'.tokens.toList = L ++ [v]) (hv : v.val.isNodeBody = true) (hf : s'.flowLevel = 0)
    (hcol : 0 < s'.col) (hpk : s'.peek? = some '#') : s'.peekBack? ≠ some '\uFEFF' := by
  obtain ⟨p, c, a, hpre, ha⟩ := step_arm h
  obtain ⟨sp', hc'⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix (.step path h)
  have hvals : vals s' = L.map (·.val) ++ [v.val] := by simp [vals, toks, hl]
  have closer : ∀ {l : List YamlToken} {u : YamlToken}, vals s' = l ++ [u] → u.isNodeBody = false → False :=
    fun {l u} hl' hb => by
      have : v.val = u := by simpa using (List.append_inj' (hvals.symm.trans hl') rfl).2
      rw [this, hb] at hv; cases hv
  have last : ∀ {u : YamlToken}, a.last = some u → u.isNodeBody = false → False := fun {u} hu hb => by
    obtain ⟨l', hl'⟩ := arm_last ha hu
    exact closer hl' hb
  have prop : scanNextToken_dispatchContent (adOf p) c = .ok s' → c = '&' ∨ c = '!' → False := fun hc hp => by
    obtain ⟨u, hu, hpush⟩ := L4YAML.Proofs.StreamAccum.dispatchContent_tokens_push_prop hc hp
    have h2 : vals s' = vals (adOf p) ++ [u] := by simp [vals, toks, hpush]
    exact closer h2 (by cases u <;> simp [YamlToken.isNodeProperty] at hu <;> rfl)
  have main : scanNextToken_dispatchContent (adOf p) c = .ok s' → c ≠ '&' ∧ c ≠ '!' →
      (c ≠ '*' ∧ c ≠ '|' ∧ c ≠ '>' ∧ c ≠ '"' ∧ c ≠ '\'' → s'.peekBack? ≠ some '\uFEFF') →
      s'.peekBack? ≠ some '\uFEFF' := fun hok hc hplain => by
    obtain ⟨r, ⟨h1, h2, h3, h4, h5, h6⟩, hr⟩ := content_cases hok hc
    have hcr : ScannerSurfCorr r sp' :=
      L4YAML.Proofs.StreamAccum.corr_congr h2.symm h4.symm h3.symm h1.symm h5.symm h6.symm hc'
    have hpr : r.peek? = some '#' := by rw [← hpk]; unfold ScannerState.peek?; rw [h1, h2, h3]
    have hpb : s'.peekBack? = r.peekBack? := by unfold ScannerState.peekBack?; rw [h1, h2]
    rw [hpb]
    rcases hr with ⟨rfl, hr⟩ | hr | hr | hr | hr
    · obtain ⟨sp, hcs⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
      obtain ⟨spp, hcp⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr s sp hcs p _ hpre
      have hcq : ScannerSurfCorr (adOf p) spp := by
        refine L4YAML.Proofs.StreamAccum.corr_congr ?_ ?_ ?_ ?_ ?_ ?_ hcp <;> (unfold adOf; split <;> rfl)
      have hpq : (adOf p).peek? = some '*' := (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.adOf_peek p).trans
        (L4YAML.Proofs.ScannerCorrectness.preprocess_peek_eq _ _ _ hpre)
      obtain ⟨c0, e0, e1⟩ := L4YAML.Proofs.PreprocessProduction.scanAnchorOrAlias_peekBack hcq hpq (by decide)
        (by decide) (by decide) hr
      rw [e0]; rintro e; cases e; simp at e1
    · rcases L4YAML.Proofs.LineOpenGuard.scanBlockScalar_restOffLine hcr.end_eq hr with g | g
      · omega
      · obtain ⟨rest, rfl⟩ := L4YAML.Proofs.ScalarProduction.peek_some_sp hcr hpr
        cases g _ hcr.chars_from with
        | stop _ hnw hst => rcases hst with e | e <;> exact absurd e (by decide)
        | white hw => rcases hw with e | e <;> cases e
    · rw [dq_back ⟨_, hcr⟩ hr]; decide
    · rw [sq_back ⟨_, hcr⟩ hr]; decide
    · exact hpb ▸ hplain hr
  cases a
  case anchor => exact (prop ha.2 (.inl ha.1)).elim
  case tag => exact (prop ha.2 (.inr ha.1)).elim
  case seqEnd => exact (closer (ha ▸ L4YAML.Proofs.DirectiveRuns.scanFlowSequenceEnd_vals _) rfl).elim
  case mapEnd => exact (closer (ha ▸ L4YAML.Proofs.DirectiveRuns.scanFlowMappingEnd_vals _) rfl).elim
  case blockScalar => exact main ha.2 (by rcases ha.1 with h | h <;> rw [h] <;> decide) (fun h => by rcases ha.1 with e | e <;> simp [e] at h)
  case alias => exact main ha.2 (by rw [ha.1]; decide) (fun h => (h.1 ha.1).elim)
  case doubleQuoted => exact main ha.2 (by rw [ha.1]; decide) (fun h => (h.2.2.2.1 ha.1).elim)
  case singleQuoted => exact main ha.2 (by rw [ha.1]; decide) (fun h => (h.2.2.2.2 ha.1).elim)
  case plain => exact hP i s s' p c path h hpre ha hf hcol
  case directive =>
    rcases L4YAML.Proofs.ColFloor.scanDirective_peek ha with e | ⟨c0, e, e1⟩
    · rw [e] at hpk; cases hpk
    · rw [e] at hpk; cases hpk; exact absurd e1 (by decide)
  all_goals exact (last rfl (by decide)).elim


lemma peek_of_head {i : String} {s : ScannerState} (path : ScanPrefix i s) {c : Char}
    (h : (surf i s).chars.head? = some c) : s.peek? = some c := by
  obtain ⟨sp, hcorr⟩ := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.corr_of_prefix path
  rw [L4YAML.Proofs.CouplingBridge.peek_eq_head_of_corr hcorr,
    ← L4YAML.Tests.Guards.OwedHere.surf_of_corr (L4YAML.Tests.Guards.OwedHere.input_of_prefix path) hcorr]
  exact h

lemma comment_blank (hP : PlainBack) : CommentBlank := by
  intro i s L₀ v path hl hv hf hh hok hcol
  rcases gate_back path hok hcol with h | h
  · exact h
  · exfalso
    cases path with
    | seed =>
      have h1 : (scanSeed i).tokens.toList = [⟨(ScannerState.mk' i).currentPos, .streamStart, (ScannerState.mk' i).currentPos⟩] := by
        unfold scanSeed; split
        · rw [L4YAML.Proofs.ScannerCorrectness.consumeBOM_preserves_tokens]; rfl
        · rfl
      rw [h1] at hl
      rcases L₀ with _ | ⟨_, _ | _⟩ <;> simp at hl
      rw [← hl] at hv; cases hv
    | step p0 h0 => exact step_back hP p0 h0 hl hv hf hcol (peek_of_head (.step p0 h0) hh) h
/-- info: 'L4YAML.Tests.Guards.StartBehindHash.comment_blank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms comment_blank

end L4YAML.Tests.Guards.StartBehindHash
