module

public import L4YAML.Proofs.Parser.StreamShape

@[expose] public section

namespace L4YAML.Proofs.StreamShape

open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar

variable {ts : Toks} {n : Nat}

/-- An optional node: empty in front of an `emptyFollower`, else `parseNode`. -/
lemma optNode_sh (h_ih : NodeSh ts n) (ps0 : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (v : YamlValue) (ps' : ParseState) (ht : ps0.tokens = ts)
    (hf : 4 * (ts.size - ps0.pos) + 4 ≤ fuel)
    (h : (emptyFollower (tok ts ps0.pos) = true ∧ ps' = ps0) ∨ parseNode ps0 fuel = .ok (v, ps')) :
    ps'.tokens = ts ∧ ps0.pos ≤ ps'.pos ∧ Q ts .node ps0.pos ps'.pos := by
  rcases h with ⟨he, rfl⟩ | h
  · exact ⟨ht, Nat.le_refl _, QE.nil fun _ => emptyNode_tg he⟩
  · have hcf := node_cf h (ts := ts) ht
    exact ⟨hcf.1, hcf.2, h_ih _ fuel _ _ h_fuel h ht hf⟩

/-- The key half of `parseSinglePairMapping`. -/
def spKey (ps : ParseState) (fuel : Nat) : Except ScanError (YamlValue × ParseState) :=
  match ps.peek? with
  | some .value | some .flowEntry | some .flowSequenceEnd => .ok (emptyNode, ps)
  | _ => parseNode ps fuel

/-- The value half of `parseSinglePairMapping`. -/
def spVal (ps : ParseState) (fuel : Nat) : Except ScanError (YamlValue × ParseState) :=
  if (ps.tryConsume .value).1 then
    match (ps.tryConsume .value).2.peek? with
    | some .flowEntry | some .flowSequenceEnd | none => .ok (emptyNode, (ps.tryConsume .value).2)
    | _ => parseNode (ps.tryConsume .value).2 fuel
  else .ok (emptyNode, (ps.tryConsume .value).2)

lemma parseSinglePairMapping_eq (ps : ParseState) (k : Nat) :
    parseSinglePairMapping ps (k + 1) = (do
      let r ← spKey ps.advance k
      let r2 ← spVal { r.2 with currentPath := r.2.currentPath.push (.key (keyPathSegment r.1)) } k
      .ok (YamlValue.mapping .flow #[(r.1, r2.1)], { r2.2 with currentPath := r.2.currentPath })) := by
  rw [parseSinglePairMapping]
  have tail : ∀ r : YamlValue × ParseState,
      (match r with
        | (key, ps) =>
          have keyContent := keyPathSegment key
          have savedPath := ps.currentPath
          have ps := { ps with currentPath := savedPath.push (.key keyContent) }
          match ps.tryConsume .value with
          | (consumed, ps) => do
            let (val, ps) ← if consumed then
              match ps.peek? with
              | some .flowEntry | some .flowSequenceEnd | none => .ok (emptyNode, ps)
              | _ => parseNode ps k
            else
              .ok (emptyNode, ps)
            let ps := { ps with currentPath := savedPath }
            (.ok (YamlValue.mapping .flow #[(key, val)], ps) : Except ScanError _)) = (do
      let r2 ← spVal { r.2 with currentPath := r.2.currentPath.push (.key (keyPathSegment r.1)) } k
      .ok (YamlValue.mapping .flow #[(r.1, r2.1)], { r2.2 with currentPath := r.2.currentPath })) := by
    rintro ⟨key, ps1⟩
    simp only [spVal]
    rcases ParseState.tryConsume _ YamlToken.value with ⟨b, p⟩
    cases b
    · rfl
    · simp only [↓reduceIte]
      split <;> (split <;> first | rfl | (exfalso; simp_all))
  dsimp only
  split
  · have e : spKey ps.advance k = .ok (emptyNode, ps.advance) := by unfold spKey; simp only [*]
    rw [e]; exact tail (emptyNode, ps.advance)
  · have e : spKey ps.advance k = .ok (emptyNode, ps.advance) := by unfold spKey; simp only [*]
    rw [e]; exact tail (emptyNode, ps.advance)
  · have e : spKey ps.advance k = .ok (emptyNode, ps.advance) := by unfold spKey; simp only [*]
    rw [e]; exact tail (emptyNode, ps.advance)
  · have e : spKey ps.advance k = parseNode ps.advance k := by
      unfold spKey; split <;> first | rfl | (exfalso; simp_all)
    rw [e]
    cases h : parseNode ps.advance k with
    | error e => rfl
    | ok r => exact tail r

/-- The value behind a flow key: `:` and an optional node, or nothing. -/
def ValAt (ts : Toks) (r j : Nat) : Prop :=
  (tok ts r = some .value ∧ TG ts .node (r + 1) j) ∨ (tok ts r ≠ some .value ∧ j = r)

lemma ValAt.head {r j : Nat} (h : ValAt ts r j) (he : endOk (tok ts j) = true) :
    endOk (tok ts r) = true := by
  rcases h with ⟨hv, _⟩ | ⟨_, rfl⟩
  · simp [hv, endOk]
  · exact he

/-- What a value half did at `p`: consumed `:` and an optional node, or nothing. -/
def ValStep (ts : Toks) (p fuel : Nat) (v : YamlValue) (ps' : ParseState) : Prop :=
  (tok ts p = some .value ∧
    ((emptyFollower (tok ts (p + 1)) = true ∧ ps'.tokens = ts ∧ ps'.pos = p + 1) ∨
      ∃ (Y R : ParseState), Y.tokens = ts ∧ Y.pos = p + 1 ∧ parseNode Y fuel = .ok (v, R) ∧
        ps'.tokens = R.tokens ∧ ps'.pos = R.pos)) ∨
  (tok ts p ≠ some .value ∧ ps'.tokens = ts ∧ ps'.pos = p)

lemma val_sh (h_ih : NodeSh ts n) (p : Nat) (fuel : Nat) (h_fuel : fuel ≤ n)
    (v : YamlValue) (ps' : ParseState) (hf : 4 * (ts.size - p) ≤ fuel)
    (h : ValStep ts p fuel v ps') :
    ps'.tokens = ts ∧ p ≤ ps'.pos ∧ QE ts (fun o => endOk o = true) (ValAt ts p ps'.pos) p ps'.pos := by
  rcases h with ⟨hv, h⟩ | ⟨hv, t', p'⟩
  · have hlt := tok_lt hv
    have hw : df ts p (p + 1) = 0 := by simp [df_one, hv, wt]
    rcases h with ⟨he, t', p'⟩ | ⟨Y, R, hY, hp, h, hRt, hRp⟩
    · rw [p']
      exact ⟨t', by omega, QE.skip hw (Nat.le_succ _) (Nat.le_refl _)
        (QE.nil fun _ => emptyNode_tg he) fun hn => Or.inl ⟨hv, hn⟩⟩
    · have hcf := node_cf h (ts := ts) hY
      have hq := h_ih _ fuel _ _ h_fuel h hY (by rw [hp]; omega)
      rw [hp] at hq hcf
      rw [hRp]
      exact ⟨hRt.trans hcf.1, by omega,
        QE.skip hw (Nat.le_succ _) hcf.2 hq fun hn => Or.inl ⟨hv, hn⟩⟩
  · rw [p']
    exact ⟨t', Nat.le_refl _, QE.nil fun _ => Or.inr ⟨hv, rfl⟩⟩

lemma spKey_cases {ps0 : ParseState} {fuel : Nat} {v : YamlValue} {ps' : ParseState}
    (h : spKey ps0 fuel = .ok (v, ps')) (ht : ps0.tokens = ts) :
    (emptyFollower (tok ts ps0.pos) = true ∧ ps' = ps0) ∨ parseNode ps0 fuel = .ok (v, ps') := by
  unfold spKey at h
  rw [peek_tok ht] at h
  split at h
  all_goals first
    | exact Or.inr h
    | (rename_i hh
       simp only [Except.ok.injEq, Prod.mk.injEq] at h
       exact Or.inl ⟨by rw [hh]; rfl, h.2.symm⟩)

lemma spVal_cases {X : ParseState} {fuel : Nat} {v : YamlValue} {ps' : ParseState}
    (h : spVal X fuel = .ok (v, ps')) (ht : X.tokens = ts) : ValStep ts X.pos fuel v ps' := by
  unfold spVal at h
  by_cases hv : tok ts X.pos = some .value
  · rw [tc_hit ht hv] at h
    simp only [↓reduceIte] at h
    rw [peek_tok (ps := X.advance) ht, adv_pos] at h
    refine Or.inl ⟨hv, ?_⟩
    split at h
    all_goals first
      | exact Or.inr ⟨X.advance, _, ht, rfl, h, rfl, rfl⟩
      | (rename_i hh
         simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         exact Or.inl ⟨by rw [hh]; rfl, ht, rfl⟩)
  · rw [tc_miss ht hv] at h
    simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Or.inr ⟨hv, ht, rfl⟩

lemma singlePair_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n + 1)
    (hk : tok ts ps.pos = some .key) (val : YamlValue) (ps' : ParseState)
    (h_ok : parseSinglePairMapping ps fuel = .ok (val, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) + 1 ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos + 1 ≤ ps'.pos ∧ Q ts .singlePair ps.pos ps'.pos := by
  cases fuel with
  | zero => omega
  | succ k =>
    rw [parseSinglePairMapping_eq] at h_ok
    simp only [bind, Except.bind] at h_ok
    have hlt := tok_lt hk
    have hw : df ts ps.pos (ps.pos + 1) = 0 := by simp [df_one, hk, wt]
    split at h_ok
    · simp at h_ok
    · rename_i r1 heq1
      obtain ⟨key, ps1⟩ := r1
      split at h_ok
      · simp at h_ok
      · rename_i r2 heq2
        obtain ⟨v2, ps2⟩ := r2
        simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok
        obtain ⟨-, rfl⟩ := h_ok
        obtain ⟨t1, p1, q1⟩ := optNode_sh h_ih ps.advance k (by omega) key ps1 ht (by
          show 4 * (ts.size - (ps.pos + 1)) + 4 ≤ k; omega) (spKey_cases heq1 ht)
        change ps.pos + 1 ≤ ps1.pos at p1
        change Q ts .node (ps.pos + 1) ps1.pos at q1
        have hc2 := spVal_cases heq2 (ts := ts) t1
        obtain ⟨t2, p2, q2⟩ := val_sh h_ih ps1.pos k (by omega) v2 ps2 (by omega) hc2
        refine ⟨t2, by show ps.pos + 1 ≤ ps2.pos; omega,
          QE.seq hw (Nat.le_succ _) p1 p2 q1 q2 (fun h2 he => h2.head he) fun hn hv => ?_⟩
        rcases hv with ⟨hv, hn2⟩ | ⟨hv, hj⟩
        · exact .singlePair_value hk hn hv hn2
        · show TG ts .singlePair ps.pos ps2.pos
          rw [hj]; exact .singlePair_noValue hk hn hv

/-- `parseFlowMappingValue` behind its optional retroactive `key`. -/
def fmvTail (ps : ParseState) (fuel : Nat) (savedPath : YamlPath) :
    Except ScanError (YamlValue × ParseState) := do
  let (consumed, ps) := ps.tryConsume .value
  let (val, ps) ← if consumed then
    match ps.peek? with
    | some .flowEntry | some .flowMappingEnd | none => .ok (emptyNode, ps)
    | _ => parseNode ps fuel
  else .ok (emptyNode, ps)
  .ok (val, { ps with currentPath := savedPath })

lemma fmvTail_cases {Y : ParseState} {fuel : Nat} {sp : YamlPath} {v : YamlValue}
    {ps' : ParseState} (h : fmvTail Y fuel sp = .ok (v, ps')) (hY : Y.tokens = ts) :
    ValStep ts Y.pos fuel v ps' := by
  unfold fmvTail at h
  by_cases hv : tok ts Y.pos = some .value
  · rw [tc_hit hY hv] at h
    simp only [↓reduceIte, bind, Except.bind] at h
    rw [peek_tok (ps := Y.advance) hY, adv_pos] at h
    refine Or.inl ⟨hv, ?_⟩
    split at h
    all_goals first
      | (rename_i hh
         simp only [Except.ok.injEq, Prod.mk.injEq] at h
         obtain ⟨-, rfl⟩ := h
         exact Or.inl ⟨by rw [hh]; rfl, hY, rfl⟩)
      | (split at h
         · simp at h
         · rename_i r heq
           simp only [Except.ok.injEq, Prod.mk.injEq] at h
           obtain ⟨rfl, rfl⟩ := h
           exact Or.inr ⟨Y.advance, r.2, hY, rfl, heq, rfl, rfl⟩)
  · rw [tc_miss hY hv] at h
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact Or.inr ⟨hv, hY, rfl⟩

lemma fmv_cases {X : ParseState} {fuel : Nat} {sp : YamlPath} {kc : String} {v : YamlValue}
    {ps' : ParseState} (h : parseFlowMappingValue X fuel sp kc = .ok (v, ps')) (ht : X.tokens = ts) :
    ∃ r', ((tok ts X.pos = some .key ∧ r' = X.pos + 1) ∨ (tok ts X.pos ≠ some .key ∧ r' = X.pos)) ∧
      ValStep ts r' fuel v ps' := by
  unfold parseFlowMappingValue at h
  simp only [bind, Except.bind] at h
  change (match ParseState.tryConsume { X with currentPath := sp.push (.key kc) } .key with
    | (_, ps) => fmvTail ps fuel sp) = _ at h
  by_cases hk : tok ts X.pos = some .key
  · rw [tc_hit (ps := { X with currentPath := sp.push (.key kc) }) ht hk] at h
    exact ⟨X.pos + 1, Or.inl ⟨hk, rfl⟩, 
      fmvTail_cases (Y := ParseState.advance { X with currentPath := sp.push (.key kc) }) h ht⟩
  · rw [tc_miss (ps := { X with currentPath := sp.push (.key kc) }) ht hk] at h
    exact ⟨X.pos, Or.inr ⟨hk, rfl⟩,
      fmvTail_cases (Y := { X with currentPath := sp.push (.key kc) }) h ht⟩

/-- The stop of a flow sequence's items: `]`. -/
abbrev SeqEnd : Option YamlToken → Prop := fun o => o = some .flowSequenceEnd

lemma flowSeqItems_head {m j : Nat} (h : TG ts (.flowSeqItems false) m j)
    (he : tok ts j = some .flowSequenceEnd) : endOk (tok ts m) = true := by
  cases h with
  | flowSeqItems_end h => simp [h, endOk]
  | flowSeqItems_trailing h _ => simp [h, endOk]
  | flowSeqItems_pair _ hsep _ _ _ =>
    rcases hsep with ⟨h, _⟩ | ⟨_, h, _⟩
    · cases h
    · simp [h, endOk]
  | flowSeqItems_node _ hsep _ _ _ _ =>
    rcases hsep with ⟨h, _⟩ | ⟨_, h, _⟩
    · cases h
    · simp [h, endOk]

lemma flowSep_df {first : Bool} {i q : Nat} (h : FlowSep ts first i q) :
    i ≤ q ∧ df ts i q = 0 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, hf, rfl⟩
  · exact ⟨Nat.le_refl _, df_self ts _⟩
  · exact ⟨Nat.le_succ _, by simp [df_one, hf, wt]⟩

/-- One item of a flow sequence and the rest. -/
lemma flowSeq_step {first : Bool} {i q m j : Nat} (hne : tok ts i ≠ some .flowSequenceEnd)
    (hsep : FlowSep ts first i q) (hqm : q ≤ m) (hmj : m ≤ j)
    (hitem : (tok ts q = some .key ∧ Q ts .singlePair q m) ∨
      (tok ts q ≠ some .key ∧ tok ts q ≠ some .flowSequenceEnd ∧ Q ts .node q m))
    (hrest : QE ts SeqEnd (TG ts (.flowSeqItems false) m j) m j) :
    QE ts SeqEnd (TG ts (.flowSeqItems first) i j) i j := by
  obtain ⟨hiq, hw⟩ := flowSep_df hsep
  rcases hitem with ⟨hk, hq⟩ | ⟨hk, he, hq⟩
  · exact QE.seq hw hiq hqm hmj hq hrest (fun h2 he => flowSeqItems_head h2 he)
      fun a b => .flowSeqItems_pair hne hsep hk a b
  · exact QE.seq hw hiq hqm hmj hq hrest (fun h2 he => flowSeqItems_head h2 he)
      fun a b => .flowSeqItems_node hne hsep hk he a b

lemma flowSeqLoop_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat) (items : Array YamlValue)
    (h_fuel : fuel ≤ n + 1) (res : Array YamlValue) (ps' : ParseState)
    (h_ok : parseFlowSequenceLoop ps fuel items = .ok (res, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) + (if items.size = 0 then 6 else 5) ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧
      QE ts SeqEnd (TG ts (.flowSeqItems (decide (items.size = 0))) ps.pos ps'.pos) ps.pos ps'.pos := by
  induction fuel generalizing ps items with
  | zero => exfalso; split at hf <;> omega
  | succ k ih =>
    unfold parseFlowSequenceLoop at h_ok
    simp only [bind, Except.bind, pure, Except.pure] at h_ok
    have hpk := peek_tok ht
    have hpk1 : ps.advance.peek? = tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
    split at h_ok
    next hend =>
      rw [hpk] at hend
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      exact ⟨ht, Nat.le_refl _, QE.nil fun _ => .flowSeqItems_end hend⟩
    next hne =>
      have hne' : tok ts ps.pos ≠ some .flowSequenceEnd := by rw [← hpk]; exact fun h => hne h
      have item_key : ∀ (X : ParseState) (first : Bool) mv ps3,
          X.tokens = ts → FlowSep ts first ps.pos X.pos → tok ts X.pos = some .key →
          parseSinglePairMapping X k = .ok (mv, ps3) →
          ∀ Z : ParseState, Z.tokens = ps3.tokens → Z.pos = ps3.pos → ∀ it : Array YamlValue,
          it.size ≠ 0 → parseFlowSequenceLoop Z k it = .ok (res, ps') →
          ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧
            QE ts SeqEnd (TG ts (.flowSeqItems first) ps.pos ps'.pos) ps.pos ps'.pos := by
        intro X first mv ps3 hX hsep hk hsp Z hZt hZp it hit hloop
        have hXp := (flowSep_df hsep).1
        have := tok_lt hk
        have hdec : (if items.size = 0 then 6 else 5) ≥ 5 := by split <;> omega
        obtain ⟨t1, p1, q1⟩ := singlePair_sh h_ih X k (by omega) hk mv ps3 hsp hX (by omega)
        obtain ⟨t2, p2, q2⟩ := ih Z it (by omega) hloop (hZt.trans t1) (by
          rw [hZp]; simp only [hit, ↓reduceIte]; omega)
        rw [hZp] at p2 q2
        simp only [hit, decide_false] at q2
        exact ⟨t2, by omega, flowSeq_step hne' hsep (by omega) p2 (Or.inl ⟨hk, q1⟩) q2⟩
      have item_node : ∀ (X : ParseState) (first : Bool) v ps3,
          X.tokens = ts → FlowSep ts first ps.pos X.pos → (first = true → items.size = 0) →
          tok ts X.pos ≠ some .key → tok ts X.pos ≠ some .flowSequenceEnd →
          parseNode X k = .ok (v, ps3) →
          ∀ Z : ParseState, Z.tokens = ps3.tokens → Z.pos = ps3.pos → ∀ it : Array YamlValue,
          it.size ≠ 0 → parseFlowSequenceLoop Z k it = .ok (res, ps') →
          ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧
            QE ts SeqEnd (TG ts (.flowSeqItems first) ps.pos ps'.pos) ps.pos ps'.pos := by
        intro X first v ps3 hX hsep hfirst hk he hsp Z hZt hZp it hit hloop
        have hXp := (flowSep_df hsep).1
        have hcf := node_cf hsp (ts := ts) hX
        have hfu : 4 * (ts.size - X.pos) + 4 ≤ k ∧ 4 * (ts.size - ps3.pos) + 5 ≤ k := by
          have hge := hcf.2
          rcases hsep with ⟨h1, h2⟩ | ⟨_, hfe, h2⟩
          · rw [h2] at hge ⊢; simp only [hfirst h1, ↓reduceIte] at hf; omega
          · have hlt := tok_lt hfe
            have hdec : (if items.size = 0 then 6 else 5) ≥ 5 := by split <;> omega
            rw [h2] at hge ⊢; omega
        have q1 := h_ih X k v ps3 (by omega) hsp hX hfu.1
        obtain ⟨t2, p2, q2⟩ := ih Z it (by omega) hloop (hZt.trans hcf.1) (by
          rw [hZp]; simp only [hit, ↓reduceIte]; exact hfu.2)
        rw [hZp] at p2 q2
        simp only [hit, decide_false] at q2
        exact ⟨t2, by have := hcf.2; omega,
          flowSeq_step hne' hsep hcf.2 p2 (Or.inr ⟨hk, he, q1⟩) q2⟩
      split at h_ok
      · rename_i hsz
        have hsz' : items.size ≠ 0 := by omega
        split at h_ok
        next hfe =>
          rw [hpk] at hfe
          have hsep : FlowSep ts (decide (items.size = 0)) ps.pos (ps.pos + 1) :=
            Or.inr ⟨by simp [hsz'], hfe, rfl⟩
          split at h_ok
          next hk =>
            change ps.advance.peek? = _ at hk
            rw [hpk1] at hk
            split at h_ok
            next => simp at h_ok
            next r heq =>
              obtain ⟨mv, ps3⟩ := r; dsimp only [] at h_ok
              exact item_key _ _ mv ps3 (by exact ht) (by exact hsep) (by exact hk) heq _ (by rfl) (by rfl) _ (by simp) h_ok
          next hk hse =>
            change ps.advance.peek? = _ at hse
            rw [hpk1] at hse
            simp only [Except.ok.injEq] at h_ok
            obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
            have hw : df ts ps.pos (ps.pos + 1) = 0 := by simp [df_one, hfe, wt]
            refine ⟨ht, Nat.le_succ _, QE.skip hw (Nat.le_succ _) (Nat.le_refl _)
              (QE.nil fun (_ : SeqEnd _) => trivial) fun _ => ?_⟩
            simp only [hsz', decide_false]
            exact .flowSeqItems_trailing hfe hse
          next hk hse =>
            split at h_ok
            next => simp at h_ok
            next r heq =>
              obtain ⟨v, ps3⟩ := r; dsimp only [] at h_ok
              refine item_node _ _ v ps3 (by exact ht) (by exact hsep) (by simp [hsz']) ?_ ?_ heq _ (by rfl) (by rfl) _ (by simp) h_ok
              · show tok ts (ps.pos + 1) ≠ _; rw [← hpk1]; exact fun h => hk h
              · show tok ts (ps.pos + 1) ≠ _; rw [← hpk1]; exact fun h => hse h
        next hfe =>
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
          exact ⟨ht, Nat.le_refl _, QE.nil fun he => absurd he hne'⟩
      · rename_i hsz
        have hsz' : items.size = 0 := by omega
        have hsep : FlowSep ts (decide (items.size = 0)) ps.pos ps.pos :=
          Or.inl ⟨by simp [hsz'], rfl⟩
        split at h_ok
        next hk =>
          change ps.peek? = _ at hk
          rw [hpk] at hk
          split at h_ok
          next => simp at h_ok
          next r heq =>
            obtain ⟨mv, ps3⟩ := r; dsimp only [] at h_ok
            exact item_key _ _ mv ps3 (by exact ht) (by exact hsep) (by exact hk) heq _ (by rfl) (by rfl) _ (by simp) h_ok
        next hk hse =>
          exact absurd hse hne
        next hk hse =>
          split at h_ok
          next => simp at h_ok
          next r heq =>
            obtain ⟨v, ps3⟩ := r; dsimp only [] at h_ok
            refine item_node _ _ v ps3 (by exact ht) (by exact hsep) (fun _ => hsz') ?_ ?_ heq _ (by rfl) (by rfl) _ (by simp) h_ok
            · show tok ts ps.pos ≠ _; rw [← hpk]; exact fun h => hk h
            · show tok ts ps.pos ≠ _; rw [← hpk]; exact fun h => hse h

lemma explicitKey_cases {ps0 : ParseState} {fuel : Nat} {v : YamlValue} {ps' : ParseState}
    (h : parseExplicitKey ps0 fuel = .ok (v, ps')) (ht : ps0.tokens = ts) :
    (emptyFollower (tok ts ps0.pos) = true ∧ ps' = ps0) ∨ parseNode ps0 fuel = .ok (v, ps') := by
  unfold parseExplicitKey at h
  rw [peek_tok ht] at h
  split at h
  all_goals first
    | exact Or.inr h
    | (rename_i hh
       simp only [Except.ok.injEq, Prod.mk.injEq] at h
       exact Or.inl ⟨by rw [hh]; rfl, h.2.symm⟩)

lemma flowMapValue_sh (h_ih : NodeSh ts n) (X : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (sp : YamlPath) (kc : String) (v : YamlValue) (ps' : ParseState)
    (h : parseFlowMappingValue X fuel sp kc = .ok (v, ps')) (ht : X.tokens = ts)
    (hf : 4 * (ts.size - X.pos) ≤ fuel) :
    ps'.tokens = ts ∧ X.pos ≤ ps'.pos ∧ Q ts .flowMapValue X.pos ps'.pos := by
  obtain ⟨r', hr, hs⟩ := fmv_cases h ht
  obtain ⟨t1, p1, q1⟩ := val_sh h_ih r' fuel h_fuel v ps' (by
    rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega) hs
  have conv : ValAt ts r' ps'.pos → TG ts .flowMapValue X.pos ps'.pos := by
    rintro (⟨hv, hn⟩ | ⟨hv, hj⟩)
    · exact .flowMapValue_value hr hv hn
    · rw [hj]; exact .flowMapValue_none hr hv
  rcases hr with ⟨hk, rfl⟩ | ⟨hk, rfl⟩
  · have hw : df ts X.pos (X.pos + 1) = 0 := by simp [df_one, hk, wt]
    exact ⟨t1, by omega, QE.skip hw (Nat.le_succ _) p1 q1 conv⟩
  · exact ⟨t1, p1, QE.skip (df_self ts _) (Nat.le_refl _) p1 q1 conv⟩

/-- The stop of a flow mapping's entries: `}`. -/
abbrev MapEnd : Option YamlToken → Prop := fun o => o = some .flowMappingEnd

lemma flowMapEntries_head {m j : Nat} (h : TG ts (.flowMapEntries false) m j)
    (he : tok ts j = some .flowMappingEnd) : endOk (tok ts m) = true := by
  cases h with
  | flowMapEntries_end h => simp [h, endOk]
  | flowMapEntries_trailing h _ => simp [h, endOk]
  | flowMapEntries_explicit _ hsep _ _ _ _ =>
    rcases hsep with ⟨h, _⟩ | ⟨_, h, _⟩
    · cases h
    · simp [h, endOk]
  | flowMapEntries_implicit _ hsep _ _ _ _ _ =>
    rcases hsep with ⟨h, _⟩ | ⟨_, h, _⟩
    · cases h
    · simp [h, endOk]

lemma flowMapValue_head {r m : Nat} (h : TG ts .flowMapValue r m)
    (he : endOk (tok ts m) = true) : endOk (tok ts r) = true := by
  cases h with
  | flowMapValue_value hr hv _ =>
    rcases hr with ⟨hk, _⟩ | ⟨_, rfl⟩
    · simp [hk, endOk]
    · simp [hv, endOk]
  | flowMapValue_none hr _ =>
    rcases hr with ⟨hk, _⟩ | ⟨_, rfl⟩
    · simp [hk, endOk]
    · exact he

/-- A key node at `a`, its value, and the rest of a flow mapping. -/
lemma flowMap_tail {a r m j : Nat} (har : a ≤ r) (hrm : r ≤ m) (hmj : m ≤ j)
    (hkey : Q ts .node a r) (hval : Q ts .flowMapValue r m)
    (hrest : QE ts MapEnd (TG ts (.flowMapEntries false) m j) m j) :
    QE ts MapEnd (TG ts .node a r ∧ TG ts .flowMapValue r m ∧ TG ts (.flowMapEntries false) m j)
      a j := by
  have h2 : QE ts MapEnd (TG ts .flowMapValue r m ∧ TG ts (.flowMapEntries false) m j) r j :=
    QE.seq (df_self ts _) (Nat.le_refl _) hrm hmj hval hrest
      (fun h2 he => flowMapEntries_head h2 he) fun a b => ⟨a, b⟩
  exact QE.seq (df_self ts _) (Nat.le_refl _) har (Nat.le_trans hrm hmj) hkey h2
    (fun h he => flowMapValue_head h.1 (flowMapEntries_head h.2 he)) fun a b => ⟨a, b⟩

lemma flowMapLoop_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat)
    (pairs : Array (YamlValue × YamlValue)) (h_fuel : fuel ≤ n + 1)
    (res : Array (YamlValue × YamlValue)) (ps' : ParseState)
    (h_ok : parseFlowMappingLoop ps fuel pairs = .ok (res, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) + (if pairs.size = 0 then 6 else 5) ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧
      QE ts MapEnd (TG ts (.flowMapEntries (decide (pairs.size = 0))) ps.pos ps'.pos)
        ps.pos ps'.pos := by
  induction fuel generalizing ps pairs with
  | zero => exfalso; split at hf <;> omega
  | succ k ih =>
    unfold parseFlowMappingLoop at h_ok
    simp only [bind, Except.bind, pure, Except.pure] at h_ok
    have hpk := peek_tok ht
    have hpk1 : ps.advance.peek? = tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
    split at h_ok
    next hend =>
      rw [hpk] at hend
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      exact ⟨ht, Nat.le_refl _, QE.nil fun _ => .flowMapEntries_end hend⟩
    next hne =>
      have hne' : tok ts ps.pos ≠ some .flowMappingEnd := by rw [← hpk]; exact fun h => hne h
      -- `a` is the key node's start; `expl` says whether a `key` token sits in front of it
      have item : ∀ (first : Bool) (q a : Nat) (key : YamlValue) (ps1 : ParseState)
          (sp : YamlPath) (kc : String) (v : YamlValue) (ps2 : ParseState),
          FlowSep ts first ps.pos q → (first = true → pairs.size = 0) →
          ((tok ts q = some .key ∧ a = q + 1) ∨
            (tok ts q ≠ some .key ∧ tok ts q ≠ some .flowMappingEnd ∧ a = q)) →
          ps1.tokens = ts → a ≤ ps1.pos → Q ts .node a ps1.pos →
          parseFlowMappingValue ps1 k sp kc = .ok (v, ps2) →
          ∀ it : Array (YamlValue × YamlValue), it.size ≠ 0 →
          parseFlowMappingLoop ps2 k it = .ok (res, ps') →
          ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧
            QE ts MapEnd (TG ts (.flowMapEntries first) ps.pos ps'.pos) ps.pos ps'.pos := by
        intro first q a key ps1 sp kc v ps2 hsep hfirst hq t1 p1 q1 hval it hit hloop
        obtain ⟨hpq, hw⟩ := flowSep_df hsep
        have hqk : 4 * (ts.size - q) + 5 ≤ k := by
          rcases hsep with ⟨h1, rfl⟩ | ⟨_, hfe, rfl⟩
          · simp only [hfirst h1, ↓reduceIte] at hf; omega
          · have hlt := tok_lt hfe
            have hdec : (if pairs.size = 0 then 6 else 5) ≥ 5 := by split <;> omega
            omega
        have hqb : 4 * (ts.size - a) + 5 ≤ k ∧ q ≤ a ∧ df ts q a = 0 := by
          rcases hq with ⟨hk, rfl⟩ | ⟨_, _, rfl⟩
          · exact ⟨by omega, Nat.le_succ _, by simp [df_one, hk, wt]⟩
          · exact ⟨hqk, Nat.le_refl _, df_self ts _⟩
        obtain ⟨t2, p2, q2⟩ := flowMapValue_sh h_ih ps1 k (by omega) sp kc v ps2 hval t1 (by omega)
        obtain ⟨t3, p3, q3⟩ := ih ps2 it (by omega) hloop t2 (by
          simp only [hit, ↓reduceIte]; omega)
        simp only [hit, decide_false] at q3
        have hpa : df ts ps.pos a = 0 := by have := df_add ts hpq hqb.2.1; omega
        refine ⟨t3, by omega, QE.skip hpa (by omega) (by omega)
          (flowMap_tail p1 p2 p3 q1 q2 q3) fun ⟨x, y, z⟩ => ?_⟩
        rcases hq with ⟨hk, rfl⟩ | ⟨hk, he, rfl⟩
        · exact .flowMapEntries_explicit hne' hsep hk x y z
        · exact .flowMapEntries_implicit hne' hsep hk he x y z
      have expl : ∀ (first : Bool) (K : ParseState), K.tokens = ts →
          FlowSep ts first ps.pos (K.pos - 1) → 1 ≤ K.pos → (first = true → pairs.size = 0) →
          tok ts (K.pos - 1) = some .key →
          ∀ key ps1 sp kc v ps2, parseExplicitKey K k = .ok (key, ps1) →
          parseFlowMappingValue ps1 k sp kc = .ok (v, ps2) →
          parseFlowMappingLoop ps2 k (pairs.push (key, v)) = .ok (res, ps') →
          ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧
            QE ts MapEnd (TG ts (.flowMapEntries first) ps.pos ps'.pos) ps.pos ps'.pos := by
        intro first K hK hsep hK1 hfirst hk key ps1 sp kc v ps2 heq heq2 h_ok
        have hlt := tok_lt hk
        have hpq := (flowSep_df hsep).1
        have hdec : (if pairs.size = 0 then 6 else 5) ≥ 5 := by split <;> omega
        obtain ⟨t1, p1, q1⟩ := optNode_sh h_ih K k (by omega) key ps1 hK (by omega)
          (explicitKey_cases heq hK)
        exact item first (K.pos - 1) K.pos key ps1 _ _ v ps2 hsep hfirst
          (Or.inl ⟨hk, by omega⟩) t1 p1 q1 heq2 _ (by simp) h_ok
      have impl : ∀ (first : Bool) (X : ParseState), X.tokens = ts →
          FlowSep ts first ps.pos X.pos → (first = true → pairs.size = 0) →
          tok ts X.pos ≠ some .key → tok ts X.pos ≠ some .flowMappingEnd →
          ∀ key ps1 sp kc v ps2, parseNode X k = .ok (key, ps1) →
          parseFlowMappingValue ps1 k sp kc = .ok (v, ps2) →
          parseFlowMappingLoop ps2 k (pairs.push (key, v)) = .ok (res, ps') →
          ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧
            QE ts MapEnd (TG ts (.flowMapEntries first) ps.pos ps'.pos) ps.pos ps'.pos := by
        intro first X hX hsep hfirst hk he key ps1 sp kc v ps2 heq heq2 h_ok
        have hcf := node_cf heq (ts := ts) hX
        have hfu : 4 * (ts.size - X.pos) + 4 ≤ k := by
          rcases hsep with ⟨h1, h2⟩ | ⟨_, hfe, h2⟩
          · rw [h2]; simp only [hfirst h1, ↓reduceIte] at hf; omega
          · have hlt := tok_lt hfe
            have hdec : (if pairs.size = 0 then 6 else 5) ≥ 5 := by split <;> omega
            rw [h2]; omega
        have q1 := h_ih X k key ps1 (by omega) heq hX hfu
        exact item first X.pos X.pos key ps1 _ _ v ps2 hsep hfirst
          (Or.inr ⟨hk, he, rfl⟩) hcf.1 hcf.2 q1 heq2 _ (by simp) h_ok
      split at h_ok
      · rename_i hsz
        have hsz' : pairs.size ≠ 0 := by omega
        split at h_ok
        next hfe =>
          rw [hpk] at hfe
          have hsep : FlowSep ts (decide (pairs.size = 0)) ps.pos (ps.pos + 1) :=
            Or.inr ⟨by simp [hsz'], hfe, rfl⟩
          split at h_ok
          next hme =>
            rw [hpk1] at hme
            simp only [Except.ok.injEq] at h_ok
            obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
            have hw : df ts ps.pos (ps.pos + 1) = 0 := by simp [df_one, hfe, wt]
            refine ⟨ht, Nat.le_succ _, QE.skip hw (Nat.le_succ _) (Nat.le_refl _)
              (QE.nil fun (_ : MapEnd _) => trivial) fun _ => ?_⟩
            simp only [hsz', decide_false]
            exact .flowMapEntries_trailing hfe hme
          next hk =>
            rw [hpk1] at hk
            split at h_ok
            · simp at h_ok
            · rename_i r heq
              obtain ⟨key, ps1⟩ := r
              split at h_ok
              · simp at h_ok
              · rename_i r2 heq2
                obtain ⟨v, ps2⟩ := r2
                exact expl _ ps.advance.advance ht hsep (by show 1 ≤ ps.pos + 1 + 1; omega)
                  (by simp [hsz']) hk key ps1 _ _ v ps2 heq heq2 h_ok
          next hme hk =>
            split at h_ok
            · simp at h_ok
            · rename_i r heq
              obtain ⟨key, ps1⟩ := r
              split at h_ok
              · simp at h_ok
              · rename_i r2 heq2
                obtain ⟨v, ps2⟩ := r2
                refine impl _ ps.advance ht hsep (by simp [hsz']) ?_ ?_ key ps1 _ _ v ps2 heq heq2 h_ok
                · show tok ts (ps.pos + 1) ≠ _; rw [← hpk1]; exact fun h => hk h
                · show tok ts (ps.pos + 1) ≠ _; rw [← hpk1]; exact fun h => hme h
        next hfe =>
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
          exact ⟨ht, Nat.le_refl _, QE.nil fun he => absurd he hne'⟩
      · rename_i hsz
        have hsz' : pairs.size = 0 := by omega
        have hsep : FlowSep ts (decide (pairs.size = 0)) ps.pos ps.pos :=
          Or.inl ⟨by simp [hsz'], rfl⟩
        split at h_ok
        next hme => exact absurd hme hne
        next hk =>
          rw [hpk] at hk
          split at h_ok
          · simp at h_ok
          · rename_i r heq
            obtain ⟨key, ps1⟩ := r
            split at h_ok
            · simp at h_ok
            · rename_i r2 heq2
              obtain ⟨v, ps2⟩ := r2
              exact expl _ ps.advance ht hsep (by show 1 ≤ ps.pos + 1; omega) (fun _ => hsz') hk
                key ps1 _ _ v ps2 heq heq2 h_ok
        next hme hk =>
          split at h_ok
          · simp at h_ok
          · rename_i r heq
            obtain ⟨key, ps1⟩ := r
            split at h_ok
            · simp at h_ok
            · rename_i r2 heq2
              obtain ⟨v, ps2⟩ := r2
              refine impl _ ps ht hsep (fun _ => hsz') ?_ ?_ key ps1 _ _ v ps2 heq heq2 h_ok
              · rw [← hpk]; exact fun h => hk h
              · rw [← hpk]; exact fun h => hme h

lemma implSeqLoop_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat) (items : Array YamlValue)
    (h_fuel : fuel ≤ n + 1) (res : Array YamlValue) (ps' : ParseState)
    (h_ok : parseImplicitBlockSequenceLoop ps fuel items = .ok (res, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) + 1 ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ Q ts .seqEntries ps.pos ps'.pos := by
  induction fuel generalizing ps items with
  | zero => omega
  | succ k ih =>
    unfold parseImplicitBlockSequenceLoop at h_ok
    simp only [bind, Except.bind] at h_ok
    have hpk := peek_tok ht
    have hpk1 : ps.advance.peek? = tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
    split at h_ok
    · rename_i hbe
      rw [hpk] at hbe
      have hlt := tok_lt hbe
      have hw : wt (tok ts ps.pos) = 0 := by simp [hbe, wt]
      have empty : ∀ (_ : tok ts (ps.pos + 1) = some .blockEntry ∨
            emptyFollower (tok ts (ps.pos + 1)) = true)
          (_ : parseImplicitBlockSequenceLoop ps.advance k (items.push emptyNode) = .ok (res, ps')),
          ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ Q ts .seqEntries ps.pos ps'.pos := by
        intro he h
        obtain ⟨t', p', q0, q1⟩ := ih ps.advance _ (by omega) h ht (by rw [adv_pos]; omega)
        rw [adv_pos] at p' q0 q1
        refine ⟨t', by omega, ?_, fun hd he' => ?_⟩
        · rw [df_succ ts (by omega : ps.pos < ps'.pos), hw]; omega
        · rw [df_succ ts (by omega : ps.pos < ps'.pos), hw] at hd
          exact .seqEntries_cons hbe (emptyNode_seq hbe he) (q1 (by omega) he')
      split at h_ok
      · rename_i h2; rw [hpk1] at h2; exact empty (Or.inl h2) h_ok
      · rename_i h2; rw [hpk1] at h2; exact empty (Or.inr (by simp [h2, emptyFollower])) h_ok
      · rename_i h2; rw [hpk1] at h2; exact empty (Or.inr (by simp [h2, emptyFollower])) h_ok
      · rename_i h2; rw [hpk1] at h2; exact empty (Or.inr (by simp [h2, emptyFollower])) h_ok
      · split at h_ok
        · simp at h_ok
        · rename_i pn_res heq_pn
          obtain ⟨val_n, ps_n⟩ := pn_res
          dsimp only [] at h_ok
          have hcf := node_cf heq_pn (ts := ts) ht
          have hq := h_ih _ k val_n ps_n (by omega) heq_pn ht (by
            show 4 * (ts.size - (ps.pos + 1)) + 4 ≤ k; omega)
          have hp0 : ps.pos + 1 ≤ ps_n.pos := hcf.2
          obtain ⟨t', p', q0, q1⟩ := ih _ _ (by omega) h_ok hcf.1 (by
            show 4 * (ts.size - ps_n.pos) + 1 ≤ k; omega)
          change ps_n.pos ≤ ps'.pos at p'
          change 0 ≤ df ts ps_n.pos ps'.pos at q0
          change df ts ps_n.pos ps'.pos ≤ 0 → _ → TG ts .seqEntries ps_n.pos ps'.pos at q1
          change Q ts .node (ps.pos + 1) ps_n.pos at hq
          have hsplit : df ts ps.pos ps'.pos =
              df ts (ps.pos + 1) ps_n.pos + df ts ps_n.pos ps'.pos := by
            rw [df_succ ts (by omega : ps.pos < ps'.pos), hw, df_add ts hp0 p']; omega
          refine ⟨t', by omega, ?_, fun hd he' => ?_⟩
          · rw [hsplit]; have := hq.1; omega
          · rw [hsplit] at hd
            have h2 := q1 (by have := hq.1; omega) he'
            exact .seqEntries_cons hbe (hq.2 (by omega) (seqEntries_head h2 he')) h2
    · rename_i hnb
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      refine ⟨ht, Nat.le_refl _, by simp, fun _ _ => .seqEntries_nil ?_⟩
      rw [← hpk]; exact fun h => hnb h

lemma props_df {i m : Nat} (h : TG ts .props i m) : i ≤ m ∧ df ts i m = 0 := by
  cases h with
  | props_none _ => exact ⟨Nat.le_refl _, df_self ts _⟩
  | props_anchor h _ => exact ⟨Nat.le_succ _, by simp [df_one, h, wt]⟩
  | props_tag h _ => exact ⟨Nat.le_succ _, by simp [df_one, h, wt]⟩
  | props_anchorTag h1 h2 =>
    exact ⟨by omega, by rw [df_succ ts (by omega : i < i + 2), df_one]; simp [h1, h2, wt]⟩
  | props_tagAnchor h1 h2 =>
    exact ⟨by omega, by rw [df_succ ts (by omega : i < i + 2), df_one]; simp [h1, h2, wt]⟩

lemma validate_line {ps : ParseState} {pre : Nat} {props : NodeProperties}
    (h : validateNodeProps ps pre props = .ok ()) (ht : ps.tokens = ts) :
    PropsLineOk ts pre ps.pos := by
  intro hlt hb
  unfold validateNodeProps at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  rw [peek_tok ht, peekPos_getD ht, ht] at h
  have hsz : ps.pos < ts.size := by
    cases ho : tok ts ps.pos with
    | none => rw [ho] at hb; cases hb
    | some t => exact tok_lt ho
  rw [get_pos (by omega : ps.pos - 1 < ts.size)] at h
  intro heq
  have hl : ((posAt ts (ps.pos - 1)).line == (posAt ts ps.pos).line) = true := by
    simpa [lineAt] using heq
  cases ho : tok ts ps.pos with
  | none => rw [ho] at hb; cases hb
  | some t =>
    cases t <;> simp only [ho, isBlockStart, Bool.false_eq_true] at hb
    all_goals
      simp only [ho, gt_iff_lt, hlt, ↓reduceIte, hl] at h
      simp [throw, throwThe, MonadExceptOf.throw] at h

lemma content_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (props : NodeProperties) (ise : Bool) (val : YamlValue) (ps' : ParseState)
    (h_ok : parseNodeContent ps fuel props ise = .ok (val, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) + 3 ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ Q ts (.content ise) ps.pos ps'.pos := by
  have hpk := peek_tok ht
  unfold parseNodeContent at h_ok
  split at h_ok
  · rename_i c st hs
    rw [hpk] at hs
    simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
    have hw : df ts ps.pos (ps.pos + 1) = 0 := by simp [df_one, hs, wt]
    exact ⟨ht, Nat.le_succ _, QE.skip hw (Nat.le_succ _) (Nat.le_refl _)
      (QE.nil fun (_ : endOk _ = true) => trivial) fun _ => .content_scalar hs⟩
  · rename_i hs
    rw [hpk] at hs
    have hlt := tok_lt hs
    cases fuel with
    | zero => simp [parseBlockSequence] at h_ok
    | succ k =>
      unfold parseBlockSequence at h_ok
      simp only [bind, Except.bind] at h_ok
      split at h_ok
      · simp at h_ok
      · rename_i r heq
        obtain ⟨items, ps1⟩ := r
        simp only [Except.ok.injEq] at h_ok
        obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
        obtain ⟨t1, p1, q1⟩ := blockSeqLoop_sh h_ih ps.advance k #[] (by omega) items ps1 heq ht
          (by rw [adv_pos]; omega)
        rw [adv_pos] at p1 q1
        have hpk1 := peek_tok (ps := ps1) t1
        try dsimp only [] at hpk1 ⊢
        by_cases hbe : tok ts ps1.pos = some .blockEnd
        · rw [hpk1, hbe]
          exact ⟨t1, by show ps.pos ≤ ps1.pos + 1; omega,
            QE.block (by simp [hs, wt]) p1 q1 (Or.inl ⟨hbe, rfl⟩)
              fun a b _ => .content_blockSeq (.blockSeq hs a b)⟩
        · rw [hpk1]
          split
          · rename_i h; exact absurd h hbe
          · exact ⟨t1, by omega, QE.block (by simp [hs, wt]) p1 q1 (Or.inr ⟨hbe, rfl⟩)
              fun _ b _ => absurd b hbe⟩
  · rename_i hs
    rw [hpk] at hs
    have hlt := tok_lt hs
    cases fuel with
    | zero => simp [parseBlockMapping] at h_ok
    | succ k =>
      unfold parseBlockMapping at h_ok
      simp only [bind, Except.bind] at h_ok
      split at h_ok
      · simp at h_ok
      · rename_i r heq
        obtain ⟨items, ps1⟩ := r
        simp only [Except.ok.injEq] at h_ok
        obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
        obtain ⟨t1, p1, q1⟩ := blockMapLoop_sh h_ih ps.advance k #[] (by omega) items ps1 heq ht
          (by rw [adv_pos]; omega)
        rw [adv_pos] at p1 q1
        have hpk1 := peek_tok (ps := ps1) t1
        try dsimp only [] at hpk1 ⊢
        by_cases hbe : tok ts ps1.pos = some .blockEnd
        · rw [hpk1, hbe]
          exact ⟨t1, by show ps.pos ≤ ps1.pos + 1; omega,
            QE.block (by simp [hs, wt]) p1 q1 (Or.inl ⟨hbe, rfl⟩)
              fun a b _ => .content_blockMap (.blockMap hs a b)⟩
        · rw [hpk1]
          split
          · rename_i h; exact absurd h hbe
          · exact ⟨t1, by omega, QE.block (by simp [hs, wt]) p1 q1 (Or.inr ⟨hbe, rfl⟩)
              fun _ b _ => absurd b hbe⟩
  · rename_i hs
    rw [hpk] at hs
    split at h_ok
    · rename_i hse
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      subst hse
      exact ⟨ht, Nat.le_refl _, QE.nil fun _ => .content_seqEntryEmpty hs⟩
    · rename_i hse
      have hse' : ise = false := by simpa using hse
      subst hse'
      cases fuel with
      | zero => simp [parseImplicitBlockSequence] at h_ok
      | succ k =>
        unfold parseImplicitBlockSequence at h_ok
        simp only [bind, Except.bind] at h_ok
        split at h_ok
        · simp at h_ok
        · rename_i r heq
          obtain ⟨items, ps1⟩ := r
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
          obtain ⟨t1, p1, q1⟩ := implSeqLoop_sh h_ih ps k #[] (by omega) items ps1 heq ht (by omega)
          exact ⟨t1, p1, QE.skip (df_self ts _) (Nat.le_refl _) p1 q1
            fun a => .content_implicitSeq hs a⟩
  · rename_i hs
    rw [hpk] at hs
    have hlt := tok_lt hs
    cases fuel with
    | zero => simp [parseFlowSequence] at h_ok
    | succ k =>
      unfold parseFlowSequence at h_ok
      simp only [bind, Except.bind] at h_ok
      split at h_ok
      · simp at h_ok
      · rename_i r heq
        obtain ⟨items, ps1⟩ := r
        dsimp only [] at h_ok
        obtain ⟨t1, p1, q1⟩ := flowSeqLoop_sh h_ih ps.advance k #[] (by omega) items ps1 heq ht
          (by rw [adv_pos]; simp only [Array.size_empty, ↓reduceIte]; omega)
        rw [adv_pos] at p1 q1
        simp only [Array.size_empty, decide_true] at q1
        rw [peek_tok t1] at h_ok
        split at h_ok
        · rename_i hend
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
          have h1 := df_succ ts (by omega : ps.pos < ps1.pos + 1)
          have h2 := df_add ts p1 (Nat.le_add_right ps1.pos 1)
          rw [df_one, hend] at h2
          simp only [hs, wt] at h1 h2
          have := q1.1
          exact ⟨t1, by show ps.pos ≤ ps1.pos + 1; omega, by show 0 ≤ df ts ps.pos (ps1.pos + 1); omega,
            fun hd _ => .content_flowSeq (.flowSeq hs (q1.2 (by
              change df ts ps.pos (ps1.pos + 1) ≤ 0 at hd; omega) hend) hend)⟩
        · simp at h_ok
  · rename_i hs
    rw [hpk] at hs
    have hlt := tok_lt hs
    cases fuel with
    | zero => simp [parseFlowMapping] at h_ok
    | succ k =>
      unfold parseFlowMapping at h_ok
      simp only [bind, Except.bind] at h_ok
      split at h_ok
      · simp at h_ok
      · rename_i r heq
        obtain ⟨items, ps1⟩ := r
        dsimp only [] at h_ok
        obtain ⟨t1, p1, q1⟩ := flowMapLoop_sh h_ih ps.advance k #[] (by omega) items ps1 heq ht
          (by rw [adv_pos]; simp only [Array.size_empty, ↓reduceIte]; omega)
        rw [adv_pos] at p1 q1
        simp only [Array.size_empty, decide_true] at q1
        rw [peek_tok t1] at h_ok
        split at h_ok
        · rename_i hend
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
          have h1 := df_succ ts (by omega : ps.pos < ps1.pos + 1)
          have h2 := df_add ts p1 (Nat.le_add_right ps1.pos 1)
          rw [df_one, hend] at h2
          simp only [hs, wt] at h1 h2
          have := q1.1
          exact ⟨t1, by show ps.pos ≤ ps1.pos + 1; omega, by show 0 ≤ df ts ps.pos (ps1.pos + 1); omega,
            fun hd _ => .content_flowMap (.flowMap hs (q1.2 (by
              change df ts ps.pos (ps1.pos + 1) ≤ 0 at hd; omega) hend) hend)⟩
        · simp at h_ok
  · rename_i h1 h2 h3 h4 h5 h6
    rw [hpk] at h1 h2 h3 h4 h5 h6
    simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
    refine ⟨ht, Nat.le_refl _, QE.nil fun he => .content_empty ?_⟩
    cases ho : tok ts ps.pos with
    | none => rfl
    | some t =>
      rw [ho] at he
      cases t <;> first | rfl | (simp [endOk] at he; done) | (exfalso; simp_all)

lemma fin_tokens_pos (val : YamlValue) (ps : ParseState) (props : NodeProperties) (pos : YamlPos) :
    (applyNodeFinalization val ps props pos).2.tokens = ps.tokens ∧
      (applyNodeFinalization val ps props pos).2.pos = ps.pos := by
  unfold applyNodeFinalization
  dsimp only []
  split <;> split <;> exact ⟨rfl, rfl⟩

set_option maxHeartbeats 800000 in
/-- Every accepted `parseNode` call with enough fuel spans a `node`, given shaped properties. -/
lemma nodeSh_all (hP : PropsShaped ts) : ∀ n, NodeSh ts n := by
  intro n
  induction n with
  | zero =>
    intro ps m val ps' h_le h_ok
    have : m = 0 := by omega
    subst this
    simp [parseNode] at h_ok
  | succ n ih =>
    intro ps m val ps' h_le h_ok ht hf
    cases m with
    | zero => simp [parseNode] at h_ok
    | succ k =>
      have h_k_le : k ≤ n := by omega
      have hpk := peek_tok ht
      unfold parseNode at h_ok
      simp only [bind, Except.bind, pure, Except.pure] at h_ok
      split at h_ok
      · rename_i _ name ha
        rw [hpk] at ha
        have hw : df ts ps.pos (ps.pos + 1) = 0 := by simp [df_one, ha, wt]
        have hres : Q ts .node ps.pos (ps.pos + 1) :=
          QE.skip hw (Nat.le_succ _) (Nat.le_refl _) (QE.nil fun (_ : endOk _ = true) => trivial)
            fun _ => .node_alias ha
        split at h_ok <;> first | contradiction | skip
        split at h_ok <;> (
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
          exact hres)
      · split at h_ok
        · simp at h_ok
        · rename_i props_res heq_props
          obtain ⟨props, psp⟩ := props_res
          dsimp only [] at h_ok
          have hcfp := Serialization.ParseCheckFrom.parseNodeProperties_cf ps props psp heq_props
          have htp : psp.tokens = ts := hcfp.1.trans ht
          have hprops := props_shape heq_props ht hP
          obtain ⟨hpm, hpw⟩ := props_df hprops
          split at h_ok <;> first | contradiction | skip
          rename_i hval
          split at h_ok
          · simp at h_ok
          · rename_i content_res heq_content
            obtain ⟨val_c, ps_c⟩ := content_res
            dsimp only [] at h_ok
            simp only [Except.ok.injEq] at h_ok
            have hpos := congrArg (fun r => r.2.pos) h_ok
            dsimp only at hpos
            rw [(fin_tokens_pos _ _ _ _).2] at hpos
            rw [← hpos]
            obtain ⟨t1, p1, q1⟩ := content_sh ih psp k h_k_le props _ val_c ps_c heq_content htp
              (by omega)
            have key : ∀ b, b = isSeqEntryAt ts ps.pos → Q ts (.content b) psp.pos ps_c.pos →
                Q ts .node ps.pos ps_c.pos := by
              rintro b rfl q
              exact QE.skip hpw hpm p1 q fun c => .node hprops (validate_line hval htp) c
            refine key _ ?_ q1
            rw [ht]
            unfold isSeqEntryAt
            cases hp : ps.pos with
            | zero => simp
            | succ j =>
              simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, gt_iff_lt]
              by_cases hj : j < ts.size
              · have := get_val (ts := ts) hj
                rw [← this]
                cases ts[j]!.val <;> rfl
              · rw [tok_none (by omega), getElem!_neg ts j hj]
                rfl

end L4YAML.Proofs.StreamShape
