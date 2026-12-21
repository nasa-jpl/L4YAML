module

public import L4YAML.Proofs.Parser.StreamShapeFlow

@[expose] public section

/-! # Parser acceptance gives the token grammar: documents and the stream

7.7 `parse_iff_grammar`, leg `shape`. -/

namespace L4YAML.Proofs.StreamShape

open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar

variable {ts : Toks}

/-- The span `[i, j)` holds no `.streamEnd`. -/
def NoSE (ts : Toks) (i j : Nat) : Prop :=
  i ≤ j ∧ ∀ k, i ≤ k → k < j → tok ts k ≠ some .streamEnd

lemma NoSE.nil {i : Nat} : NoSE ts i i := ⟨Nat.le_refl _, fun _ _ _ => by omega⟩

lemma NoSE.trans {i m j : Nat} (h1 : NoSE ts i m) (h2 : NoSE ts m j) : NoSE ts i j :=
  ⟨by have := h1.1; have := h2.1; omega, fun k a b => by
    rcases Nat.lt_or_ge k m with h | h
    · exact h1.2 k a h
    · exact h2.2 k h b⟩

lemma NoSE.one {i : Nat} (h : tok ts i ≠ some .streamEnd) : NoSE ts i (i + 1) :=
  ⟨Nat.le_succ _, fun k a b => by
    have : k = i := by omega
    subst this; exact h⟩

lemma NoSE.cons {i j : Nat} (h : tok ts i ≠ some .streamEnd) (h2 : NoSE ts (i + 1) j) :
    NoSE ts i j := (NoSE.one h).trans h2

lemma NoSE.snoc {i j : Nat} (h2 : NoSE ts i j) (h : tok ts j ≠ some .streamEnd) :
    NoSE ts i (j + 1) := h2.trans (.one h)

lemma NoSE.sep {first : Bool} {i q j : Nat} (h : FlowSep ts first i q) (h2 : NoSE ts q j) :
    NoSE ts i j := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h, rfl⟩
  · exact h2
  · exact h2.cons (by simp [h])

/-- A derived span holds no `.streamEnd`: every token the grammar consumes is named. -/
lemma tg_noSE {s : Sym} {i j : Nat} (h : TG ts s i j) : NoSE ts i j := by
  induction h with
  | stream_end _ => exact .nil
  | stream_docEnd h _ ih => exact ih.cons (by simp [h])
  | stream_doc _ _ _ _ _ _ _ _ ihd ihs => exact ihd.trans ihs
  | stream_docTerminated _ _ _ _ _ hm _ ihd ihs => exact (ihd.snoc (by simp [hm])).trans ihs
  | document _ _ hds _ ihdir ihn =>
    rcases hds with ⟨h1, rfl, _⟩ | ⟨_, rfl, _⟩
    · exact (ihdir.snoc (by simp [h1])).trans ihn
    · exact ihdir.trans ihn
  | directives_nil _ => exact .nil
  | directives_cons hd _ ih => exact ih.cons (by intro h; simp [h, isDirective] at hd)
  | node_alias h => exact .one (by simp [h])
  | node _ _ _ ihp ihc => exact ihp.trans ihc
  | props_none _ => exact .nil
  | props_anchor h _ => exact .one (by simp [h])
  | props_tag h _ => exact .one (by simp [h])
  | props_anchorTag h1 h2 => exact (NoSE.one (by simp [h2])).cons (by simp [h1])
  | props_tagAnchor h1 h2 => exact (NoSE.one (by simp [h2])).cons (by simp [h1])
  | content_scalar h => exact .one (by simp [h])
  | content_blockSeq _ ih => exact ih
  | content_blockMap _ ih => exact ih
  | content_seqEntryEmpty _ => exact .nil
  | content_implicitSeq _ _ ih => exact ih
  | content_flowSeq _ ih => exact ih
  | content_flowMap _ ih => exact ih
  | content_empty _ => exact .nil
  | blockSeq h _ he ih => exact (ih.snoc (by simp [he])).cons (by simp [h])
  | seqEntries_nil _ => exact .nil
  | seqEntries_cons h _ _ ihn ihs => exact (ihn.trans ihs).cons (by simp [h])
  | blockMap h _ he ih => exact (ih.snoc (by simp [he])).cons (by simp [h])
  | mapEntries_nil _ _ => exact .nil
  | mapEntries_key _ _ _ ihk ihm => exact ihk.trans ihm
  | mapEntries_value h _ _ ihn ihm => exact (ihn.trans ihm).cons (by simp [h])
  | keyEntry h _ _ ihn ihv => exact (ihn.trans ihv).cons (by simp [h])
  | entryValue_value h _ _ _ ih => exact ih.cons (by simp [h])
  | entryValue_retro h1 h2 _ ih => exact (NoSE.cons (by simp [h2]) ih).cons (by simp [h1])
  | entryValue_none _ _ => exact .nil
  | flowSeq h _ he ih => exact (ih.snoc (by simp [he])).cons (by simp [h])
  | flowSeqItems_end _ => exact .nil
  | flowSeqItems_trailing h _ => exact .one (by simp [h])
  | flowSeqItems_pair _ hsep _ _ _ ihp ihs => exact .sep hsep (ihp.trans ihs)
  | flowSeqItems_node _ hsep _ _ _ _ ihn ihs => exact .sep hsep (ihn.trans ihs)
  | singlePair_value h _ hv _ ih1 ih2 =>
    exact ((ih1.snoc (by simp [hv])).trans ih2).cons (by simp [h])
  | singlePair_noValue h _ _ ih => exact ih.cons (by simp [h])
  | flowMap h _ he ih => exact (ih.snoc (by simp [he])).cons (by simp [h])
  | flowMapEntries_end _ => exact .nil
  | flowMapEntries_trailing h _ => exact .one (by simp [h])
  | flowMapEntries_explicit _ hsep hk _ _ _ ihn ihv ihs =>
    exact .sep hsep (((ihn.trans ihv).trans ihs).cons (by simp [hk]))
  | flowMapEntries_implicit _ hsep _ _ _ _ _ ihn ihv ihs =>
    exact .sep hsep ((ihn.trans ihv).trans ihs)
  | flowMapValue_value hr hv _ ih =>
    rcases hr with ⟨h, rfl⟩ | ⟨_, rfl⟩
    · exact (NoSE.cons (by simp [hv]) ih).cons (by simp [h])
    · exact ih.cons (by simp [hv])
  | flowMapValue_none hr _ =>
    rcases hr with ⟨h, rfl⟩ | ⟨_, rfl⟩
    · exact .one (by simp [h])
    · exact .nil

open L4YAML.Proofs.Serialization.ParseCheckFrom (dirBody DirectivesClosed isDirectiveTok)

lemma isDirectiveTok_eq (o : Option YamlToken) : isDirectiveTok o = isDirective o := by
  cases o with
  | none => rfl
  | some t => cases t <;> rfl

lemma directiveHandles_self (i : Nat) : directiveHandles ts i i = [] := by
  simp [directiveHandles]

lemma directiveHandles_succ {i d : Nat} (h : i < d) :
    directiveHandles ts i d =
      (tagDirectiveHandle (tok ts i)).toList ++ directiveHandles ts (i + 1) d := by
  unfold directiveHandles
  rw [show d - i = (d - (i + 1)) + 1 by omega, List.range'_succ]
  simp only [List.filterMap_cons]
  cases tagDirectiveHandle (tok ts i) <;> rfl

/-- A directive run: every token passed is a directive, the handles collected are the span's. -/
lemma dir_run (l : List Nat) (ps : ParseState) (dirs : Array Directive)
    (ps' : ParseState) (dirs' : Array Directive)
    (h : (forIn l (ps, dirs) dirBody : Id _) = (ps', dirs')) (ht : ps.tokens = ts) :
    ps.pos ≤ ps'.pos ∧ (∀ k, ps.pos ≤ k → k < ps'.pos → isDirective (tok ts k) = true) ∧
      TagDirectiveHandles dirs' = TagDirectiveHandles dirs ++ directiveHandles ts ps.pos ps'.pos := by
  induction l generalizing ps dirs with
  | nil =>
    simp only [List.forIn_nil, pure] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, fun k a b => by omega, by simp [directiveHandles_self]⟩
  | cons a l ih =>
    rw [List.forIn_cons] at h
    have hpk := peek_tok ht
    have stop : (ps, dirs) = (ps', dirs') →
        ps.pos ≤ ps'.pos ∧ (∀ k, ps.pos ≤ k → k < ps'.pos → isDirective (tok ts k) = true) ∧
        TagDirectiveHandles dirs' =
          TagDirectiveHandles dirs ++ directiveHandles ts ps.pos ps'.pos := by
      intro h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, fun k a b => by omega, by simp [directiveHandles_self]⟩
    have step : ∀ dirs₂, isDirective (tok ts ps.pos) = true →
        TagDirectiveHandles dirs₂ =
          TagDirectiveHandles dirs ++ (tagDirectiveHandle (tok ts ps.pos)).toList →
        (forIn l (ps.advance, dirs₂) dirBody : Id _) = (ps', dirs') →
        ps.pos ≤ ps'.pos ∧ (∀ k, ps.pos ≤ k → k < ps'.pos → isDirective (tok ts k) = true) ∧
        TagDirectiveHandles dirs' =
          TagDirectiveHandles dirs ++ directiveHandles ts ps.pos ps'.pos := by
      intro dirs₂ hd h2 h
      obtain ⟨p, q, r⟩ := ih ps.advance dirs₂ h ht
      rw [adv_pos] at p q r
      refine ⟨by omega, fun k a b => ?_, ?_⟩
      · rcases Nat.eq_or_lt_of_le a with e | e
        · rw [← e]; exact hd
        · exact q k e b
      · rw [r, h2, directiveHandles_succ (by omega : ps.pos < ps'.pos), List.append_assoc]
    cases hp : ps.peek? with
    | none =>
      simp only [dirBody, hp, pure, bind] at h
      exact stop h
    | some t =>
      rw [hpk] at hp
      cases t
      case versionDirective major minor =>
        simp only [dirBody, hpk, hp, pure, bind] at h
        exact step _ (by simp [hp, isDirective])
          (by simp [TagDirectiveHandles, hp, tagDirectiveHandle]) h
      case tagDirective hd pre =>
        simp only [dirBody, hpk, hp, pure, bind] at h
        exact step _ (by simp [hp, isDirective])
          (by simp [TagDirectiveHandles, hp, tagDirectiveHandle]) h
      all_goals
        simp only [dirBody, hpk, hp, pure, bind] at h
        exact stop h

lemma directives_tg {i d : Nat} (hid : i ≤ d)
    (hall : ∀ k, i ≤ k → k < d → isDirective (tok ts k) = true)
    (hend : isDirective (tok ts d) = false) : TG ts .directives i d := by
  obtain ⟨n, rfl⟩ : ∃ n, d = i + n := ⟨d - i, by omega⟩
  induction n generalizing i with
  | zero => exact .directives_nil hend
  | succ n ih =>
    refine .directives_cons (hall i (Nat.le_refl _) (by omega)) ?_
    have := ih (i := i + 1) (by omega) (fun k a b => hall k (by omega) (by omega))
      (by rw [show i + 1 + n = i + (n + 1) by omega]; exact hend)
    rw [show i + 1 + n = i + (n + 1) by omega] at this
    exact this

/-- The document prefix: a directive run with distinct handles, then `---` or nothing. -/
lemma prepare_sh {ps ps' : ParseState} {dirs : Array Directive}
    (h : prepareDocumentState ps = .ok (dirs, ps')) (ht : ps.tokens = ts)
    (hsz : ps.pos ≤ ts.size) (hD : DirectivesClosed ts) :
    ps'.tokens = ts ∧ ∃ d, TG ts .directives ps.pos d ∧ DirectiveHandlesUnique ts ps.pos d ∧
      DocStart ts ps.pos d ps'.pos ∧ d ≤ ts.size := by
  have hu : TagDirectivesUnique (parseDirectives ps).1 := by
    by_cases hu : TagDirectivesUnique (parseDirectives ps).1
    · exact hu
    · have he : prepareDocumentState ps = .error .duplicateTagDirective := by
        simp [prepareDocumentState, hu, bind, Except.bind]
        rfl
      rw [he] at h
      cases h
  unfold prepareDocumentState at h
  simp only [hu, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind] at h
  generalize hpd : parseDirectives ps = pr at h hu
  obtain ⟨dirs₀, ps_d⟩ := pr
  obtain ⟨t_d, p1, p2, -, nd, lst, -⟩ :=
    Serialization.ParseCheckFrom.parseDirectives_cf ps dirs₀ ps_d hpd (by rw [ht]; exact hsz)
  have htd : ps_d.tokens = ts := t_d.trans ht
  rw [htd, tok_eq, isDirectiveTok_eq] at nd
  have hrun : (∀ k, ps.pos ≤ k → k < ps_d.pos → isDirective (tok ts k) = true) ∧
      TagDirectiveHandles dirs₀ = directiveHandles ts ps.pos ps_d.pos := by
    unfold parseDirectives at hpd
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
      Nat.add_sub_cancel, Nat.div_one] at hpd
    obtain ⟨s, hs⟩ : ∃ s, (forIn (List.range' 0 (ps.tokens.size - ps.pos))
        (ps, (#[] : Array Directive)) dirBody : Id _) = s := ⟨_, rfl⟩
    have : (s.2, s.1) = (dirs₀, ps_d) := by rw [← hs]; exact hpd
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, rfl⟩ := this
    obtain ⟨-, q, r⟩ := dir_run _ ps #[] s.1 s.2 hs ht
    exact ⟨q, by simpa [TagDirectiveHandles] using r⟩
  have hdirs := directives_tg p1 hrun.1 nd
  have huniq : DirectiveHandlesUnique ts ps.pos ps_d.pos := by
    unfold DirectiveHandlesUnique; rw [← hrun.2]; exact hu
  have hpkX : ∀ th, ({ ps_d with tagHandles := th } : ParseState).peek? = tok ts ps_d.pos :=
    fun th => peek_tok (ps := { ps_d with tagHandles := th }) htd
  try dsimp only at h
  by_cases hds : tok ts ps_d.pos = some .documentStart
  · have hlt := tok_lt hds
    have htc : ∀ th, ({ ps_d with tagHandles := th } : ParseState).tryConsume .documentStart =
        (true, ({ ps_d with tagHandles := th } : ParseState).advance) :=
      fun th => tc_hit (ps := { ps_d with tagHandles := th }) htd hds
    have hpp : ∀ th, ({ ps_d with tagHandles := th } : ParseState).peekPos? =
        some (posAt ts ps_d.pos) := by
      intro th
      unfold ParseState.peekPos?
      simp [htd, hlt, posAt]
    simp only [hpkX, htc, hpp, hds, beq_self_eq_true, ↓reduceIte, Option.map_some] at h
    have hpk1 : ∀ th, ({ ps_d with tagHandles := th } : ParseState).advance.peek? =
        tok ts (ps_d.pos + 1) :=
      fun th => peek_tok (ps := ({ ps_d with tagHandles := th } : ParseState).advance) htd
    have hpp1 : ∀ th, ({ ps_d with tagHandles := th } : ParseState).advance.peekPos?.getD
        { offset := 0, line := 0, col := 0 } = posAt ts (ps_d.pos + 1) :=
      fun th => peekPos_getD (ps := ({ ps_d with tagHandles := th } : ParseState).advance) htd
    simp only [hpk1, hpp1] at h
    have hline : DocStartLineOk ts ps_d.pos := by
      intro hb heq
      have hl : ((posAt ts (ps_d.pos + 1)).line == (posAt ts ps_d.pos).line) = true := by
        simpa [lineAt] using heq
      cases ho : tok ts (ps_d.pos + 1) with
      | none => rw [ho] at hb; cases hb
      | some t =>
        cases t <;> simp only [ho, isBlockStart, Bool.false_eq_true] at hb
        all_goals
          simp only [ho, hl, ↓reduceIte] at h
          simp [throw, throwThe, MonadExceptOf.throw] at h
    have hfin : ps'.tokens = ts ∧ ps'.pos = ps_d.pos + 1 := by
      split at h
      all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
      all_goals (first | contradiction | (split at h <;> first | contradiction | skip) | skip)
      all_goals
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨htd, rfl⟩
    exact ⟨hfin.1, _, hdirs, huniq, Or.inl ⟨hds, hfin.2, hline⟩, ht ▸ p2⟩
  · have htc : ∀ th, ({ ps_d with tagHandles := th } : ParseState).tryConsume .documentStart =
        (false, ({ ps_d with tagHandles := th } : ParseState)) :=
      fun th => tc_miss (ps := { ps_d with tagHandles := th }) htd hds
    have hb : (tok ts ps_d.pos == some YamlToken.documentStart) = false := by simpa using hds
    simp only [hpkX, htc, hb, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨htd, _, hdirs, huniq, Or.inr ⟨hds, rfl, ?_⟩, ht ▸ p2⟩
    rcases lst with ⟨hp, -, -⟩ | ⟨hlt, hdir⟩
    · exact hp.symm
    · exfalso
      rw [ht, tok_eq, isDirectiveTok_eq] at hdir
      rcases hD (ps_d.pos - 1) (by rw [tok_eq, isDirectiveTok_eq]; exact hdir) with h1 | h1
      · rw [show ps_d.pos - 1 + 1 = ps_d.pos by omega, tok_eq, isDirectiveTok_eq, nd] at h1
        cases h1
      · rw [show ps_d.pos - 1 + 1 = ps_d.pos by omega] at h1
        exact hds h1

/-- Tokens `parseDocument` consumes nothing of, other than the document markers. -/
def deadC : Option YamlToken → Bool
  | some .key | some .value | some .blockEnd | some .flowEntry | some .flowSequenceEnd
  | some .flowMappingEnd | some (.comment _) | some .placeholder => true
  | _ => false

lemma node_noprog (hP : PropsShaped ts) {ps ps' : ParseState} {k : Nat} {v : YamlValue}
    (h_ok : parseNode ps (k + 1) = .ok (v, ps')) (ht : ps.tokens = ts)
    (hd : deadC (tok ts ps.pos) = true) : ps'.pos = ps.pos := by
  have hpk := peek_tok ht
  unfold parseNode at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  split at h_ok
  · rename_i _ name ha
    rw [hpk] at ha
    rw [ha] at hd
    cases hd
  · split at h_ok
    · simp at h_ok
    · rename_i props_res heq_props
      obtain ⟨props, psp⟩ := props_res
      dsimp only [] at h_ok
      have hcfp := Serialization.ParseCheckFrom.parseNodeProperties_cf ps props psp heq_props
      have htp : psp.tokens = ts := hcfp.1.trans ht
      have hprops := props_shape heq_props ht hP
      have hpp : psp.pos = ps.pos := by
        generalize psp.pos = q at hprops
        cases hprops with
        | props_none _ => rfl
        | props_anchor h _ => rw [h] at hd; cases hd
        | props_tag h _ => rw [h] at hd; cases hd
        | props_anchorTag h _ => rw [h] at hd; cases hd
        | props_tagAnchor h _ => rw [h] at hd; cases hd
      split at h_ok <;> first | contradiction | skip
      split at h_ok
      · simp at h_ok
      · rename_i content_res heq_content
        obtain ⟨val_c, ps_c⟩ := content_res
        dsimp only [] at h_ok
        simp only [Except.ok.injEq] at h_ok
        have hpos := congrArg (fun r => r.2.pos) h_ok
        dsimp only at hpos
        rw [(fin_tokens_pos _ _ _ _).2] at hpos
        rw [← hpos, ← hpp]
        have hd' : deadC psp.peek? = true := by rw [peek_tok htp, hpp]; exact hd
        unfold parseNodeContent at heq_content
        split at heq_content
        all_goals try (rename_i hs; rw [hs] at hd'; simp [deadC] at hd'; done)
        simp only [Except.ok.injEq, Prod.mk.injEq] at heq_content
        rw [← heq_content.2]

/-- One document: its span derives `document` when it ends balanced at an `endOk` token. -/
lemma document_sh (hP : PropsShaped ts) (hD : DirectivesClosed ts) {ps ps' : ParseState}
    {doc : YamlDocument} (h : parseDocument ps = .ok (doc, ps')) (ht : ps.tokens = ts)
    (hsz : ps.pos ≤ ts.size) :
    ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ ps'.pos ≤ ts.size ∧
      ((∀ e, e ≤ ps'.pos → df ts e ps'.pos ≤ 0) → endOk (tok ts ps'.pos) = true →
        TG ts .document ps.pos ps'.pos) ∧
      (deadC (tok ts ps.pos) = true → ps'.pos = ps.pos) := by
  unfold parseDocument at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i r hprep
    obtain ⟨dirs, ps1⟩ := r
    dsimp only at h
    obtain ⟨t1, d, hdir, hu, hds, hdle⟩ := prepare_sh hprep ht hsz hD
    have hpk1 := peek_tok t1
    have hid := (tg_noSE hdir).1
    have he : d ≤ ps1.pos ∧ ps1.pos ≤ ts.size := by
      rcases hds with ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
      · have := tok_lt h1; omega
      · omega
    have fin : ∀ ps2 : ParseState, (ps2.tokens = ts ∧ ps1.pos ≤ ps2.pos ∧ ps2.pos ≤ ts.size ∧
        Q ts .node ps1.pos ps2.pos ∧ (deadC (tok ts ps1.pos) = true → ps2.pos = ps1.pos)) →
        ps2 = ps' →
        ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ ps'.pos ≤ ts.size ∧
          ((∀ e, e ≤ ps'.pos → df ts e ps'.pos ≤ 0) → endOk (tok ts ps'.pos) = true →
            TG ts .document ps.pos ps'.pos) ∧
          (deadC (tok ts ps.pos) = true → ps'.pos = ps.pos) := by
      rintro ps2 ⟨t2, p2, s2, q2, d2⟩ rfl
      refine ⟨t2, by omega, s2, fun hb hend => ?_, fun hd => ?_⟩
      · exact .document hdir hu hds (q2.2 (hb _ p2) hend)
      · have hd0 : d = ps.pos := by
          generalize d = d' at hdir
          cases hdir with
          | directives_nil _ => rfl
          | directives_cons h _ =>
            exfalso
            cases ho : tok ts ps.pos with
            | none => rw [ho] at hd; cases hd
            | some t => rw [ho] at hd h; cases t <;> simp [isDirective, deadC] at h hd
        subst hd0
        rcases hds with ⟨h1, _, _⟩ | ⟨_, h2, _⟩
        · rw [h1] at hd; cases hd
        · first | exact d2 hd | (rw [h2] at d2; exact d2 hd)
    have empty := fun (hf : emptyFollower (tok ts ps1.pos) = true) =>
      fin ps1 ⟨t1, Nat.le_refl _, he.2, QE.nil fun _ => emptyNode_tg hf, fun _ => rfl⟩
    split at h
    · rename_i hh; rw [hpk1] at hh
      try simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact empty (by simp [hh, emptyFollower]) h.2
    · rename_i hh; rw [hpk1] at hh
      try simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact empty (by simp [hh, emptyFollower]) h.2
    · rename_i hh; rw [hpk1] at hh
      try simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact empty (by simp [hh, emptyFollower]) h.2
    · split at h
      · simp at h
      · rename_i r2 hnode
        obtain ⟨v, ps2⟩ := r2
        try simp only [Except.ok.injEq, Prod.mk.injEq] at h
        have hcf := Serialization.ParseCheckFrom.parseNode_cf _ _ _ _ hnode
        exact fin ps2 ⟨hcf.1.trans t1, hcf.2.1, t1 ▸ hcf.2.2.2.1 (by rw [t1]; exact he.2),
          nodeSh_all hP _ ps1 _ v ps2 (Nat.le_refl _) hnode t1 (by rw [t1]; omega),
          fun hd => node_noprog hP (k := 4 * ps1.tokens.size + 3) hnode t1 hd⟩ h.2

/-- Tokens a document may stop in front of. -/
def isBoundary : Option YamlToken → Bool
  | none | some .streamEnd | some .documentEnd | some .documentStart
  | some (.versionDirective ..) | some (.tagDirective ..) => true
  | _ => false

/-- Scanner premise: in front of a document boundary every block collection is closed. -/
def BlocksClosed (ts : Toks) : Prop :=
  ∀ i j, i ≤ j → isBoundary (tok ts j) = true → df ts i j ≤ 0

/-- Scanner premise: `.streamEnd` is the last token and occurs nowhere else. -/
def StreamEndLast (ts : Toks) : Prop :=
  tok ts (ts.size - 1) = some .streamEnd ∧ ∀ k, tok ts k = some .streamEnd → k = ts.size - 1

lemma boundary_endOk {o : Option YamlToken} (h : isBoundary o = true) : endOk o = true := by
  cases o with
  | none => rfl
  | some t => cases t <;> first | rfl | cases h

lemma streamLoop_sh (hP : PropsShaped ts) (hD : DirectivesClosed ts) (hB : BlocksClosed ts)
    (hE : StreamEndLast ts) (fuel : Nat) : ∀ (ps : ParseState) (docs : Array YamlDocument)
    (st : StreamState) (res : Array YamlDocument),
    parseStreamLoop ps docs st fuel = .ok res → ps.tokens = ts → ps.pos < ts.size →
    ts.size - ps.pos ≤ fuel →
    (∃ j, TG ts (.stream st) ps.pos j ∧ j + 1 = ts.size) ∧
      (st = .afterDocument → isBoundary (tok ts ps.pos) = true) := by
  induction fuel with
  | zero => intro ps docs st res _ _ h1 h2; omega
  | succ fuel ih =>
    intro ps docs st res h ht hlt hfuel
    have hpk := peek_tok ht
    unfold parseStreamLoop at h
    split at h
    · rename_i hs; rw [hpk] at hs
      have := hE.2 _ hs
      exact ⟨⟨_, .stream_end (.inl hs), by omega⟩, fun _ => by rw [hs]; rfl⟩
    · rename_i hs; rw [hpk, ← get_val hlt] at hs; cases hs
    · rename_i hs; rw [hpk] at hs
      rw [tc_hit ht hs] at h
      have hne : ps.pos ≠ ts.size - 1 := by
        intro e; rw [e, hE.1] at hs; cases hs
      obtain ⟨⟨j, hj, hjs⟩, -⟩ := ih ps.advance docs _ res h ht (by rw [adv_pos]; omega)
        (by rw [adv_pos]; omega)
      exact ⟨⟨j, .stream_docEnd hs hj, hjs⟩, fun _ => by rw [hs]; rfl⟩
    · rename_i t hnse hnde hs
      rw [hpk] at hs
      split at h
      · simp at h
      · rename_i hvalid
        have hvalid' : st.validNextToken t = true := by simpa using hvalid
        split at h
        · simp at h
        · rename_i doc ps1 hdoc
          obtain ⟨t1, p1, s1, q1, d1⟩ := document_sh hP hD hdoc ht (Nat.le_of_lt hlt)
          dsimp only at h
          have hdoc_tg : isBoundary (tok ts ps1.pos) = true →
              TG ts .document ps.pos ps1.pos ∧ ps1.pos < ts.size := by
            intro hb
            have hd := q1 (fun e he => hB e _ he hb) (boundary_endOk hb)
            refine ⟨hd, ?_⟩
            rcases Nat.lt_or_ge ps1.pos ts.size with h | h
            · exact h
            · exact absurd hE.1 ((tg_noSE hd).2 (ts.size - 1) (by omega) (by omega))
          have key : ∀ X : ParseState, X.tokens = ts → X.pos = ps1.pos →
              (if ((X.tryConsume .documentEnd).2.pos == ps.pos) = true then
                Except.error (ScanError.trailingContent
                  ((X.tryConsume .documentEnd).2.peekPos?.getD
                    { offset := 0, line := 0, col := 0 }).line
                  ((X.tryConsume .documentEnd).2.peekPos?.getD
                    { offset := 0, line := 0, col := 0 }).col)
              else parseStreamLoop (X.tryConsume .documentEnd).2 (docs.push doc)
                (if (X.tryConsume .documentEnd).1 = true then StreamState.afterDocumentEnd
                  else StreamState.afterDocument) fuel) = .ok res →
              (∃ j, TG ts (.stream st) ps.pos j ∧ j + 1 = ts.size) ∧
                (st = .afterDocument → isBoundary (tok ts ps.pos) = true) := by
            intro X hXt hXp h
            have hte : t ≠ .documentEnd := fun e => hnde e
            have hts : t ≠ .streamEnd := fun e => hnse e
            have head : (deadC (some t) = true → False) → st = .afterDocument →
                isBoundary (tok ts ps.pos) = true := by
              intro hnd hst
              subst hst
              rw [hs]
              cases t <;> simp_all [StreamState.validNextToken, isBoundary, deadC]
            by_cases hde : tok ts ps1.pos = some .documentEnd
            · rw [tc_hit hXt (hXp ▸ hde)] at h
              dsimp only at h
              split at h
              · simp at h
              · obtain ⟨hd, hl⟩ := hdoc_tg (by rw [hde]; rfl)
                have hne : ps1.pos ≠ ts.size - 1 := by
                  intro e; rw [e, hE.1] at hde; cases hde
                obtain ⟨⟨j, hj, hjs⟩, -⟩ := ih X.advance _ _ res h hXt
                  (by rw [adv_pos, hXp]; omega) (by rw [adv_pos, hXp]; omega)
                rw [adv_pos, hXp] at hj
                refine ⟨⟨j, .stream_docTerminated hs hte hts hvalid' hd hde hj, hjs⟩, ?_⟩
                exact head fun hd => by
                  have e := d1 (by rw [hs]; exact hd)
                  rw [e, hs] at hde
                  exact hte (Option.some.inj hde)
            · rw [tc_miss hXt (hXp ▸ hde)] at h
              dsimp only at h
              split at h
              · simp at h
              · rename_i hprog
                have hprog' : ps.pos < ps1.pos := by
                  have : X.pos ≠ ps.pos := by simpa using hprog
                  omega
                have hb : isBoundary (tok ts ps1.pos) = true := by
                  rcases Nat.lt_or_ge ps1.pos ts.size with hl | hl
                  · rw [← hXp]; exact (ih X _ _ res h hXt (by omega) (by omega)).2 rfl
                  · rw [tok_none hl]; rfl
                obtain ⟨hd, hl⟩ := hdoc_tg hb
                obtain ⟨⟨j, hj, hjs⟩, -⟩ := ih X _ _ res h hXt (by omega) (by omega)
                rw [hXp] at hj
                refine ⟨⟨j, .stream_doc hs hte hts hvalid' hd hprog' hde hj, hjs⟩, ?_⟩
                exact head fun hd => by
                  have e := d1 (by rw [hs]; exact hd)
                  omega

          refine key _ ?_ ?_ h
          · exact t1
          · rfl

/-- Parser acceptance gives the token grammar, under the four scanner premises. -/
lemma tokenGrammar_of_parseStream (hP : PropsShaped ts) (hD : DirectivesClosed ts)
    (hB : BlocksClosed ts) (hE : StreamEndLast ts) {docs : Array YamlDocument}
    (h : parseStream ts = .ok docs) : TokenGrammar ts := by
  unfold parseStream at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i ps1 hexp
    have hx : ps1.tokens = ts ∧ ps1.pos = 1 ∧ tok ts 0 = some .streamStart := by
      unfold ParseState.expect at hexp
      split at hexp
      · rename_i t hpk
        split at hexp
        · rename_i hbeq
          simp only [Except.ok.injEq] at hexp
          subst hexp
          have h0 := peek_tok (ts := ts) (ps := { tokens := ts }) rfl
          rw [h0] at hpk
          have : t = .streamStart := by simpa using hbeq
          exact ⟨rfl, rfl, this ▸ hpk⟩
        · simp at hexp
      · simp at hexp
    obtain ⟨t1, p1, h0⟩ := hx
    have hsz : 1 < ts.size := by
      have := tok_lt h0
      rcases Nat.lt_or_ge 1 ts.size with h | h
      · exact h
      · have e : ts.size - 1 = 0 := by omega
        have h1 := hE.1
        rw [e, h0] at h1
        cases h1
    obtain ⟨⟨j, hj, hjs⟩, -⟩ := streamLoop_sh hP hD hB hE ts.size ps1 #[] .initial docs h t1
      (by omega) (by omega)
    rw [p1] at hj
    exact ⟨h0, j, hj, hjs⟩


end L4YAML.Proofs.StreamShape

