module
public import L4YAML.Proofs.Parser.StreamShapeScan
public import L4YAML.Proofs.GrammarEquivalence.NodeWalk

@[expose] public section

/-!
# `duplicateAnchor` is not raised on scanned tokens (item 833)

`validateNodeProps` raises `duplicateAnchor` only under `hadDuplicateAnchor`, and `parseNodeProperties`,
a loop of two steps, sets that flag only when both tokens it reads are anchors (`flag_adjacent`).
`PropsShaped` (no two adjacent anchors, which `scanFiltered_PropsShaped` gives of every scan) refuses
that, so `unraised` holds at every `PropsShaped` token array.  The walk is `NodeWalk`'s at
constructor 31, which carries `ps.tokens = ts` so the fact reaches every node.
-/

namespace L4YAML.Tests.Guards.DuplicateAnchorUnraised
open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar L4YAML.Proofs.StreamShape
open L4YAML.Tests.Guards.NodeWalk

variable {ts : Toks}

/-- The flag is set only when both tokens the loop reads are anchors. -/
lemma flag_adjacent {ps ps' : ParseState} {props : NodeProperties}
    (h : parseNodeProperties ps = .ok (props, ps')) (ht : ps.tokens = ts) (hd : props.hadDuplicateAnchor = true) :
    Proofs.StreamShape.isAnchor (tok ts ps.pos) = true ∧ Proofs.StreamShape.isAnchor (tok ts (ps.pos + 1)) = true := by
  have hpk1 : ps.peek? = tok ts ps.pos := peek_tok ht
  have hpk2 : ps.advance.peek? = tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
  unfold parseNodeProperties at h
  dsimp only [] at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
             Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
             show List.range' 0 2 1 = [0, 1] from by decide,
             List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure] at h
  rw [hpk1] at h
  cases h1 : tok ts ps.pos with
  | none =>
    simp only [h1, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp at hd
  | some t =>
    cases t <;> simp only [h1] at h
    case anchor n =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpk2] at h
      cases h2 : tok ts (ps.pos + 1) with
      | none =>
        simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simp at hd
      | some t2 =>
        cases t2 <;> simp only [h2] at h
        case anchor => simp [Proofs.StreamShape.isAnchor]
        case tag hd2 sf2 =>
          rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
            simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
          · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true)
              with hany2 | hany2 <;> simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
            · simp at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp at hd
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp at hd
        all_goals
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp at hd
    case tag hd1 sf =>
      rcases Decidable.em ((hd1 != "" && hd1 != "!" && hd1 != "!!") = true) with hb | hb <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      · rcases Decidable.em ((!ps.tagHandles.any fun x => x.fst == hd1) = true) with hany | hany <;>
          simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
        · simp at h
        · simp only [hpk2] at h
          cases h2 : tok ts (ps.pos + 1) with
          | none =>
            simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp at hd
          | some t2 =>
            cases t2 <;> simp only [h2, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte] at h
            case tag hd2 sf2 =>
              rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
                simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
              · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true)
                  with hany2 | hany2 <;> simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
                · simp at h
                · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, -⟩ := h
                  simp at hd
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp at hd
            all_goals
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp at hd
      · simp only [hpk2] at h
        cases h2 : tok ts (ps.pos + 1) with
        | none =>
          simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          simp at hd
        | some t2 =>
          cases t2 <;> simp only [h2, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte] at h
          case tag hd2 sf2 =>
            rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
              simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
            · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true)
                with hany2 | hany2 <;> simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
              · simp at h
              · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, -⟩ := h
                simp at hd
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, -⟩ := h
              simp at hd
          all_goals
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp at hd
    all_goals
      simp only [ParseState.declareAnchorOpt_none, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp at hd

/-- Behind the properties of a `PropsShaped` array, `validateNodeProps` does not raise 31. -/
lemma validate_ok (hP : PropsShaped ts) : ValidateOk 31 ts := by
  intro ps ps' props ht h pre
  have hd : ¬ props.hadDuplicateAnchor = true := fun hd => (hP ps.pos).1 (flag_adjacent h ht hd)
  unfold validateNodeProps; dokw0 ts

lemma prepare_ok {ps : ParseState} (ht : ps.tokens = ts) : Ok 31 (K ts) (prepareDocumentState ps) := by
  have hd : (parseDirectives ps).2.tokens = ts := (Proofs.ParserWellBehaved.parseDirectives_tokens ps).trans ht
  unfold prepareDocumentState; dokw0 ts

lemma document_ok (hP : PropsShaped ts) {ps : ParseState} (ht : ps.tokens = ts) : Ok 31 (K ts) (parseDocument ps) := by
  have node := fun fuel => (all_ok (validate_ok hP) fuel).node
  have prep := fun (ps : ParseState) (h : ps.tokens = ts) => prepare_ok h
  unfold parseDocument; dokw0 ts

lemma loop_ok (hP : PropsShaped ts) (ps : ParseState) (docs : Array YamlDocument) (st : StreamState) (fuel : Nat)
    (ht : ps.tokens = ts) : Ok 31 (fun _ => True) (parseStreamLoop ps docs st fuel) := by
  have doc := fun (ps : ParseState) (h : ps.tokens = ts) => document_ok hP h
  induction fuel generalizing ps docs st with
  | zero => unfold parseStreamLoop; dokw0 ts
  | succ n ih =>
    have hdoc := doc ps ht
    unfold parseStreamLoop; dokw0 ts
    all_goals first
      | exact ok_err (hdoc.err _ ‹_›)
      | (refine ih _ _ _ ?_
         have h1 : K ts _ := hdoc.post _ ‹parseDocument ps = .ok _›
         have h2 := tryConsume_tok ‹_ = (_, _)›
         exact h2.trans h1)

/-- The parser does not raise `duplicateAnchor` (constructor 31) on a `PropsShaped` token array. -/
lemma unraised {tokens : Toks} (hP : PropsShaped tokens) {e : ScanError}
    (h : parseStream tokens = .error e) : e.ctorIdx ≠ 31 := by
  have ex := fun (ps : ParseState) (h : ps.tokens = tokens) tok desc => expect_ok (k := 31) h tok desc
  have loop := loop_ok hP
  have : Ok 31 (fun _ => True) (parseStream tokens) := by unfold parseStream; dokw0 tokens
  exact this.err e h

end L4YAML.Tests.Guards.DuplicateAnchorUnraised
