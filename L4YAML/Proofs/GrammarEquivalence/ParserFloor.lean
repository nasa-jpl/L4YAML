/-
Proof-only adaptation of ParseCheckFrom's state-threading recursion.
The additional semantic invariant is that a successful parse span has
net-zero flow-depth change and never descends below its entry depth.
-/
module
public import L4YAML.Proofs.Serialization.ParseCheckFrom
public import L4YAML.Proofs.Parser.ParserWellBehaved
public import Init.Data.Range.Basic

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.ParserWellBehaved
open L4YAML.Proofs.Serialization.ParseCheckFrom
namespace L4YAML.Tests.Guards.ParserFloor
set_option maxRecDepth 10000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false

def Span (p q : ParseState) : Prop :=
  q.tokens = p.tokens ∧ p.pos ≤ q.pos ∧
  flowNesting p.tokens q.pos = flowNesting p.tokens p.pos ∧
  ∀ i, p.pos ≤ i → i ≤ q.pos → flowNesting p.tokens p.pos ≤ flowNesting p.tokens i

lemma Span.of_eq {p q : ParseState} (ht : q.tokens = p.tokens) (hp : q.pos = p.pos) : Span p q := by
  refine ⟨ht, by omega, by rw [hp], ?_⟩
  intro i h1 h2
  have : i = p.pos := by omega
  rw [this]
  exact Nat.le_refl _

lemma Span.refl (p : ParseState) : Span p p := .of_eq rfl rfl

lemma Span.trans {p q r : ParseState} (h1 : Span p q) (h2 : Span q r) : Span p r := by
  obtain ⟨ht1,hp1,hd1,hf1⟩ := h1
  obtain ⟨ht2,hp2,hd2,hf2⟩ := h2
  rw [ht1] at hd2 hf2
  refine ⟨ht2.trans ht1,by omega, hd2.trans hd1,?_⟩
  intro i hi hj
  by_cases hle : i ≤ q.pos
  · exact hf1 i hi hle
  · rw [←hd1]
    exact hf2 i (by omega) hj

def neutral (t : YamlToken) : Bool :=
  match t with
  | .flowSequenceStart | .flowMappingStart | .flowSequenceEnd | .flowMappingEnd => false
  | _ => true

lemma peek_val {p : ParseState} {t : YamlToken} (h : p.peek? = some t) :
    (p.tokens[p.pos]'(pos_lt_of_peek h)).val = t := by
  have hi := pos_lt_of_peek h
  have hh := h
  rw [peek_eq_tok] at hh
  unfold tok at hh
  rw [Array.getElem?_eq_getElem hi] at hh
  exact Option.some.inj hh

lemma Span.advance_neutral {p : ParseState} {t : YamlToken} (h : p.peek? = some t)
    (hn : neutral t = true) : Span p p.advance := by
  have hi := pos_lt_of_peek h
  have he := peek_val h
  have hd := flowNesting_non_flow_step p.tokens p.pos hi
    (by rw [he]; intro h; rw [h] at hn; cases hn)
    (by rw [he]; intro h; rw [h] at hn; cases hn)
    (by rw [he]; intro h; rw [h] at hn; cases hn)
    (by rw [he]; intro h; rw [h] at hn; cases hn)
  refine ⟨rfl,by simp [ParseState.advance],hd,?_⟩
  intro i h1 h2
  change i ≤ p.pos+1 at h2
  rcases (show i = p.pos ∨ i = p.pos+1 by omega) with rfl | e
  · exact Nat.le_refl _
  · rw [e,hd]
    exact Nat.le_refl _

lemma Span.tryConsume {p : ParseState} {t : YamlToken} (hn : neutral t = true) :
    Span p (p.tryConsume t).2 := by
  unfold ParseState.tryConsume
  split
  · rename_i t' h
    split
    · rename_i hb
      have : t' = t := eq_of_beq hb
      subst this
      exact Span.advance_neutral h hn
    · exact Span.refl _
  · exact Span.refl _

lemma Span.withField (p : ParseState) (path : YamlPath) : Span p {p with currentPath := path} :=
  Span.of_eq rfl rfl

lemma Span.alias {p : ParseState} {n : String} (h : p.peek? = some (.alias n))
    (_hg : p.declaredIndex.contains n = true) : Span p p.advance :=
  Span.advance_neutral h rfl

lemma Span.anchor {p : ParseState} {n : String} (h : p.peek? = some (.anchor n)) :
    Span p p.advance := Span.advance_neutral h rfl

lemma Span.tag {p : ParseState} {hd suf : String} (h : p.peek? = some (.tag hd suf)) : Span p p.advance := Span.advance_neutral h rfl

lemma Span.declareOpt {p q : ParseState} {o : Option String} (h : Span p q) :
    Span p (q.declareAnchorOpt o) := by
  cases o with
  | none => simpa using h
  | some a =>
    exact h.trans (Span.of_eq (by rfl) (by rfl))

lemma applyNodeFinalization_floor (val : YamlValue) (ps : ParseState) (props : NodeProperties)
    (pos : YamlPos) : Span ps (applyNodeFinalization val ps props pos).2 := by
  unfold applyNodeFinalization
  dsimp only []
  split <;> split <;> exact Span.of_eq rfl rfl

/-- An opening/closing bracket pair wrapped around an otherwise
depth-preserving span preserves the outer floor as well. -/
lemma Span.wrap {p q : ParseState} {isSeq : Bool}
    (ho : p.peek? = some (if isSeq then .flowSequenceStart else .flowMappingStart))
    (hc : q.peek? = some (if isSeq then .flowSequenceEnd else .flowMappingEnd))
    (h : Span p.advance q) : Span p q.advance := by
  obtain ⟨ht,hpos,hd,hfloor⟩ := h
  change q.tokens = p.tokens at ht
  change p.pos+1 ≤ q.pos at hpos
  change flowNesting p.tokens q.pos = flowNesting p.tokens (p.pos+1) at hd
  have hi := pos_lt_of_peek ho
  have hj := pos_lt_of_peek hc
  have hop := peek_val ho
  have hcl := peek_val hc
  have hopen := flowNesting_after_flow_start_eq p.tokens p.pos hi
    (by cases isSeq <;> simp_all)
  have hq : q.pos < p.tokens.size := by rw [ht] at hj; exact hj
  have hcl' : (p.tokens[q.pos]'hq).val = (if isSeq then .flowSequenceEnd else .flowMappingEnd) := by
    simpa only [ht] using hcl
  have hclose := flowNesting_after_flow_end p.tokens q.pos hq
    (by rw [hcl']; cases isSeq <;> simp)
    (by rw [hd,hopen]; omega)
  have he : flowNesting p.tokens (q.pos+1) = flowNesting p.tokens p.pos := by
    rw [hclose,hd,hopen]; omega
  refine ⟨ht,by change p.pos ≤ q.pos+1; omega,he,?_⟩
  intro i h1 h2
  change i ≤ q.pos+1 at h2
  by_cases ha : i = p.pos
  · rw [ha]
    exact Nat.le_refl _
  by_cases hb : i = q.pos+1
  · rw [hb,he]
    exact Nat.le_refl _
  · have hf := hfloor i (by change p.pos+1 ≤ i; omega) (by omega)
    change flowNesting p.tokens (p.pos+1) ≤ flowNesting p.tokens i at hf
    rw [hopen] at hf
    omega

set_option maxHeartbeats 8000000 in
lemma parseNodeProperties_floor (ps : ParseState) (props : NodeProperties) (ps' : ParseState)
    (h : parseNodeProperties ps = .ok (props, ps')) : Span ps ps' := by
  unfold parseNodeProperties at h
  dsimp only [] at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
             Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
             show List.range' 0 2 1 = 0 :: List.range' 1 1 1 from by decide,
             show List.range' 1 1 1 = [1] from by decide,
             List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure] at h
  cases hpk : ps.peek? with
  | none =>
    simp only [hpk, ParseState.declareAnchorOpt_none, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h; exact Span.refl ps
  | some t =>
    cases t
    case anchor n =>
      rw [hpk] at h
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      cases hpk2 : (ps.advance).peek? with
      | none =>
        try simp only [hpk2] at h
        try simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        first
          | exact (Span.refl _).declareOpt
          | exact (Span.anchor hpk).declareOpt
          | exact (Span.tag hpk).declareOpt
          | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
          | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
          | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
          | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
      | some t2 =>
        cases t2 <;> simp only [hpk2, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
        case tag hd2 suf2 =>
          rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
            simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
          · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true) with hany2 | hany2 <;>
              simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
            · simp at h
            ·
              try simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              first
                | exact (Span.refl _).declareOpt
                | exact (Span.anchor hpk).declareOpt
                | exact (Span.tag hpk).declareOpt
                | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
                | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
                | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
                | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
          ·
            try simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            first
              | exact (Span.refl _).declareOpt
              | exact (Span.anchor hpk).declareOpt
              | exact (Span.tag hpk).declareOpt
              | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
              | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
              | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
              | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
        all_goals
          try simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          first
            | exact (Span.refl _).declareOpt
            | exact (Span.anchor hpk).declareOpt
            | exact (Span.tag hpk).declareOpt
            | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
            | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
            | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
            | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
    case tag hd suf =>
      rw [hpk] at h
      simp only [] at h
      rcases Decidable.em ((hd != "" && hd != "!" && hd != "!!") = true) with hb | hb <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      · rcases Decidable.em ((!ps.tagHandles.any fun x => x.fst == hd) = true) with hany | hany <;>
          simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
        · simp at h
        ·
          cases hpk2 : (ps.advance).peek? with
          | none =>
            try simp only [hpk2] at h
            try simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            first
              | exact (Span.refl _).declareOpt
              | exact (Span.anchor hpk).declareOpt
              | exact (Span.tag hpk).declareOpt
              | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
              | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
              | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
              | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
          | some t2 =>
            cases t2 <;> simp only [hpk2, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
            case tag hd2 suf2 =>
              rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
                simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
              · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true) with hany2 | hany2 <;>
                  simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
                · simp at h
                ·
                  try simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, rfl⟩ := h
                  first
                    | exact (Span.refl _).declareOpt
                    | exact (Span.anchor hpk).declareOpt
                    | exact (Span.tag hpk).declareOpt
                    | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
                    | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
                    | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
                    | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
              ·
                try simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                first
                  | exact (Span.refl _).declareOpt
                  | exact (Span.anchor hpk).declareOpt
                  | exact (Span.tag hpk).declareOpt
                  | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
                  | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
                  | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
                  | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
            all_goals
              try simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              first
                | exact (Span.refl _).declareOpt
                | exact (Span.anchor hpk).declareOpt
                | exact (Span.tag hpk).declareOpt
                | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
                | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
                | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
                | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
      ·
        cases hpk2 : (ps.advance).peek? with
        | none =>
          try simp only [hpk2] at h
          try simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          first
            | exact (Span.refl _).declareOpt
            | exact (Span.anchor hpk).declareOpt
            | exact (Span.tag hpk).declareOpt
            | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
            | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
            | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
            | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
        | some t2 =>
          cases t2 <;> simp only [hpk2, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
          case tag hd2 suf2 =>
            rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
              simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
            · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true) with hany2 | hany2 <;>
                simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
              · simp at h
              ·
                try simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                first
                  | exact (Span.refl _).declareOpt
                  | exact (Span.anchor hpk).declareOpt
                  | exact (Span.tag hpk).declareOpt
                  | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
                  | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
                  | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
                  | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
            ·
              try simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              first
                | exact (Span.refl _).declareOpt
                | exact (Span.anchor hpk).declareOpt
                | exact (Span.tag hpk).declareOpt
                | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
                | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
                | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
                | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
          all_goals
            try simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            first
              | exact (Span.refl _).declareOpt
              | exact (Span.anchor hpk).declareOpt
              | exact (Span.tag hpk).declareOpt
              | exact ((Span.anchor hpk).trans (Span.anchor hpk2)).declareOpt
              | exact ((Span.anchor hpk).trans (Span.tag hpk2)).declareOpt
              | exact ((Span.tag hpk).trans (Span.anchor hpk2)).declareOpt
              | exact ((Span.tag hpk).trans (Span.tag hpk2)).declareOpt
    all_goals
      simp only [hpk, ParseState.declareAnchorOpt_none, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact Span.refl ps


def ParseNodeFloor (n : Nat) : Prop :=
  ∀ (ps : ParseState) (m : Nat) (val : YamlValue) (ps' : ParseState),
    m ≤ n → parseNode ps m = .ok (val, ps') → Span ps ps'

variable {n : Nat}

lemma parseBlockSequenceLoop_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (items : Array YamlValue)
    (h_fuel : fuel ≤ n + 1)
    (result : Array YamlValue) (ps' : ParseState)
    (h_ok : parseBlockSequenceLoop ps fuel items = .ok (result, ps')) :
    Span ps ps' := by
  induction fuel generalizing ps items with
  | zero =>
    unfold parseBlockSequenceLoop at h_ok
    simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl ps
  | succ k ih_fuel =>
    unfold parseBlockSequenceLoop at h_ok
    simp only [bind, Except.bind] at h_ok
    split at h_ok
    · rename_i hpk
      have h_adv : Span ps ps.advance := Span.advance_neutral hpk rfl
      split at h_ok
      · exact Span.trans h_adv (ih_fuel ps.advance (items.push emptyNode) (by omega) h_ok)
      · exact Span.trans h_adv (ih_fuel ps.advance (items.push emptyNode) (by omega) h_ok)
      · exact Span.trans h_adv (ih_fuel ps.advance (items.push emptyNode) (by omega) h_ok)
      · split at h_ok
        · simp at h_ok
        · rename_i pn_res heq_pn
          obtain ⟨val_n, ps_n⟩ := pn_res
          dsimp only [] at h_ok
          have h_n := h_ih _ k val_n ps_n (by omega) heq_pn
          exact Span.trans h_adv
            (Span.trans (Span.withField ps.advance _)
              (Span.trans h_n
                (Span.trans (Span.withField ps_n _)
                  (ih_fuel _ _ (by omega) h_ok))))
    · simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl ps

lemma parseBlockSequence_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n + 1)
    (h_peek : ps.peek? = some .blockSequenceStart)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : parseBlockSequence ps fuel = .ok (val, ps')) :
    Span ps ps' ∧ ps.pos < ps'.pos := by
  unfold parseBlockSequence at h_ok
  cases fuel with
  | zero => simp at h_ok
  | succ k =>
    simp only [bind, Except.bind] at h_ok
    split at h_ok
    · simp at h_ok
    · rename_i res heq
      obtain ⟨items, ps_l⟩ := res
      dsimp only [] at h_ok
      have h_adv : Span ps ps.advance := Span.advance_neutral h_peek rfl
      have h_loop := parseBlockSequenceLoop_floor h_ih ps.advance k #[] (by omega) items ps_l heq
      have h_tail : Span ps_l (match ps_l.peek? with | some .blockEnd => ps_l.advance | _ => ps_l) := by
        split
        · exact Span.advance_neutral (by assumption) rfl
        · exact Span.refl _
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      have h_all := Span.trans h_adv (Span.trans h_loop h_tail)
      refine ⟨h_all, ?_⟩
      have h1 : ps.pos + 1 ≤ ps_l.pos := h_loop.2.1
      exact Nat.lt_of_lt_of_le (by omega) h_tail.2.1

lemma parseImplicitBlockSequenceLoop_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (items : Array YamlValue)
    (h_fuel : fuel ≤ n + 1)
    (result : Array YamlValue) (ps' : ParseState)
    (h_ok : parseImplicitBlockSequenceLoop ps fuel items = .ok (result, ps')) :
    Span ps ps' ∧ (0 < fuel → ps.peek? = some .blockEntry → ps.pos < ps'.pos) := by
  induction fuel generalizing ps items with
  | zero =>
    unfold parseImplicitBlockSequenceLoop at h_ok
    simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact ⟨Span.refl ps, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | succ k ih_fuel =>
    unfold parseImplicitBlockSequenceLoop at h_ok
    simp only [bind, Except.bind] at h_ok
    split at h_ok
    · rename_i hpk
      have h_adv : Span ps ps.advance := Span.advance_neutral hpk rfl
      have key : ∀ ps₂, Span ps.advance ps₂ → Span ps ps₂ ∧ (0 < k + 1 → ps.peek? = some .blockEntry → ps.pos < ps₂.pos) := by
        intro ps₂ h₂
        refine ⟨Span.trans h_adv h₂, fun _ _ => ?_⟩
        have := h₂.2.1; simp only [ParseState.advance] at this; omega
      split at h_ok
      · exact key _ (ih_fuel ps.advance (items.push emptyNode) (by omega) h_ok).1
      · exact key _ (ih_fuel ps.advance (items.push emptyNode) (by omega) h_ok).1
      · exact key _ (ih_fuel ps.advance (items.push emptyNode) (by omega) h_ok).1
      · exact key _ (ih_fuel ps.advance (items.push emptyNode) (by omega) h_ok).1
      · split at h_ok
        · simp at h_ok
        · rename_i pn_res heq_pn
          obtain ⟨val_n, ps_n⟩ := pn_res
          dsimp only [] at h_ok
          have h_n := h_ih _ k val_n ps_n (by omega) heq_pn
          exact key _
            (Span.trans (Span.withField ps.advance _)
              (Span.trans h_n
                (Span.trans (Span.withField ps_n _)
                  (ih_fuel _ _ (by omega) h_ok).1)))
    · rename_i hpk
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      exact ⟨Span.refl ps, fun _ h => absurd h hpk⟩

lemma parseImplicitBlockSequence_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n + 1)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : parseImplicitBlockSequence ps fuel = .ok (val, ps')) :
    Span ps ps' ∧ (1 < fuel → ps.peek? = some .blockEntry → ps.pos < ps'.pos) := by
  unfold parseImplicitBlockSequence at h_ok
  cases fuel with
  | zero => simp at h_ok
  | succ k =>
    simp only [bind, Except.bind] at h_ok
    split at h_ok
    · simp at h_ok
    · rename_i res heq
      obtain ⟨items, ps_l⟩ := res
      dsimp only [] at h_ok
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      have := parseImplicitBlockSequenceLoop_floor h_ih ps k #[] (by omega) items ps_l heq
      exact ⟨this.1, fun hk hpk => this.2 (by omega) hpk⟩


lemma parseBlockMappingEntryValue_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (keyHasContent : Bool) (keyLine keyCol : Nat)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : parseBlockMappingEntryValue ps fuel keyHasContent keyLine keyCol = .ok (val, ps')) :
    Span ps ps' := by
  unfold parseBlockMappingEntryValue at h_ok
  simp only [bind, Except.bind, pure, Except.pure] at h_ok
  have h_tc : Span ps (ps.tryConsume .value).2 := Span.tryConsume rfl
  split at h_ok
  · all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals try (obtain ⟨rfl, rfl⟩ := h_ok; exact h_tc)
    all_goals exact Span.trans h_tc (h_ih _ fuel _ _ h_fuel h_ok)
  · have h_pre : Span ps (((ps.tryConsume .value).2.tryConsume .key).2.tryConsume .value).2 :=
      Span.trans h_tc (Span.trans (Span.tryConsume rfl) (Span.tryConsume rfl))
    split at h_ok
    all_goals (try (split at h_ok))
    all_goals (first
      | (obtain ⟨rfl, rfl⟩ := h_ok; exact h_tc)
      | (obtain ⟨rfl, rfl⟩ := h_ok; exact h_pre)
      | exact Span.trans h_pre (h_ih _ fuel _ _ h_fuel h_ok))

lemma handleBlockMappingKeyEntry_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n) (pairIdx : Nat)
    (h_peek : ps.peek? = some .key)
    (key val : YamlValue) (ps' : ParseState)
    (h_ok : handleBlockMappingKeyEntry ps fuel pairIdx = .ok (key, val, ps')) :
    Span ps ps' := by
  unfold handleBlockMappingKeyEntry at h_ok
  simp only [bind, Except.bind] at h_ok
  have h_adv : Span ps ps.advance := Span.advance_neutral h_peek rfl
  split at h_ok
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok; obtain ⟨-, -, rfl⟩ := h_ok)
  all_goals (first
    | exact Span.trans h_adv (Span.trans (Span.withField _ _)
        (Span.trans (parseBlockMappingEntryValue_floor h_ih _ fuel h_fuel _ _ _ _ _ ‹_›) (Span.withField _ _)))
    | exact Span.trans h_adv (Span.trans (h_ih _ fuel _ _ h_fuel ‹_›) (Span.trans (Span.withField _ _)
        (Span.trans (parseBlockMappingEntryValue_floor h_ih _ fuel h_fuel _ _ _ _ _ ‹_›) (Span.withField _ _)))))

lemma handleBlockMappingValueEntry_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n) (pairIdx : Nat)
    (h_peek : ps.peek? = some .value)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : handleBlockMappingValueEntry ps fuel pairIdx = .ok (val, ps')) :
    Span ps ps' := by
  unfold handleBlockMappingValueEntry at h_ok
  simp only [bind, Except.bind] at h_ok
  have h_adv : Span ps ps.advance := Span.advance_neutral h_peek rfl
  split at h_ok
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok; obtain ⟨-, rfl⟩ := h_ok)
  all_goals (first
    | exact Span.trans h_adv (Span.trans (Span.withField _ _) (Span.withField _ _))
    | exact Span.trans h_adv (Span.trans (Span.withField _ _)
        (Span.trans (h_ih _ fuel _ _ h_fuel ‹_›) (Span.withField _ _))))

lemma parseBlockMappingLoop_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (pairs : Array (YamlValue × YamlValue))
    (h_fuel : fuel ≤ n + 1)
    (result : Array (YamlValue × YamlValue)) (ps' : ParseState)
    (h_ok : parseBlockMappingLoop ps fuel pairs = .ok (result, ps')) :
    Span ps ps' := by
  induction fuel generalizing ps pairs with
  | zero =>
    unfold parseBlockMappingLoop at h_ok
    simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl ps
  | succ k ih_fuel =>
    unfold parseBlockMappingLoop at h_ok
    simp only [bind, Except.bind] at h_ok
    split at h_ok
    · rename_i hpk
      split at h_ok
      · simp at h_ok
      · rename_i res heq
        obtain ⟨key, val, ps_e⟩ := res
        dsimp only [] at h_ok
        exact Span.trans (handleBlockMappingKeyEntry_floor h_ih ps k (by omega) _ hpk key val ps_e heq)
          (ih_fuel _ _ (by omega) h_ok)
    · rename_i hpk
      split at h_ok
      · simp at h_ok
      · rename_i res heq
        obtain ⟨val, ps_e⟩ := res
        dsimp only [] at h_ok
        exact Span.trans (handleBlockMappingValueEntry_floor h_ih ps k (by omega) _ hpk val ps_e heq)
          (ih_fuel _ _ (by omega) h_ok)
    · simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl ps

lemma parseBlockMapping_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n + 1)
    (h_peek : ps.peek? = some .blockMappingStart)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : parseBlockMapping ps fuel = .ok (val, ps')) :
    Span ps ps' ∧ ps.pos < ps'.pos := by
  unfold parseBlockMapping at h_ok
  cases fuel with
  | zero => simp at h_ok
  | succ k =>
    simp only [bind, Except.bind] at h_ok
    split at h_ok
    · simp at h_ok
    · rename_i res heq
      obtain ⟨pairs, ps_l⟩ := res
      dsimp only [] at h_ok
      have h_adv : Span ps ps.advance := Span.advance_neutral h_peek rfl
      have h_loop := parseBlockMappingLoop_floor h_ih ps.advance k #[] (by omega) pairs ps_l heq
      have h_tail : Span ps_l (match ps_l.peek? with | some .blockEnd => ps_l.advance | _ => ps_l) := by
        split
        · exact Span.advance_neutral (by assumption) rfl
        · exact Span.refl _
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      refine ⟨Span.trans h_adv (Span.trans h_loop h_tail), ?_⟩
      have h1 : ps.pos + 1 ≤ ps_l.pos := h_loop.2.1
      exact Nat.lt_of_lt_of_le (by omega) h_tail.2.1


lemma parseExplicitKey_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : parseExplicitKey ps fuel = .ok (val, ps')) :
    Span ps ps' := by
  unfold parseExplicitKey at h_ok
  split at h_ok
  · simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
  · simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
  · simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
  · exact h_ih _ fuel _ _ h_fuel h_ok

lemma parseFlowMappingValue_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (savedPath : YamlPath) (keyContent : String)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : parseFlowMappingValue ps fuel savedPath keyContent = .ok (val, ps')) :
    Span ps ps' := by
  unfold parseFlowMappingValue at h_ok
  simp only [bind, Except.bind] at h_ok
  have h_pre : Span ps (({ ps with currentPath := savedPath.push (.key keyContent) }.tryConsume .key).2.tryConsume .value).2 :=
    Span.trans (Span.withField _ _) (Span.trans (Span.tryConsume rfl) (Span.tryConsume rfl))
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
  all_goals (simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok; obtain ⟨-, rfl⟩ := h_ok)
  all_goals (first
    | exact Span.trans h_pre (Span.withField _ _)
    | exact Span.trans h_pre (Span.trans (h_ih _ fuel _ _ h_fuel ‹_›) (Span.withField _ _)))

lemma parseSinglePairMapping_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n + 1)
    (h_peek : ps.peek? = some .key)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : parseSinglePairMapping ps fuel = .ok (val, ps')) :
    Span ps ps' := by
  unfold parseSinglePairMapping at h_ok
  simp only [bind, Except.bind] at h_ok
  have h_adv : Span ps ps.advance := Span.advance_neutral h_peek rfl
  split at h_ok
  · simp at h_ok
  · rename_i k
    split at h_ok <;> first | contradiction | skip
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (first | (split at h_ok <;> first | contradiction | skip) | skip)
    all_goals (simp only [Except.ok.injEq] at h_ok)
    all_goals (obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok)
    all_goals try exact Span.trans h_adv (Span.trans (Span.withField ps.advance _)
        (Span.trans (Span.tryConsume rfl) (Span.withField _ _)))
    all_goals try exact Span.trans h_adv (Span.trans (Span.withField ps.advance _)
        (Span.trans (Span.tryConsume rfl) (Span.trans (h_ih _ k _ _ (by omega) (by assumption))
          (Span.withField _ _))))
    all_goals try exact Span.trans h_adv (Span.trans (h_ih _ k _ _ (by omega) (by assumption))
        (Span.trans (Span.withField _ _) (Span.trans (Span.tryConsume rfl) (Span.withField _ _))))
    all_goals exact Span.trans h_adv (Span.trans (h_ih _ k _ _ (by omega) (by assumption))
        (Span.trans (Span.withField _ _) (Span.trans (Span.tryConsume rfl)
          (Span.trans (h_ih _ k _ _ (by omega) (by assumption)) (Span.withField _ _)))))

lemma parseFlowSequenceLoop_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (items : Array YamlValue)
    (h_fuel : fuel ≤ n + 1)
    (result : Array YamlValue) (ps' : ParseState)
    (h_ok : parseFlowSequenceLoop ps fuel items = .ok (result, ps')) :
    Span ps ps' := by
  induction fuel generalizing ps items with
  | zero =>
    unfold parseFlowSequenceLoop at h_ok
    simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
  | succ k ih_fuel =>
    unfold parseFlowSequenceLoop at h_ok
    simp only [bind, Except.bind, pure, Except.pure] at h_ok
    split at h_ok
    next =>
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
    next =>
      split at h_ok
      · split at h_ok
        next hfe =>
          have h_adv : Span ps ps.advance := Span.advance_neutral hfe rfl
          split at h_ok
          next hk =>
            split at h_ok
            next => simp at h_ok
            next spm_res heq_spm =>
              obtain ⟨mv, ps3⟩ := spm_res; dsimp only [] at h_ok
              have hk' : ParseState.peek? { ps.advance with
                currentPath := ps.advance.currentPath.push (.index items.size) } = some .key := hk
              exact Span.trans h_adv (Span.trans (Span.withField ps.advance _)
                  (Span.trans (parseSinglePairMapping_floor h_ih _ k (by omega) hk' mv ps3 heq_spm)
                    (Span.trans (Span.withField ps3 _) (ih_fuel _ _ (by omega) h_ok))))
          next =>
            simp only [Except.ok.injEq] at h_ok
            obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact h_adv
          next =>
            split at h_ok
            next => simp at h_ok
            next pn_res heq_pn =>
              obtain ⟨v, ps3⟩ := pn_res; dsimp only [] at h_ok
              exact Span.trans h_adv (Span.trans (Span.withField ps.advance _)
                  (Span.trans (h_ih _ k v ps3 (by omega) heq_pn)
                    (Span.trans (Span.withField ps3 _) (ih_fuel _ _ (by omega) h_ok))))
        next =>
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
      · split at h_ok
        next hk =>
          split at h_ok
          next => simp at h_ok
          next spm_res heq_spm =>
            obtain ⟨mv, ps3⟩ := spm_res; dsimp only [] at h_ok
            have hk' : ParseState.peek? { ps with
              currentPath := ps.currentPath.push (.index items.size) } = some .key := hk
            exact Span.trans (Span.withField ps _)
                (Span.trans (parseSinglePairMapping_floor h_ih _ k (by omega) hk' mv ps3 heq_spm)
                  (Span.trans (Span.withField ps3 _) (ih_fuel _ _ (by omega) h_ok)))
        next =>
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
        next =>
          split at h_ok
          next => simp at h_ok
          next pn_res heq_pn =>
            obtain ⟨v, ps3⟩ := pn_res; dsimp only [] at h_ok
            exact Span.trans (Span.withField ps _)
                (Span.trans (h_ih _ k v ps3 (by omega) heq_pn)
                  (Span.trans (Span.withField ps3 _) (ih_fuel _ _ (by omega) h_ok)))

lemma parseFlowSequence_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n + 1)
    (h_peek : ps.peek? = some .flowSequenceStart)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : parseFlowSequence ps fuel = .ok (val, ps')) :
    Span ps ps' ∧ ps.pos < ps'.pos := by
  unfold parseFlowSequence at h_ok
  simp only [bind, Except.bind] at h_ok
  split at h_ok
  · simp at h_ok
  · rename_i k
    split at h_ok
    · simp at h_ok
    · rename_i loop_res heq_loop
      obtain ⟨items, ps_loop⟩ := loop_res
      dsimp only [] at h_ok
      have h_loop := parseFlowSequenceLoop_floor h_ih ps.advance k #[] (by omega) items ps_loop heq_loop
      split at h_ok
      · rename_i hend
        simp only [Except.ok.injEq] at h_ok
        obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
        have h1 : ps.pos + 1 ≤ ps_loop.pos := h_loop.2.1
        exact ⟨Span.wrap (isSeq := true) h_peek hend h_loop,
          by simp only [ParseState.advance]; omega⟩
      · simp at h_ok

lemma parseFlowMappingLoop_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (pairs : Array (YamlValue × YamlValue))
    (h_fuel : fuel ≤ n + 1)
    (result : Array (YamlValue × YamlValue)) (ps' : ParseState)
    (h_ok : parseFlowMappingLoop ps fuel pairs = .ok (result, ps')) :
    Span ps ps' := by
  induction fuel generalizing ps pairs with
  | zero =>
    unfold parseFlowMappingLoop at h_ok
    simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
  | succ k ih_fuel =>
    unfold parseFlowMappingLoop at h_ok
    simp only [bind, Except.bind, pure, Except.pure] at h_ok
    split at h_ok
    next =>
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
    next =>
      split at h_ok
      · split at h_ok
        next hfe =>
          have h_adv : Span ps ps.advance := Span.advance_neutral hfe rfl
          split at h_ok
          next =>
            simp only [Except.ok.injEq] at h_ok
            obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact h_adv
          next hk =>
            split at h_ok
            next => simp at h_ok
            next ek_res heq_ek =>
              obtain ⟨key_v, ps_ek⟩ := ek_res; dsimp only [] at h_ok
              split at h_ok
              next => simp at h_ok
              next fmv_res heq_fmv =>
                obtain ⟨val_v, ps_fmv⟩ := fmv_res; dsimp only [] at h_ok
                exact Span.trans h_adv (Span.trans (Span.advance_neutral hk rfl)
                    (Span.trans (parseExplicitKey_floor h_ih ps.advance.advance k (by omega) key_v ps_ek heq_ek)
                      (Span.trans (parseFlowMappingValue_floor h_ih ps_ek k (by omega) _ _ val_v ps_fmv heq_fmv)
                        (ih_fuel _ _ (by omega) h_ok))))
          next =>
            split at h_ok
            next => simp at h_ok
            next pn_res heq_pn =>
              obtain ⟨key_v, ps_pn⟩ := pn_res; dsimp only [] at h_ok
              split at h_ok
              next => simp at h_ok
              next fmv_res heq_fmv =>
                obtain ⟨val_v, ps_fmv⟩ := fmv_res; dsimp only [] at h_ok
                exact Span.trans h_adv
                    (Span.trans (h_ih _ k key_v ps_pn (by omega) heq_pn)
                      (Span.trans (parseFlowMappingValue_floor h_ih ps_pn k (by omega) _ _ val_v ps_fmv heq_fmv)
                        (ih_fuel _ _ (by omega) h_ok)))
        next =>
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
      · split at h_ok
        next =>
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok; exact Span.refl _
        next hk =>
          split at h_ok
          next => simp at h_ok
          next ek_res heq_ek =>
            obtain ⟨key_v, ps_ek⟩ := ek_res; dsimp only [] at h_ok
            split at h_ok
            next => simp at h_ok
            next fmv_res heq_fmv =>
              obtain ⟨val_v, ps_fmv⟩ := fmv_res; dsimp only [] at h_ok
              exact Span.trans (Span.advance_neutral hk rfl)
                  (Span.trans (parseExplicitKey_floor h_ih ps.advance k (by omega) key_v ps_ek heq_ek)
                    (Span.trans (parseFlowMappingValue_floor h_ih ps_ek k (by omega) _ _ val_v ps_fmv heq_fmv)
                      (ih_fuel _ _ (by omega) h_ok)))
        next =>
          split at h_ok
          next => simp at h_ok
          next pn_res heq_pn =>
            obtain ⟨key_v, ps_pn⟩ := pn_res; dsimp only [] at h_ok
            split at h_ok
            next => simp at h_ok
            next fmv_res heq_fmv =>
              obtain ⟨val_v, ps_fmv⟩ := fmv_res; dsimp only [] at h_ok
              exact Span.trans (h_ih _ k key_v ps_pn (by omega) heq_pn)
                  (Span.trans (parseFlowMappingValue_floor h_ih ps_pn k (by omega) _ _ val_v ps_fmv heq_fmv)
                    (ih_fuel _ _ (by omega) h_ok))

lemma parseFlowMapping_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n + 1)
    (h_peek : ps.peek? = some .flowMappingStart)
    (val : YamlValue) (ps' : ParseState)
    (h_ok : parseFlowMapping ps fuel = .ok (val, ps')) :
    Span ps ps' ∧ ps.pos < ps'.pos := by
  unfold parseFlowMapping at h_ok
  simp only [bind, Except.bind] at h_ok
  split at h_ok
  · simp at h_ok
  · rename_i k
    split at h_ok
    · simp at h_ok
    · rename_i loop_res heq_loop
      obtain ⟨pairs, ps_loop⟩ := loop_res
      dsimp only [] at h_ok
      have h_loop := parseFlowMappingLoop_floor h_ih ps.advance k #[] (by omega) pairs ps_loop heq_loop
      split at h_ok
      · rename_i hend
        simp only [Except.ok.injEq] at h_ok
        obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
        have h1 : ps.pos + 1 ≤ ps_loop.pos := h_loop.2.1
        exact ⟨Span.wrap (isSeq := false) h_peek hend h_loop,
          by simp only [ParseState.advance]; omega⟩
      · simp at h_ok

/-- Content dispatch; the second component is the stuck analysis: content that
is not an empty node consumes something. -/
lemma parseNodeContent_floor (h_ih : ParseNodeFloor n)
    (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (props : NodeProperties) (isSeqEntry : Bool) (val : YamlValue) (ps' : ParseState)
    (h_ok : parseNodeContent ps fuel props isSeqEntry = .ok (val, ps')) :
    Span ps ps' ∧ (ps'.pos = ps.pos → 1 < fuel →
      emptyFollowerTok ps.peek? = true ∨ (isSeqEntry = true ∧ ps.peek? = some .blockEntry)) := by
  unfold parseNodeContent at h_ok
  split at h_ok
  · rename_i hpk
    simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
    exact ⟨Span.advance_neutral hpk rfl, fun h => by simp [ParseState.advance] at h⟩
  · rename_i hpk
    have := parseBlockSequence_floor h_ih ps fuel (by omega) hpk val ps' h_ok
    exact ⟨this.1, fun h => by omega⟩
  · rename_i hpk
    have := parseBlockMapping_floor h_ih ps fuel (by omega) hpk val ps' h_ok
    exact ⟨this.1, fun h => by omega⟩
  · rename_i hpk
    split at h_ok
    · rename_i hse
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      exact ⟨Span.refl _, fun _ _ => Or.inr ⟨hse, hpk⟩⟩
    · have := parseImplicitBlockSequence_floor h_ih ps fuel (by omega) val ps' h_ok
      exact ⟨this.1, fun h hf => absurd (this.2 hf hpk) (by omega)⟩
  · rename_i hpk
    have := parseFlowSequence_floor h_ih ps fuel (by omega) hpk val ps' h_ok
    exact ⟨this.1, fun h => by omega⟩
  · rename_i hpk
    have := parseFlowMapping_floor h_ih ps fuel (by omega) hpk val ps' h_ok
    exact ⟨this.1, fun h => by omega⟩
  · simp only [Except.ok.injEq] at h_ok
    obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
    refine ⟨Span.refl _, fun _ _ => Or.inl ?_⟩
    unfold emptyFollowerTok
    cases hpk : ps.peek? with
    | none => rfl
    | some t =>
      cases t
      all_goals first
        | rfl
        | exact absurd hpk ‹_›
        | exact absurd hpk (‹∀ c s, ps.peek? = some (YamlToken.scalar c s) → False› _ _)


set_option maxHeartbeats 800000 in
/-- Every `parseNode` call satisfies `Span`: the alias guard (`Span.alias`), the
properties stage (`parseNodeProperties_floor`), content, finalization. Capstone
7.7 via S5. -/
lemma parseNode_floor_all : ∀ n, ParseNodeFloor n := by
  intro n
  induction n with
  | zero =>
    intro ps m val ps' h_le h_ok
    have : m = 0 := by omega
    subst this
    simp [parseNode] at h_ok
  | succ n ih =>
    intro ps m val ps' h_le h_ok
    cases m with
    | zero => simp [parseNode] at h_ok
    | succ k =>
      have h_k_le : k ≤ n := by omega
      unfold parseNode at h_ok
      simp only [bind, Except.bind, pure, Except.pure] at h_ok
      split at h_ok
      · rename_i _ name hpk
        split at h_ok <;> first | contradiction | skip
        rename_i hguard
        have hg : ps.declaredIndex.contains name = true := by
          simpa [Bool.not_eq_true'] using hguard
        split at h_ok <;> (
          simp only [Except.ok.injEq] at h_ok
          obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok)
        · exact Span.trans (Span.alias hpk hg) (Span.of_eq rfl rfl)
        · exact Span.alias hpk hg
      · split at h_ok
        · simp at h_ok
        · rename_i props_res heq_props
          obtain ⟨props, ps_props⟩ := props_res
          dsimp only [] at h_ok
          have h_props := parseNodeProperties_floor ps props ps_props heq_props
          split at h_ok <;> first | contradiction | skip
          split at h_ok
          · simp at h_ok
          · rename_i content_res heq_content
            obtain ⟨val_c, ps_c⟩ := content_res
            dsimp only [] at h_ok
            have h_content := (parseNodeContent_floor ih ps_props k h_k_le props _ val_c ps_c heq_content).1
            simp only [Except.ok.injEq] at h_ok
            obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
            exact Span.trans h_props (Span.trans h_content (applyNodeFinalization_floor val_c ps_c props _))

lemma parseNode_floor (ps : ParseState) (m : Nat) (val : YamlValue) (ps' : ParseState)
    (h_ok : parseNode ps m = .ok (val, ps')) : Span ps ps' :=
  parseNode_floor_all m ps m val ps' (Nat.le_refl m) h_ok


end L4YAML.Tests.Guards.ParserFloor
