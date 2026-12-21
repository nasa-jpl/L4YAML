module

public import L4YAML.Proofs.Parser.TokenGrammar
public import L4YAML.Proofs.Parser.ParserWellBehaved
public import L4YAML.Proofs.Serialization.ParseCheckFrom
import all Init.Data.Range.Basic

@[expose] public section

/-! # Parser acceptance gives the token grammar — 7.7 `parse_iff_grammar`, leg `shape`

The converse of `parseStream_accepts`, on the three places where `parseStream` is more lenient than
`TG`: a block collection with no `.blockEnd`, a directive run with no `---`, a repeated property.
Each is a premise on the token array (`BlockEndsCover`, `DirectivesClosed`, `PropsShaped`). -/

namespace L4YAML.Proofs.StreamShape

open L4YAML L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar

lemma tok_eq (ts : Toks) (i : Nat) : Serialization.ParseCheckFrom.tok ts i = tok ts i := rfl

lemma peek_tok {ts : Toks} {ps : ParseState} (h : ps.tokens = ts) : ps.peek? = tok ts ps.pos := by
  rw [Serialization.ParseCheckFrom.peek_eq_tok, h]; rfl

def isAnchor : Option YamlToken → Bool
  | some (.anchor _) => true
  | _ => false

def isTag : Option YamlToken → Bool
  | some (.tag ..) => true
  | _ => false

/-- No two adjacent anchors and no two adjacent tags: `[96] c-ns-properties` has one of each. -/
def PropsShaped (ts : Toks) : Prop :=
  ∀ i, ¬ (isAnchor (tok ts i) = true ∧ isAnchor (tok ts (i + 1)) = true) ∧
    ¬ (isTag (tok ts i) = true ∧ isTag (tok ts (i + 1)) = true)

set_option maxHeartbeats 3200000 in
/-- The properties stage consumed a `props` span. -/
lemma props_shape {ts : Toks} {ps ps' : ParseState} {props : NodeProperties}
    (h : parseNodeProperties ps = .ok (props, ps')) (ht : ps.tokens = ts) (hP : PropsShaped ts) :
    TG ts .props ps.pos ps'.pos := by
  have hpk1 : ps.peek? = tok ts ps.pos := peek_tok ht
  have hpk2 : ps.advance.peek? = tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
  have hP0 := hP ps.pos
  unfold parseNodeProperties at h
  dsimp only [] at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',
             Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
             show List.range' 0 2 1 = [0, 1] from by decide,
             List.forIn_cons, List.forIn_nil, bind, Except.bind, pure, Except.pure] at h
  rw [hpk1] at h
  cases h1 : tok ts ps.pos with
  | none =>
    simp only [h1] at h
    simp only [ParseState.declareAnchorOpt_none, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact .props_none (by simp [h1, isProp])
  | some t =>
    simp only [h1] at h
    cases t
    case anchor n =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hpk2] at h
      cases h2 : tok ts (ps.pos + 1) with
      | none =>
        simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact .props_anchor h1 (by simp [h2, isProp])
      | some t2 =>
        cases t2 <;> simp only [h2, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] at h
        case anchor => exact absurd ⟨by simp [h1, isAnchor], by simp [h2, isAnchor]⟩ hP0.1
        case tag hd2 sf2 =>
          rcases Decidable.em ((hd2 != "" && hd2 != "!" && hd2 != "!!") = true) with hb2 | hb2 <;>
            simp only [hb2, Bool.false_eq_true, ↓reduceIte] at h
          · rcases Decidable.em ((!(ps.advance).tagHandles.any fun x => x.fst == hd2) = true)
              with hany2 | hany2 <;> simp only [hany2, Bool.false_eq_true, ↓reduceIte] at h
            · simp at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact .props_anchorTag h1 h2
          · simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact .props_anchorTag h1 h2
        all_goals
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact .props_anchor h1 (by simp [h2, isProp])
    case tag hd sf =>
      simp only [] at h
      rcases Decidable.em ((hd != "" && hd != "!" && hd != "!!") = true) with hb | hb <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      · rcases Decidable.em ((!ps.tagHandles.any fun x => x.fst == hd) = true) with hany | hany <;>
          simp only [hany, Bool.false_eq_true, ↓reduceIte] at h
        · simp at h
        · simp only [hpk2] at h
          cases h2 : tok ts (ps.pos + 1) with
          | none =>
            simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact .props_tag h1 (by simp [h2, isProp])
          | some t2 =>
            cases t2 <;> simp only [h2, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte] at h
            case tag => exact absurd ⟨by simp [h1, isTag], by simp [h2, isTag]⟩ hP0.2
            case anchor n2 =>
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact .props_tagAnchor h1 h2
            all_goals
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              exact .props_tag h1 (by simp [h2, isProp])
      · simp only [hpk2] at h
        cases h2 : tok ts (ps.pos + 1) with
        | none =>
          simp only [h2, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          exact .props_tag h1 (by simp [h2, isProp])
        | some t2 =>
          cases t2 <;> simp only [h2, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte] at h
          case tag => exact absurd ⟨by simp [h1, isTag], by simp [h2, isTag]⟩ hP0.2
          case anchor n2 =>
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact .props_tagAnchor h1 h2
          all_goals
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact .props_tag h1 (by simp [h2, isProp])
    all_goals
      simp only [ParseState.declareAnchorOpt_none, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact .props_none (by simp [h1, isProp])

/-! ### Block balance over a token span -/

/-- `+1` on a block-collection start, `-1` on `.blockEnd`. -/
def wt : Option YamlToken → Int
  | some .blockSequenceStart | some .blockMappingStart => 1
  | some .blockEnd => -1
  | _ => 0

/-- Block starts minus block ends over `[i, j)`. -/
def df (ts : Toks) (i j : Nat) : Int :=
  ((List.range' i (j - i)).map (fun k => wt (tok ts k))).sum

@[simp] lemma df_self (ts : Toks) (i : Nat) : df ts i i = 0 := by simp [df]

lemma df_one (ts : Toks) (i : Nat) : df ts i (i + 1) = wt (tok ts i) := by simp [df]

lemma df_add (ts : Toks) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k) :
    df ts i k = df ts i j + df ts j k := by
  unfold df
  have : List.range' i (k - i) = List.range' i (j - i) ++ List.range' j (k - j) := by
    have h := List.range'_append_1 (s := i) (m := j - i) (n := k - j)
    rw [show i + (j - i) = j by omega, show j - i + (k - j) = k - i by omega] at h
    exact h.symm
  rw [this, List.map_append, List.sum_append]

lemma df_succ (ts : Toks) {i k : Nat} (h : i < k) : df ts i k = wt (tok ts i) + df ts (i + 1) k := by
  rw [df_add ts (Nat.le_succ i) h, df_one]

/-- The tokens a successful run can stop a node in front of: not an alias, a property, `.streamStart`,
a comment or a placeholder (`parseNodeContent`'s fall-through reads those as an empty node). -/
def endOk : Option YamlToken → Bool
  | some (.alias _) | some (.anchor _) | some (.tag ..) | some .streamStart | some (.comment _)
  | some .placeholder => false
  | _ => true

/-- What a successful call on `[i, j)` gives: the span closes no more blocks than it opens, and when
it closes them all and stops at an `endOk` token it derives `s`. -/
def QE (ts : Toks) (E : Option YamlToken → Prop) (P : Prop) (i j : Nat) : Prop :=
  0 ≤ df ts i j ∧ (df ts i j ≤ 0 → E (tok ts j) → P)

/-- `QE` at the `endOk` stop, for the symbol `s`. -/
abbrev Q (ts : Toks) (s : Sym) (i j : Nat) : Prop := QE ts (fun o => endOk o = true) (TG ts s i j) i j

lemma QE.nil {ts : Toks} {E : Option YamlToken → Prop} {P : Prop} {i : Nat}
    (h : E (tok ts i) → P) : QE ts E P i i :=
  ⟨by simp, fun _ he => h he⟩

/-- Behind a balanced prefix `[i0, i)` the span `[i, j)` decides. -/
lemma QE.skip {ts : Toks} {E : Option YamlToken → Prop} {P P' : Prop} {i0 i j : Nat}
    (hw : df ts i0 i = 0) (h0 : i0 ≤ i) (hij : i ≤ j) (hq : QE ts E P i j)
    (f : P → P') : QE ts E P' i0 j := by
  have hs := df_add ts h0 hij
  exact ⟨by have := hq.1; omega, fun hd he => f (hq.2 (by omega) he)⟩

/-- Two consecutive calls behind a balanced prefix. -/
lemma QE.seq {ts : Toks} {E1 E2 : Option YamlToken → Prop} {P1 P2 P : Prop} {i0 i m j : Nat}
    (hw : df ts i0 i = 0) (h0 : i0 ≤ i) (him : i ≤ m) (hmj : m ≤ j)
    (h1 : QE ts E1 P1 i m) (h2 : QE ts E2 P2 m j)
    (hend : P2 → E2 (tok ts j) → E1 (tok ts m))
    (f : P1 → P2 → P) : QE ts E2 P i0 j := by
  have hs := df_add ts h0 (Nat.le_trans him hmj)
  have hs2 := df_add ts him hmj
  have := h1.1
  have := h2.1
  refine ⟨by omega, fun hd he => ?_⟩
  have t2 := h2.2 (by omega) he
  exact f (h1.2 (by omega) (hend t2 he)) t2

/-- A block collection: the start at `i`, the entries, then `.blockEnd` at `m` or nothing. -/
lemma QE.block {ts : Toks} {E : Option YamlToken → Prop} {s : Sym} {P : Prop} {i m j : Nat}
    (hw : wt (tok ts i) = 1) (him : i + 1 ≤ m) (hq : Q ts s (i + 1) m)
    (hj : (tok ts m = some .blockEnd ∧ j = m + 1) ∨ (tok ts m ≠ some .blockEnd ∧ j = m))
    (f : TG ts s (i + 1) m → tok ts m = some .blockEnd → j = m + 1 → P) : QE ts E P i j := by
  have h1 := df_succ ts (by omega : i < m)
  have := hq.1
  rcases hj with ⟨hb, rfl⟩ | ⟨_, rfl⟩
  · have h2 := df_add ts (by omega : i ≤ m) (Nat.le_add_right m 1)
    rw [df_one, hb] at h2
    simp only [wt] at h2
    exact ⟨by omega, fun hd _ => f (hq.2 (by omega) (by simp [hb, endOk])) hb rfl⟩
  · exact ⟨by omega, fun hd _ => by omega⟩

open L4YAML.Proofs.Serialization.ParseCheckFrom (CF ParseNodeCF parseNode_cf_all)

lemma tok_lt {ts : Toks} {p : Nat} {t : YamlToken} (h : tok ts p = some t) : p < ts.size := by
  rcases Nat.lt_or_ge p ts.size with hn | hn
  · exact hn
  · unfold tok at h
    rw [Array.getElem?_eq_none hn] at h
    simp at h

lemma adv_tokens (ps : ParseState) : ps.advance.tokens = ps.tokens := rfl
lemma adv_pos (ps : ParseState) : ps.advance.pos = ps.pos + 1 := rfl

/-- The empty node behind a `-`: the next token is `-`, `.blockEnd`, a `.key` or the end. -/
lemma emptyNode_seq {ts : Toks} {i : Nat} (hi : tok ts i = some .blockEntry)
    (h : tok ts (i + 1) = some .blockEntry ∨ emptyFollower (tok ts (i + 1)) = true) :
    TG ts .node (i + 1) (i + 1) := by
  refine .node (.props_none ?_) (fun hlt => absurd hlt (Nat.lt_irrefl _)) ?_
  · rcases h with h | h
    · simp [h, isProp]
    · cases ho : tok ts (i + 1) with
      | none => rfl
      | some t => cases t <;> simp_all [isProp, emptyFollower]
  · have hse : isSeqEntryAt ts (i + 1) = true := by simp [isSeqEntryAt, hi]
    rw [hse]
    rcases h with h | h
    · exact .content_seqEntryEmpty h
    · exact .content_empty h

/-- An empty node in front of an `emptyFollower`. -/
lemma emptyNode_tg {ts : Toks} {i : Nat} (h : emptyFollower (tok ts i) = true) :
    TG ts .node i i := by
  refine .node (.props_none ?_) (fun hlt => absurd hlt (Nat.lt_irrefl _)) (.content_empty h)
  cases ho : tok ts i with
  | none => rfl
  | some t => cases t <;> simp_all [isProp, emptyFollower]

lemma seqEntries_head {ts : Toks} {m j : Nat} (h : TG ts .seqEntries m j)
    (he : endOk (tok ts j) = true) : endOk (tok ts m) = true := by
  cases h with
  | seqEntries_nil _ => exact he
  | seqEntries_cons hb _ _ => simp [hb, endOk]

variable {ts : Toks} {n : Nat}

/-- `parseNode` at every fuel up to `n` with four units per remaining token. -/
def NodeSh (ts : Toks) (n : Nat) : Prop :=
  ∀ (ps : ParseState) (m : Nat) (val : YamlValue) (ps' : ParseState),
    m ≤ n → parseNode ps m = .ok (val, ps') → ps.tokens = ts →
    4 * (ts.size - ps.pos) + 4 ≤ m → Q ts .node ps.pos ps'.pos

lemma node_cf {ps : ParseState} {m : Nat} {val : YamlValue} {ps' : ParseState}
    (h : parseNode ps m = .ok (val, ps')) (ht : ps.tokens = ts) :
    ps'.tokens = ts ∧ ps.pos ≤ ps'.pos := by
  have := Serialization.ParseCheckFrom.parseNode_cf ps m val ps' h
  exact ⟨this.1.trans ht, this.2.1⟩

lemma blockSeqLoop_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat) (items : Array YamlValue)
    (h_fuel : fuel ≤ n + 1) (res : Array YamlValue) (ps' : ParseState)
    (h_ok : parseBlockSequenceLoop ps fuel items = .ok (res, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) + 1 ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ Q ts .seqEntries ps.pos ps'.pos := by
  induction fuel generalizing ps items with
  | zero => omega
  | succ k ih =>
    unfold parseBlockSequenceLoop at h_ok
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
          (_ : parseBlockSequenceLoop ps.advance k (items.push emptyNode) = .ok (res, ps')),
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

lemma tc_hit {ps : ParseState} {t : YamlToken} (ht : ps.tokens = ts)
    (h : tok ts ps.pos = some t) : ps.tryConsume t = (true, ps.advance) :=
  Serialization.ParseCheckFrom.tryConsume_of_peek ps t (by rw [peek_tok ht]; exact h)

lemma tc_miss {ps : ParseState} {t : YamlToken} (ht : ps.tokens = ts)
    (h : tok ts ps.pos ≠ some t) : ps.tryConsume t = (false, ps) := by
  rcases hres : ps.tryConsume t with ⟨b, ps'⟩
  rcases Serialization.ParseCheckFrom.tryConsume_eq ps t b ps' hres with ⟨rfl, rfl, _⟩ | ⟨_, hp, _⟩
  · rfl
  · rw [peek_tok ht] at hp; exact absurd hp h

lemma peekNext_tok {ps : ParseState} (h : ps.tokens = ts) : ps.peekNext? = tok ts (ps.pos + 1) :=
  peek_tok (ps := ps.advance) h

lemma peekPos_getD {ps : ParseState} (h : ps.tokens = ts) :
    ps.peekPos?.getD { offset := 0, line := 0, col := 0 } = posAt ts ps.pos := by
  unfold ParseState.peekPos?
  rw [h]
  by_cases hi : ps.pos < ts.size
  · simp [hi, posAt]
  · simp [hi, posAt]

lemma get_val {k : Nat} (hk : k < ts.size) : some ts[k]!.val = tok ts k := by
  rw [getElem!_pos ts k hk]; simp [tok, Array.getElem?_eq_getElem hk]

lemma get_pos {k : Nat} (hk : k < ts.size) : ts[k]!.pos = posAt ts k := by
  rw [getElem!_pos ts k hk]; simp [posAt, Array.getElem?_eq_getElem hk]

lemma tok_none {p : Nat} (h : ts.size ≤ p) : tok ts p = none := by
  simp [tok, Array.getElem?_eq_none h]

set_option maxHeartbeats 2000000 in
/-- The property-indentation loop of `parseBlockMappingEntryValue` passed: `ValuePropsOk`. -/
lemma valueProps_loop_inv {ps : ParseState} {m kc : Nat} (htk : ps.tokens = ts) (hp : ps.pos = m + 1)
    (hm : m < ts.size)
    {v : PUnit.{1}}
    (h : (forIn [ps.pos:min (ps.pos + 2) ps.tokens.size] (PUnit.unit : PUnit.{1}) fun i _ =>
      match ps.tokens[i]!.val with
      | YamlToken.anchor _ =>
        if ((ps.tokens[i]!.pos.line != if ps.pos > 0 then ps.tokens[ps.pos - 1]!.pos.line else 0) &&
              decide (ps.tokens[i]!.pos.col ≤ kc)) = true then
          match (throw (ScanError.trailingContent ps.tokens[i]!.pos.line ps.tokens[i]!.pos.col) :
              Except ScanError PUnit.{1}) with
          | Except.error err => Except.error err
          | Except.ok _ => Except.ok (ForInStep.yield PUnit.unit)
        else Except.ok (ForInStep.yield PUnit.unit)
      | YamlToken.tag _ _ =>
        if ((ps.tokens[i]!.pos.line != if ps.pos > 0 then ps.tokens[ps.pos - 1]!.pos.line else 0) &&
              decide (ps.tokens[i]!.pos.col ≤ kc)) = true then
          match (throw (ScanError.trailingContent ps.tokens[i]!.pos.line ps.tokens[i]!.pos.col) :
              Except ScanError PUnit.{1}) with
          | Except.error err => Except.error err
          | Except.ok _ => Except.ok (ForInStep.yield PUnit.unit)
        else Except.ok (ForInStep.yield PUnit.unit)
      | _ => Except.ok (ForInStep.done PUnit.unit)) = (Except.ok v : Except ScanError PUnit.{1})) :
    ValuePropsOk ts m kc := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  simp only [Std.Legacy.Range.size, Nat.div_one, Nat.add_sub_cancel,
    show (ps.pos > 0) = True from by simp [hp], ↓reduceIte] at h
  have cond : ∀ k, ((posAt ts k).line != (posAt ts m).line && decide ((posAt ts k).col ≤ kc)) = false →
      ValuePropOk ts m kc k := by
    intro k hc
    unfold ValuePropOk lineAt colAt
    rcases Nat.lt_or_ge kc (posAt ts k).col with h | h
    · exact Or.inr h
    · left
      simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at hc
      rcases hc with hc | hc
      · exact hc
      · omega
  have hn : min (ps.pos + 2) ps.tokens.size - ps.pos = 0 ∨
      min (ps.pos + 2) ps.tokens.size - ps.pos = 1 ∨
      min (ps.pos + 2) ps.tokens.size - ps.pos = 2 := by omega
  rcases hn with hn | hn | hn <;> rw [hn] at h
  · have h1 : ts.size ≤ m + 1 := by rw [htk, hp] at hn; omega
    exact ⟨fun hpr => by simp [tok_none h1, isProp] at hpr,
      fun hpr => by simp [tok_none h1, isProp] at hpr⟩
  · have h1 : m + 1 < ts.size := by rw [htk, hp] at hn; omega
    have h2 : ts.size ≤ m + 2 := by rw [htk, hp] at hn; omega
    simp only [List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, hp, htk,
      Nat.add_sub_cancel] at h
    rw [get_pos h1, get_pos hm] at h
    refine ⟨fun hpr => ?_, fun _ hpr2 => by simp [tok_none h2, isProp] at hpr2⟩
    rw [← get_val h1] at hpr
    cases hc : ((posAt ts (m + 1)).line != (posAt ts m).line &&
        decide ((posAt ts (m + 1)).col ≤ kc))
    · exact cond _ hc
    · cases ho : ts[m + 1]!.val <;> rw [ho] at hpr <;> simp [isProp] at hpr <;>
        simp [ho, hc, pure, Except.pure, bind, Except.bind] at h
  · have h1 : m + 1 < ts.size := by rw [htk, hp] at hn; omega
    have h2 : m + 2 < ts.size := by rw [htk, hp] at hn; omega
    simp only [List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil, hp, htk,
      Nat.add_sub_cancel] at h
    rw [get_pos h1, get_pos h2, get_pos hm] at h
    have a1 : isProp (tok ts (m + 1)) = true → ((posAt ts (m + 1)).line != (posAt ts m).line &&
        decide ((posAt ts (m + 1)).col ≤ kc)) = false := by
      intro hpr
      rw [← get_val h1] at hpr
      cases hc : ((posAt ts (m + 1)).line != (posAt ts m).line &&
          decide ((posAt ts (m + 1)).col ≤ kc))
      · rfl
      · cases ho : ts[m + 1]!.val <;> rw [ho] at hpr <;> simp [isProp] at hpr <;>
          simp [ho, hc, pure, Except.pure, bind, Except.bind] at h
    refine ⟨fun hpr => cond _ (a1 hpr), fun hpr hpr2 => ?_⟩
    have hc1 := a1 hpr
    rw [← get_val h1] at hpr
    rw [← get_val h2] at hpr2
    cases hc : ((posAt ts (m + 2)).line != (posAt ts m).line &&
        decide ((posAt ts (m + 2)).col ≤ kc))
    · exact cond _ hc
    · cases ho : ts[m + 1]!.val <;> rw [ho] at hpr <;> simp [isProp] at hpr <;>
        cases ho2 : ts[m + 2]!.val <;> rw [ho2] at hpr2 <;> simp [isProp] at hpr2 <;>
        simp [ho, ho2, hc, hc1, pure, Except.pure, bind, Except.bind] at h

lemma entryValue_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (khc : Bool) (kl kc : Nat) (val : YamlValue) (ps' : ParseState)
    (h_ok : parseBlockMappingEntryValue ps fuel khc kl kc = .ok (val, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ Q ts (.entryValue khc kl kc) ps.pos ps'.pos := by
  unfold parseBlockMappingEntryValue at h_ok
  by_cases hv : tok ts ps.pos = some .value
  · have hlt := tok_lt hv
    have hw : df ts ps.pos (ps.pos + 1) = 0 := by simp [df_one, hv, wt]
    rw [tc_hit ht hv] at h_ok
    simp only [bind, Except.bind, pure, Except.pure, ↓reduceIte] at h_ok
    split at h_ok
    · simp at h_ok
    · rename_i hloop
      have hvp : ValuePropsOk ts ps.pos kc := valueProps_loop_inv (ps := ps.advance) ht rfl hlt hloop
      have hpk1 : ps.advance.peek? = tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
      rw [hpk1, peekPos_getD (ps := ps.advance) ht] at h_ok
      have fin_empty : emptyFollower (tok ts (ps.pos + 1)) = true →
          (Except.ok (emptyNode, ps.advance) : Except ScanError _) = .ok (val, ps') →
          ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ Q ts (.entryValue khc kl kc) ps.pos ps'.pos := by
        intro he h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        refine ⟨ht, Nat.le_succ _, QE.skip hw (Nat.le_succ _) (Nat.le_refl _)
          (QE.nil fun _ => emptyNode_tg he) fun hn => .entryValue_value hv hvp ?_ hn⟩
        intro hb; cases ho : tok ts (ps.pos + 1) with
        | none => simp [ho, isBlockStart] at hb
        | some t => cases t <;> simp_all [isBlockStart, emptyFollower]
      have fin_node : KeyLineOk ts (ps.pos + 1) khc kl → parseNode ps.advance fuel = .ok (val, ps') →
          ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ Q ts (.entryValue khc kl kc) ps.pos ps'.pos := by
        intro hkl h
        have hcf := node_cf h (ts := ts) ht
        have hq := h_ih _ fuel _ _ h_fuel h ht (by
          show 4 * (ts.size - (ps.pos + 1)) + 4 ≤ fuel; omega)
        have hp0 : ps.pos + 1 ≤ ps'.pos := hcf.2
        exact ⟨hcf.1, by omega, QE.skip hw (Nat.le_succ _) hp0 hq
          fun hn => .entryValue_value hv hvp hkl hn⟩
      have kl_of : ∀ (_ : ¬ (khc && (posAt ts (ps.advance.pos)).line == kl) = true),
          KeyLineOk ts (ps.pos + 1) khc kl := by
        intro hc _ hk hl
        apply hc
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨hk, hl⟩
      split at h_ok
      · rename_i h2; exact fin_empty (by simp [h2, emptyFollower]) h_ok
      · rename_i h2; exact fin_empty (by simp [h2, emptyFollower]) h_ok
      · rename_i h2; exact fin_empty (by simp [h2, emptyFollower]) h_ok
      · split at h_ok
        · simp at h_ok
        · rename_i hc; exact fin_node (kl_of hc) h_ok
      · split at h_ok
        · simp at h_ok
        · rename_i hc; exact fin_node (kl_of hc) h_ok
      · rename_i h1 h2 h3 h4 h5
        refine fin_node (fun hb => ?_) h_ok
        cases ho : tok ts (ps.pos + 1) with
        | none => simp [ho, isBlockStart] at hb
        | some t => cases t <;> simp_all [isBlockStart]
  · rw [tc_miss ht hv] at h_ok
    simp only [bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ↓reduceIte] at h_ok
    rw [peek_tok ht, peekNext_tok ht] at h_ok
    split at h_ok
    · rename_i hk hv2
      have hlt := tok_lt hv2
      have hw : df ts ps.pos (ps.pos + 2) = 0 := by
        rw [df_succ ts (by omega : ps.pos < ps.pos + 2), df_one]; simp [hk, hv2, wt]
      rw [tc_hit ht hk, tc_hit (ps := ps.advance) ht hv2] at h_ok
      simp only [] at h_ok
      have hpk2 : ps.advance.advance.peek? = tok ts (ps.pos + 2) :=
        peek_tok (ps := ps.advance.advance) ht
      rw [hpk2] at h_ok
      have fin_empty : emptyFollower (tok ts (ps.pos + 2)) = true →
          (Except.ok (emptyNode, ps.advance.advance) : Except ScanError _) = .ok (val, ps') →
          ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ Q ts (.entryValue khc kl kc) ps.pos ps'.pos := by
        intro he h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨ht, by show ps.pos ≤ ps.pos + 2; omega, QE.skip hw (by omega) (Nat.le_refl _)
          (QE.nil fun _ => emptyNode_tg he) fun hn => .entryValue_retro hk hv2 hn⟩
      split at h_ok
      · rename_i h2; exact fin_empty (by simp [h2, emptyFollower]) h_ok
      · rename_i h2; exact fin_empty (by simp [h2, emptyFollower]) h_ok
      · rename_i h2; exact fin_empty (by simp [h2, emptyFollower]) h_ok
      · have hcf := node_cf h_ok (ts := ts) ht
        have hq := h_ih _ fuel _ _ h_fuel h_ok ht (by
          show 4 * (ts.size - (ps.pos + 2)) + 4 ≤ fuel; omega)
        have hp0 : ps.pos + 2 ≤ ps'.pos := hcf.2
        exact ⟨hcf.1, by omega, QE.skip hw (by omega) hp0 hq
          fun hn => .entryValue_retro hk hv2 hn⟩
    · rename_i hne
      simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok
      obtain ⟨-, rfl⟩ := h_ok
      exact ⟨ht, Nat.le_refl _, QE.nil fun _ => .entryValue_none hv fun h => hne h.1 h.2⟩

lemma entryValue_head {khc : Bool} {kl kc m j : Nat} (h : TG ts (.entryValue khc kl kc) m j)
    (he : endOk (tok ts j) = true) : endOk (tok ts m) = true := by
  cases h with
  | entryValue_value hv _ _ _ => simp [hv, endOk]
  | entryValue_retro hk _ _ => simp [hk, endOk]
  | entryValue_none _ _ => exact he

lemma keyEntry_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (pairIdx : Nat) (hk : tok ts ps.pos = some .key) (key val : YamlValue) (ps' : ParseState)
    (h_ok : handleBlockMappingKeyEntry ps fuel pairIdx = .ok (key, val, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos + 1 ≤ ps'.pos ∧ Q ts .keyEntry ps.pos ps'.pos := by
  unfold handleBlockMappingKeyEntry at h_ok
  simp only [bind, Except.bind] at h_ok
  have hlt := tok_lt hk
  have hw : df ts ps.pos (ps.pos + 1) = 0 := by simp [df_one, hk, wt]
  have hpk1 : ps.advance.peek? = tok ts (ps.pos + 1) := peek_tok (ps := ps.advance) ht
  rw [hpk1, peekPos_getD ht] at h_ok
  split at h_ok
  all_goals simp only [Bool.false_eq_true, ↓reduceIte] at h_ok
  · rename_i ho
    have hc : keyHasContentAt ts (ps.pos + 1) = false := by simp [keyHasContentAt, ho]
    split at h_ok
    · simp at h_ok
    · rename_i res heq
      obtain ⟨v2, ps2⟩ := res
      simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok
      obtain ⟨-, -, rfl⟩ := h_ok
      obtain ⟨t', p', q⟩ := entryValue_sh h_ih _ fuel h_fuel _ _ _ _ _ heq (ts := ts) ht (by
        show 4 * (ts.size - (ps.pos + 1)) ≤ fuel; omega)
      change ps.pos + 1 ≤ ps2.pos at p'
      change Q ts _ (ps.pos + 1) ps2.pos at q
      have he : emptyFollower (tok ts (ps.pos + 1)) = true := by
        unfold keyHasContentAt at hc
        split at hc <;> simp_all [emptyFollower]
      refine ⟨t', p', QE.skip hw (Nat.le_succ _) p' q fun hv => .keyEntry hk (emptyNode_tg he) ?_⟩
      rw [hc]; exact hv
  · rename_i ho
    have hc : keyHasContentAt ts (ps.pos + 1) = false := by simp [keyHasContentAt, ho]
    split at h_ok
    · simp at h_ok
    · rename_i res heq
      obtain ⟨v2, ps2⟩ := res
      simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok
      obtain ⟨-, -, rfl⟩ := h_ok
      obtain ⟨t', p', q⟩ := entryValue_sh h_ih _ fuel h_fuel _ _ _ _ _ heq (ts := ts) ht (by
        show 4 * (ts.size - (ps.pos + 1)) ≤ fuel; omega)
      change ps.pos + 1 ≤ ps2.pos at p'
      change Q ts _ (ps.pos + 1) ps2.pos at q
      have he : emptyFollower (tok ts (ps.pos + 1)) = true := by
        unfold keyHasContentAt at hc
        split at hc <;> simp_all [emptyFollower]
      refine ⟨t', p', QE.skip hw (Nat.le_succ _) p' q fun hv => .keyEntry hk (emptyNode_tg he) ?_⟩
      rw [hc]; exact hv
  · rename_i h1 h2
    have hc : keyHasContentAt ts (ps.pos + 1) = true := by
      cases ho : tok ts (ps.pos + 1) with
      | none => simp [keyHasContentAt, ho]
      | some t => cases t <;> simp_all [keyHasContentAt]
    split at h_ok
    · simp at h_ok
    · rename_i res1 heq1
      obtain ⟨k1, ps1⟩ := res1
      dsimp only [] at h_ok
      split at h_ok
      · simp at h_ok
      · rename_i res heq
        obtain ⟨v2, ps2⟩ := res
        simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok
        obtain ⟨-, -, rfl⟩ := h_ok
        have hcf := node_cf heq1 (ts := ts) ht
        have hq1 := h_ih _ fuel _ _ h_fuel heq1 ht (by
          show 4 * (ts.size - (ps.pos + 1)) + 4 ≤ fuel; omega)
        have hp1 : ps.pos + 1 ≤ ps1.pos := hcf.2
        obtain ⟨t', p', q⟩ := entryValue_sh h_ih _ fuel h_fuel _ _ _ _ _ heq (ts := ts) hcf.1 (by
          show 4 * (ts.size - ps1.pos) ≤ fuel; omega)
        change ps1.pos ≤ ps2.pos at p'
        change Q ts _ ps1.pos ps2.pos at q
        change Q ts .node (ps.pos + 1) ps1.pos at hq1
        refine ⟨t', by show ps.pos + 1 ≤ ps2.pos; omega,
          QE.seq hw (Nat.le_succ _) hp1 p' hq1 q (fun h2 he => entryValue_head h2 he)
            fun hn hv => .keyEntry hk hn ?_⟩
        rw [hc]; exact hv

lemma valueEntry_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat) (h_fuel : fuel ≤ n)
    (pairIdx : Nat) (hv : tok ts ps.pos = some .value) (val : YamlValue) (ps' : ParseState)
    (h_ok : handleBlockMappingValueEntry ps fuel pairIdx = .ok (val, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos + 1 ≤ ps'.pos ∧ Q ts .node (ps.pos + 1) ps'.pos := by
  unfold handleBlockMappingValueEntry at h_ok
  simp only [bind, Except.bind] at h_ok
  have hlt := tok_lt hv
  have fin_empty : emptyFollower (tok ts (ps.pos + 1)) = true →
      ∀ ps0 : ParseState, ps0.tokens = ts → ps0.pos = ps.pos + 1 → ps0 = ps' →
      ps'.tokens = ts ∧ ps.pos + 1 ≤ ps'.pos ∧ Q ts .node (ps.pos + 1) ps'.pos := by
    intro he ps0 h0 hp0 h
    subst h
    rw [hp0]
    exact ⟨h0, Nat.le_refl _, QE.nil fun _ => emptyNode_tg he⟩
  split at h_ok
  · rename_i h2
    change ps.advance.peek? = _ at h2
    rw [peek_tok (ps := ps.advance) ht, adv_pos] at h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok
    exact fin_empty (by simp [h2, emptyFollower]) ps.advance ht rfl h_ok.2
  · rename_i h2
    change ps.advance.peek? = _ at h2
    rw [peek_tok (ps := ps.advance) ht, adv_pos] at h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok
    exact fin_empty (by simp [h2, emptyFollower]) ps.advance ht rfl h_ok.2
  · rename_i h2
    change ps.advance.peek? = _ at h2
    rw [peek_tok (ps := ps.advance) ht, adv_pos] at h2
    simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok
    exact fin_empty (by simp [h2, emptyFollower]) ps.advance ht rfl h_ok.2
  · split at h_ok
    · simp at h_ok
    · rename_i res heq
      obtain ⟨v2, ps2⟩ := res
      simp only [Except.ok.injEq, Prod.mk.injEq] at h_ok
      obtain ⟨-, rfl⟩ := h_ok
      have hcf := node_cf heq (ts := ts) ht
      have hq := h_ih _ fuel _ _ h_fuel heq ht (by
        show 4 * (ts.size - (ps.pos + 1)) + 4 ≤ fuel; omega)
      exact ⟨hcf.1, hcf.2, hq⟩

lemma mapEntries_head {m j : Nat} (h : TG ts .mapEntries m j)
    (he : endOk (tok ts j) = true) : endOk (tok ts m) = true := by
  cases h with
  | mapEntries_nil _ _ => exact he
  | mapEntries_key hk _ _ => simp [hk, endOk]
  | mapEntries_value hv _ _ => simp [hv, endOk]

lemma blockMapLoop_sh (h_ih : NodeSh ts n) (ps : ParseState) (fuel : Nat)
    (pairs : Array (YamlValue × YamlValue)) (h_fuel : fuel ≤ n + 1)
    (res : Array (YamlValue × YamlValue)) (ps' : ParseState)
    (h_ok : parseBlockMappingLoop ps fuel pairs = .ok (res, ps')) (ht : ps.tokens = ts)
    (hf : 4 * (ts.size - ps.pos) + 1 ≤ fuel) :
    ps'.tokens = ts ∧ ps.pos ≤ ps'.pos ∧ Q ts .mapEntries ps.pos ps'.pos := by
  induction fuel generalizing ps pairs with
  | zero => omega
  | succ k ih =>
    unfold parseBlockMappingLoop at h_ok
    simp only [bind, Except.bind] at h_ok
    have hpk := peek_tok ht
    split at h_ok
    · rename_i hk
      rw [hpk] at hk
      have hlt := tok_lt hk
      split at h_ok
      · simp at h_ok
      · rename_i r heq
        obtain ⟨key, val, ps_e⟩ := r
        dsimp only [] at h_ok
        obtain ⟨t1, p1, q1⟩ := keyEntry_sh h_ih ps k (by omega) _ hk _ _ _ heq ht (by omega)
        obtain ⟨t2, p2, q2⟩ := ih _ _ (by omega) h_ok t1 (by omega)
        exact ⟨t2, by omega, QE.seq (df_self ts _) (Nat.le_refl _) (by omega) p2 q1 q2
          (fun h2 he => mapEntries_head h2 he) fun a b => .mapEntries_key hk a b⟩
    · rename_i hv
      rw [hpk] at hv
      have hlt := tok_lt hv
      have hw : df ts ps.pos (ps.pos + 1) = 0 := by simp [df_one, hv, wt]
      split at h_ok
      · simp at h_ok
      · rename_i r heq
        obtain ⟨val, ps_e⟩ := r
        dsimp only [] at h_ok
        obtain ⟨t1, p1, q1⟩ := valueEntry_sh h_ih ps k (by omega) _ hv _ _ heq ht (by omega)
        obtain ⟨t2, p2, q2⟩ := ih _ _ (by omega) h_ok t1 (by omega)
        exact ⟨t2, by omega, QE.seq hw (Nat.le_succ _) p1 p2 q1 q2
          (fun h2 he => mapEntries_head h2 he) fun a b => .mapEntries_value hv a b⟩
    · rename_i hnk hnv
      simp only [Except.ok.injEq] at h_ok
      obtain ⟨_, rfl⟩ := Prod.mk.inj h_ok
      refine ⟨ht, Nat.le_refl _, QE.nil fun _ => .mapEntries_nil ?_ ?_⟩
      · rw [← hpk]; exact fun h => hnk h
      · rw [← hpk]; exact fun h => hnv h

end L4YAML.Proofs.StreamShape
