module
public import L4YAML.Proofs.GrammarEquivalence.FlowNodeFollower

@[expose] public section
set_option autoImplicit true
open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.ScannerPlainScalarValid
open L4YAML.Proofs.Serialization.ParseCheckFrom
open L4YAML.Tests.Guards.ParserFloor
open L4YAML.Tests.Guards.FlowNodeEnd
open L4YAML.Tests.Guards.FlowNodeFollower

namespace L4YAML.Tests.Guards.FlowPropertyLayout

def isProp : Option YamlToken → Bool
  | some t => t.isNodeProperty
  | none => false

/-- The exact three possible layouts of the two-iteration property parser. -/
def Layout (p q : ParseState) : Prop :=
  q.tokens = p.tokens ∧
  ((q.pos = p.pos ∧ isProp p.peek? = false) ∨
   (q.pos = p.pos+1 ∧ isProp p.peek? = true ∧ isProp p.advance.peek? = false) ∨
   (q.pos = p.pos+2 ∧ isProp p.peek? = true ∧ isProp p.advance.peek? = true))

lemma Layout.zero {p : ParseState} {t : Option YamlToken}
    (h : p.peek? = t) (hn : isProp t = false) : Layout p p :=
  ⟨rfl,.inl ⟨rfl,h ▸ hn⟩⟩

lemma Layout.zero_declared {p : ParseState} {t : Option YamlToken} {a : Option String}
    (h : p.peek? = t) (hn : isProp t = false) : Layout p (p.declareAnchorOpt a) := by
  cases a <;> exact ⟨rfl,.inl ⟨rfl,h ▸ hn⟩⟩

lemma Layout.one {p : ParseState} {t u : Option YamlToken} {a : Option String}
    (ht : p.peek? = t) (hu : p.advance.peek? = u)
    (h1 : isProp t = true) (h2 : isProp u = false) :
    Layout p (p.advance.declareAnchorOpt a) := by
  cases a <;> exact ⟨rfl,.inr (.inl ⟨rfl,ht ▸ h1,hu ▸ h2⟩)⟩

lemma Layout.two {p : ParseState} {t u : Option YamlToken} {a : Option String}
    (ht : p.peek? = t) (hu : p.advance.peek? = u)
    (h1 : isProp t = true) (h2 : isProp u = true) :
    Layout p (p.advance.advance.declareAnchorOpt a) := by
  cases a <;> exact ⟨rfl,.inr (.inr ⟨rfl,ht ▸ h1,hu ▸ h2⟩)⟩

lemma properties_layout (ps : ParseState) (props : NodeProperties) (ps' : ParseState)
    (h : parseNodeProperties ps = .ok (props, ps')) : Layout ps ps' := by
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
    obtain ⟨-, rfl⟩ := h; exact Layout.zero hpk (by rfl)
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
          | exact Layout.zero_declared hpk (by rfl)
          | exact Layout.one hpk hpk2 (by rfl) (by rfl)
          | exact Layout.one hpk hpk2 (by rfl) (by rfl)
          | exact Layout.two hpk hpk2 (by rfl) (by rfl)
          | exact Layout.two hpk hpk2 (by rfl) (by rfl)
          | exact Layout.two hpk hpk2 (by rfl) (by rfl)
          | exact Layout.two hpk hpk2 (by rfl) (by rfl)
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
                | exact Layout.zero_declared hpk (by rfl)
                | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
          ·
            try simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            first
              | exact Layout.zero_declared hpk (by rfl)
              | exact Layout.one hpk hpk2 (by rfl) (by rfl)
              | exact Layout.one hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
        all_goals
          try simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          first
            | exact Layout.zero_declared hpk (by rfl)
            | exact Layout.one hpk hpk2 (by rfl) (by rfl)
            | exact Layout.one hpk hpk2 (by rfl) (by rfl)
            | exact Layout.two hpk hpk2 (by rfl) (by rfl)
            | exact Layout.two hpk hpk2 (by rfl) (by rfl)
            | exact Layout.two hpk hpk2 (by rfl) (by rfl)
            | exact Layout.two hpk hpk2 (by rfl) (by rfl)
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
              | exact Layout.zero_declared hpk (by rfl)
              | exact Layout.one hpk hpk2 (by rfl) (by rfl)
              | exact Layout.one hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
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
                    | exact Layout.zero_declared hpk (by rfl)
                    | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                    | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                    | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                    | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                    | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                    | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              ·
                try simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl⟩ := h
                first
                  | exact Layout.zero_declared hpk (by rfl)
                  | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.two hpk hpk2 (by rfl) (by rfl)
            all_goals
              try simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              first
                | exact Layout.zero_declared hpk (by rfl)
                | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
      ·
        cases hpk2 : (ps.advance).peek? with
        | none =>
          try simp only [hpk2] at h
          try simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          first
            | exact Layout.zero_declared hpk (by rfl)
            | exact Layout.one hpk hpk2 (by rfl) (by rfl)
            | exact Layout.one hpk hpk2 (by rfl) (by rfl)
            | exact Layout.two hpk hpk2 (by rfl) (by rfl)
            | exact Layout.two hpk hpk2 (by rfl) (by rfl)
            | exact Layout.two hpk hpk2 (by rfl) (by rfl)
            | exact Layout.two hpk hpk2 (by rfl) (by rfl)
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
                  | exact Layout.zero_declared hpk (by rfl)
                  | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                  | exact Layout.two hpk hpk2 (by rfl) (by rfl)
            ·
              try simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl⟩ := h
              first
                | exact Layout.zero_declared hpk (by rfl)
                | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                | exact Layout.one hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
                | exact Layout.two hpk hpk2 (by rfl) (by rfl)
          all_goals
            try simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            first
              | exact Layout.zero_declared hpk (by rfl)
              | exact Layout.one hpk hpk2 (by rfl) (by rfl)
              | exact Layout.one hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
              | exact Layout.two hpk hpk2 (by rfl) (by rfl)
    all_goals
      simp only [hpk, ParseState.declareAnchorOpt_none, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h; exact Layout.zero hpk (by rfl)



/-- Two exact scanner-layout facts needed to rule out deferred property heads:
a property cannot immediately precede an alias, and three properties cannot
be consecutive at positive flow nesting. -/
def PropertySafe (ts : FlowInterior.Toks) : Prop :=
  ∀ (p : ParseState), p.tokens = ts → 0 < flowNesting ts p.pos → isProp p.peek? = true →
    (∀ name, p.advance.peek? ≠ some (.alias name)) ∧
    (isProp p.advance.peek? = true → isProp p.advance.advance.peek? = false)

lemma peek_same {p q : ParseState} (ht : q.tokens = p.tokens) (hp : q.pos = p.pos) :
    q.peek? = p.peek? := by rw [peek_eq_tok,peek_eq_tok,ht,hp]

lemma no_deferred_after_props {ts : FlowInterior.Toks}
    (hs : PropertySafe ts) {p q : ParseState} {props : NodeProperties}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (hna : ∀ n, p.peek? ≠ some (.alias n))
    (h : parseNodeProperties p = .ok (props,q)) :
    ∀ t, q.peek? = some t → ¬ DeferredHead t := by
  obtain ⟨he,hl⟩ := properties_layout p props q h
  intro t hpk hd
  rcases hl with ⟨hp,hn⟩ | ⟨hp,hp1,hp2⟩ | ⟨hp,hp1,hp2⟩
  · rw [peek_same he hp] at hpk
    rw [hpk] at hn
    cases t <;> simp_all [DeferredHead,isProp,YamlToken.isNodeProperty]
  · have hpk' : q.peek? = p.advance.peek? := peek_same he hp
    rw [←hpk',hpk] at hp2
    have hno := (hs p ht hf hp1).1
    rw [←hpk',hpk] at hno
    cases t <;> simp_all [DeferredHead,isProp,YamlToken.isNodeProperty]
    exact hno _ hpk'.symm
  · have hpk' : q.peek? = p.advance.advance.peek? := peek_same he hp
    have hnotprop := (hs p ht hf hp1).2 hp2
    rw [←hpk',hpk] at hnotprop
    have hf' : 0 < flowNesting ts p.advance.pos := by
      cases hpv : p.peek? with
      | none => simp [isProp,hpv] at hp1
      | some u =>
        have hn : neutral u = true := by cases u <;> simp_all [neutral,isProp,YamlToken.isNodeProperty]
        have hspan := Span.advance_neutral hpv hn
        have heq := hspan.2.2.1
        rw [ht] at heq
        rwa [heq]
    have hpht : p.advance.tokens = ts := ht
    have hno := (hs p.advance hpht hf' hp2).1
    rw [←hpk',hpk] at hno
    cases t <;> simp_all [DeferredHead,isProp,YamlToken.isNodeProperty]
    exact hno _ hpk'.symm
open L4YAML.Tests.Guards.FlowInterior
open L4YAML.Tests.Guards.FlowFollowTransport

/-- Property safety is the only scanner property-layout premise still
needed to make successful node endings actual delimiters. -/
lemma node_delimiter_of_propertySafe {input : String} {ts : FlowInterior.Toks}
    (hs : scanFiltered input = .ok ts) (hps : PropertySafe ts)
    {p q : ParseState} {fuel : Nat} {val : YamlValue}
    (ht : p.tokens = ts) (hf : 0 < flowNesting ts p.pos)
    (h : parseNode p fuel = .ok (val,q)) :
    ∃ t, q.peek? = some t ∧ Delim t := by
  obtain ⟨t,hpk,hdel | hdefer⟩ := node_follower hs ht hf h
  · exact ⟨t,hpk,hdel⟩
  · exfalso
    cases fuel with
    | zero => simp [parseNode] at h
    | succ k =>
      unfold parseNode at h
      simp only [bind,Except.bind,pure,Except.pure] at h
      split at h
      · rename_i _ name hp
        split at h <;> first | contradiction | skip
        split at h <;> (
          simp only [Except.ok.injEq] at h
          obtain ⟨_,rfl⟩ := Prod.mk.inj h)
        · have hspan := Span.advance_neutral hp rfl
          obtain ⟨u,hu,hd⟩ := completed_follow hs (q := p.advance) ht (by
            have he := hspan.2.2.1; rw [ht] at he; rwa [he]) (CompletedBefore.advance hp rfl)
          change p.advance.peek? = some t at hpk
          have he := Option.some.inj (hu.symm.trans hpk)
          subst t
          cases u <;> simp_all [Delim,DeferredHead]
        · have hspan := Span.advance_neutral hp rfl
          obtain ⟨u,hu,hd⟩ := completed_follow hs (q := p.advance) ht (by
            have he := hspan.2.2.1; rw [ht] at he; rwa [he]) (CompletedBefore.advance hp rfl)
          have he := Option.some.inj (hu.symm.trans hpk)
          subst t
          cases u <;> simp_all [Delim,DeferredHead]
      · rename_i hna
        split at h
        · simp at h
        · rename_i r hr
          obtain ⟨props,pp⟩ := r
          dsimp only [] at h
          have hprops := parseNodeProperties_floor p props pp hr
          have ht' := hprops.1.trans ht
          have hf' : 0 < flowNesting ts pp.pos := by
            have he := hprops.2.2.1; rw [ht] at he; rwa [he]
          have hno := no_deferred_after_props hps ht hf hna hr
          split at h <;> first | contradiction | skip
          split at h
          · simp at h
          · rename_i cr hcr
            obtain ⟨v,pc⟩ := cr
            dsimp only [] at h
            have hc := content_end hs ht' hf' hcr
            have hspan := (parseNodeContent_floor (parseNode_floor_all k) pp k (by omega) props _ v pc hcr).1
            have htc := hspan.1.trans ht'
            have hfc : 0 < flowNesting ts pc.pos := by
              have he := hspan.2.2.1; rw [ht'] at he; rwa [he]
            simp only [Except.ok.injEq] at h
            obtain ⟨_,rfl⟩ := Prod.mk.inj h
            have hfinal := applyNodeFinalization_floor v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})
            have he : (applyNodeFinalization v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2.pos = pc.pos := by
              unfold applyNodeFinalization; dsimp only []; split <;> split <;> rfl
            change (applyNodeFinalization v pc props (p.peekPos?.getD {offset:=0,line:=0,col:=0})).2.peek? = some t at hpk
            rw [peek_same hfinal.1 he] at hpk
            rcases hc with hc | ⟨hpos,_⟩ | hb
            · obtain ⟨u,hu,hd⟩ := completed_follow hs htc hfc hc
              have he := Option.some.inj (hu.symm.trans hpk)
              subst t
              cases u <;> simp_all [Delim,DeferredHead]
            · rw [peek_same hspan.1 hpos] at hpk
              exact hno t hpk hdefer
            · obtain ⟨u,hu,ha,_⟩ := peek_allowed hs ht' hf'
              rw [hb] at hu
              have he := Option.some.inj hu
              rw [←he] at ha
              simp [FlowAlphabet.Allowed,L4YAML.Proofs.FlowReplay.plainTok,L4YAML.Proofs.FlowReplay.isBracket] at ha

end L4YAML.Tests.Guards.FlowPropertyLayout
