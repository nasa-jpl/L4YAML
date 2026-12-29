module

public import Tests.AdversarialInstantiation.KeyDoomSkeleton
public import Tests.AdversarialInstantiation.AheadRestNoColon
public meta import Tests.AdversarialInstantiation.KeyDoomSkeleton
public meta import Tests.AdversarialInstantiation.AheadRestNoColon

@[expose] public section

/-!
# The `key` side by the library's `NoColon`, a candidate: one stated piece, no proof

`AskedNoColon` is `SideKey`'s text with `NoColon` behind the step for its conclusion; the library's
`colonKey_of_noColon` assembles the side from it by build, for every input, with no scan premise.
The rows decide `NoColon` itself; which steps are asked is read on Boolean mirrors (`keydoomsweep`): a search.
By that search the candidate is REFUTED at an accepted input: `&x !t b⏎  c` parses and `NoColon` fails behind its asked step.
`KeyColonResidue` is what is left: the side cut by the reason `ColonKey` holds; `asked_of_premises` ties the rows to it.
-/

namespace Tests.AdversarialInstantiation.PKeyAsked
open L4YAML L4YAML.Scanner L4YAML.Surface Tests.AdversarialInstantiation
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- The candidate: behind every step the `key` side asks about, one of `NoColon`'s four facts. -/
def AskedNoColon (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false →
    KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c → (PropLast sc → PropOwed sc s_prep s' c) →
    (c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c) →
    NoColon s'

/-- **The assembly**: the candidate gives the `key` side by its `ColonKey` disjunct. -/
lemma sideKey_all_of_askedNoColon (h : ∀ input, AskedNoColon input) : ∀ input, SideKey input :=
  fun input sc s' s_prep c B h0 hp hcs ha h1 h2 h3 =>
    .inr (colonKey_of_noColon ((bundle_of_prefix B.2.2.1).step B.1) h0 (h input sc s' s_prep c B h0 hp hcs ha h1 h2 h3))

/-- `NoColon` behind each accepted step of a scan, the constant by `decide`. -/
def noColonAt (r : String) : List Bool := Id.run do
  let mut s := scanSeed r
  let mut out : List Bool := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) => out := out ++ [decide (NoColon t)]; s := t
    | _ => fuel := 0
  return out

-- The four separating pairs: the constant separates `:`/`::` and `? : a`/`? ::`, not `a⏎a`/`a a` nor `a`/`a `.
#guard [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::"].map noColonAt ==
  [[true], [false, true], [false], [false], [false], [false], [false, true, true], [false, false, true]]

-- The candidate's refuting row: an accepted input with `NoColon` false behind every step (no `:` is next there).
#guard (L4YAML.TokenParser.parseYaml "&x !t b\n  c").isOk && noColonAt "&x !t b\n  c" == [false, false, false]

/-- `ColonKey`'s first hypothesis false: no `:` is handed next.  Nothing to prove. -/
lemma colonKey_of_not_colon {sp : SurfPos} {s : ScannerState}
    (h : ∀ p, scanNextToken_preprocess s ≠ .ok (some (p, ':'))) : ColonKey sp s :=
  fun p _ hp _ => absurd hp (h p)

/-- `ColonKey`'s second hypothesis false: the dispatcher refuses the `:`.  Nothing to prove. -/
lemma colonKey_of_refused {sp : SurfPos} {s : ScannerState}
    (h : ∀ p s'', scanNextToken_preprocess s = .ok (some (p, ':')) → ¬ IndicatorStep p s'' ':') : ColonKey sp s :=
  fun p s'' hp hi => absurd hi (h p s'' hp)

/-- The candidate residue: behind an asked step that is no property's and leaves none of `NoColon`'s facts, a `:` the
dispatcher takes is no inherited key's (`ColonKey`'s last three disjuncts). -/
def KeyColonResidue (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false →
    KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c → (PropLast sc → PropOwed sc s_prep s' c) →
    c ≠ '&' → c ≠ '!' → ¬ NoColon s' →
    ∀ q s'', scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
      q.simpleKey.pos.offset = q.offset ∨ q.simpleKey.possible = false ∨
        ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l

/-- **The assembly**: the residue, the library's `colonKey_of_noColon`, and at a property's step its `noColon_of_owed`. -/
lemma sideKey_all_of_residue (h : ∀ input, KeyColonResidue input) : ∀ input, SideKey input :=
  fun input sc s' s_prep c B h0 hp hcs ha h1 h2 h3 => .inr <| by
    have b := (bundle_of_prefix B.2.2.1).step B.1
    by_cases hn : NoColon s'
    · exact colonKey_of_noColon b h0 hn
    by_cases hc : c = '&' ∨ c = '!'
    · exact colonKey_of_noColon b h0
        (L4YAML.Proofs.Serialization.TraceOf.ContentTransports.noColon_of_owed B.2.2.1 B.2.1 B.1 hp hcs hc h1 (h3 hc))
    · exact fun q s'' hq hi => .inr (.inr (h input sc s' s_prep c B h0 hp hcs ha h1 h2
        (fun e => hc (.inl e)) (fun e => hc (.inr e)) hn q s'' hq hi))

/-- The residue's conclusion where the mirror reads no inherited key's `:` (the three disjuncts, never a frame). -/
lemma residue_of_mirror {t q s'' : ScannerState} (h : P287.keyColonB t = false)
    (hq : scanNextToken_preprocess t = .ok (some (q, ':'))) (hi : IndicatorStep q s'' ':') :
    q.simpleKey.pos.offset = q.offset ∨ q.simpleKey.possible = false ∨
      ∃ l, q.explicitKeyLine = some l ∧ l ≠ q.line ∧ q.simpleKey.pos.line = l := by
  have he := P205.prepS_eq hq
  have hpre : P287.preB t ':' = true := by unfold P287.preB; rw [hq]; simp
  simp only [P287.keyColonB, hpre, Bool.true_and, ← he, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at h
  rcases h with ((h | h) | h) | h
  rotate_left 3
  · have h2 := hi.2
    unfold P146.ad at h
    rw [h2] at h
    cases h
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ?_)
    cases hl : q.explicitKeyLine with
    | none => rw [hl] at h; cases h
    | some l =>
      rw [hl] at h
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq, bne_eq_false_iff_eq] at h
      exact ⟨l, rfl, h.1, h.2⟩

/-- "Asked", the mirror the sweep reads: no decided refutation of `KeyOwed`, `PropOwed`, `PropRunOwed` at the step. -/
def askedB (s p t : ScannerState) (c : Char) (b : Bool) : Bool :=
  !(P278.clearB s p t c || P285.compactClearB s p t c ||
      (c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && p.simpleKeyAllowed &&
        (t.line != p.line || p.implicitValueLine == some p.line ||
          (match p.indents.back? with | some top => top.isSequence && top.column == (p.col : Int) | none => false)))) &&
    !(P278.propB s && P281.propClearB s p t c) && !((c == '&' || c == '!') && b && P287.propRunClearB s)

/-- **The tie, one direction**: the side's premises at a step of the walk give the mirror; the rows bound the constant. -/
lemma asked_of_premises {input : String} {s p t : ScannerState} {c : Char} {b : Bool} (fp : P287.FlagPath input s b)
    (h0 : s.flowLevel = 0) (hp : scanNextToken_preprocess s = .ok (some (p, c)))
    (hK : KeyOwed ⟨input.toList, 0⟩ s p t c) (hP : PropLast s → PropOwed s p t c)
    (hR : c = '&' ∨ c = '!' → PropStepClear input s → PropRunOwed s p c) : askedB s p t c b = true := by
  simp only [askedB, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.or_eq_true] at h
    rcases h with (h | h) | h
    · exact P278.clear_sound hp h hK
    · exact P285.compactClear_sound hp h hK
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, ha⟩, hl⟩ := h
      refine SavedBody.not_keyOwed ⟨c1, c2, c3, ha, ?_⟩ c4 c5 hK
      rcases hl with (hl | hl) | hl
      · exact .inl hl
      · exact .inr (.inl hl)
      · refine .inr (.inr ?_)
        cases hb : p.indents.back? with
        | none => rw [hb] at hl; cases hl
        | some top =>
          rw [hb] at hl
          simp only [Bool.and_eq_true, beq_iff_eq] at hl
          exact ⟨top, rfl, hl.1, hl.2⟩
  · refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.and_eq_true] at h
    exact P281.propClear_sound h.2 (hP (P278.prop_iff.mpr h.1))
  · refine Bool.eq_false_iff.mpr fun h => ?_
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    exact P287.propRunClear_sound hp h.2 (hR h.1.1 (P287.propStepClear_of_flag fp h.1.2 h0))

end Tests.AdversarialInstantiation.PKeyAsked
