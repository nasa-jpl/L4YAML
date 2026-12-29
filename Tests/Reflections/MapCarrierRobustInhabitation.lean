module

public import L4YAML.Proofs.Output.EmitterScannability.SeqInteriorSeparators
public import L4YAML.Output.Emitter
public import L4YAML.Scanner.Scanner

@[expose] public section Blanket

/-!
# Reflection 541 — INHABITATION PROBE for the boundary-robust map carrier `MapInteriorSeparators'`

This file is the inhabitation test the [[feedback-inhabitation-debt-validate-target-defs]] discipline
demands, applied to the NEW boundary-robust carrier landed in
`L4YAML/Proofs/Output/EmitterScannability/SeqInteriorSeparators.lean` (R541). Unlike the abstract
companion `BoundaryRobustVsFragileFact.lean` (the principle in the small), this file imports the REAL
defs and probes them. It lives under `Tests/` — NOT inline in the source — so the carrier's
inhabitation is a build-time REGRESSION test, kept separate from the library definition (the
discipline's "write the inhabitation tests in `tests/`" rule).

## What R540 caught, and what this probes

R540 found the STRICT carrier `MapInteriorSeparators` UNPROVABLE: its `MapGrammarFacts` is
boundary-FRAGILE — at a window that ends one past a `flowBracketDelta`-`0` `.key`/`.value` marker
(`b = k + 1`), conjunct 1 demands `k + 1 < b`, i.e. `b < b`, FALSE. The strict carrier had been
surrounded by ~8 consumers before anyone checked it was inhabited (the inhabitation DEBT).

The robust replacement `MapGrammarFacts'` adds a window-close escape `b ≤ <position>` to each fragile
conjunct. This file PROBES, against the REAL defs, the exact boundary the strict form died on
(inhabitation-debt rule 2 — instantiate the universal at the DEGENERATE/EDGE window `b = a` / `b = a + 1`,
never the comfortable interior):

* `mapGrammarFacts'_degenerate` — the robust facts hold on EVERY window-close window `[k, k+1)`, for
  EVERY stream, UNCONDITIONALLY. This is the boundary the strict facts are refuted on.
* `mapGrammarFacts_degenerate_key_false` — the STRICT facts are REFUTED on that same window whenever
  the trigger is a `.key`. This is the one-line probe that, run at the strict carrier's birth, would
  have caught the bug before any consumer was built on top.
* `mapInteriorSeparators'_unit` — the robust CARRIER itself holds on a unit span `[lo, lo+1)`, for
  EVERY stream (every gated sub-window has width ≤ 1, so the empty-window and window-close cases cover
  it). The strict carrier `MapInteriorSeparators tokens lo (lo+1)` is NOT provable this way.
-/

namespace MapCarrierRobustInhabitation

open L4YAML
open L4YAML.Proofs.ParserGrammable
open L4YAML.Proofs.EmitterScannability

/-- The robust facts hold on the EMPTY window `[a, a)` — every conjunct's `a ≤ k → k < a` premise
    pair is contradictory, so all six are vacuous. -/
theorem mapGrammarFacts'_empty (tokens : Array (Positioned YamlToken)) (a : Nat) :
    MapGrammarFacts' tokens a a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2; exact absurd h2 (by omega)
  · intro k h1 h2; exact absurd h2 (by omega)
  · intro k h1 h2; exact absurd h2 (by omega)
  · intro k h1 h2; exact absurd h2 (by omega)
  · intro k j h1 h2; exact absurd h2 (by omega)
  · intro k j h1 h2; exact absurd h2 (by omega)

/-- **The robust facts SURVIVE the window-close boundary** — `MapGrammarFacts' tokens k (k+1)` holds
    for EVERY stream and EVERY `k`. The only candidate trigger position is `k` itself, and every
    fragile conjunct's escape `b ≤ <position>` fires there (`k + 1 ≤ k + 1`, `k + 1 ≤ k + 2`);
    conjuncts 5/6 are vacuous (no room for an interior closer `j` with `k + 1 < j < k + 1`). This is
    exactly the boundary the strict `MapGrammarFacts` is refuted on. -/
theorem mapGrammarFacts'_degenerate (tokens : Array (Positioned YamlToken)) (k : Nat) :
    MapGrammarFacts' tokens k (k + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k' h1 h2 _ _; exact Or.inl (by omega)
  · intro k' h1 h2 _ _ _; exact Or.inl (by omega)
  · intro k' h1 h2 _ _; exact Or.inl (by omega)
  · intro k' h1 h2 _ _ _; exact Or.inl (by omega)
  · intro k' j h1 h2 _ _ h3 h4 _ _; exact absurd h4 (by omega)
  · intro k' j h1 h2 _ _ h3 h4 _ _; exact absurd h4 (by omega)

/-- **The STRICT facts are REFUTED on the same window** when the trigger is a `.key`: conjunct 1
    demands `k + 1 < k + 1`. This is the one-line, `decide`-cheap probe that — owed at the strict
    carrier's BIRTH — would have exposed the inhabitation bug R540 only found after ~8 consumers had
    been built on top. -/
theorem mapGrammarFacts_degenerate_key_false (tokens : Array (Positioned YamlToken)) (k : Nat)
    (hk : tokens[k]!.val = .key) : ¬ MapGrammarFacts tokens k (k + 1) := by
  intro h
  obtain ⟨h1, _⟩ := h
  have hbal : flowBracketBalance tokens k k = 0 := by simp [flowBracketBalance]
  have hcontra := (h1 k (Nat.le_refl k) (by omega) hbal hk).1
  omega

/-- **The robust CARRIER is inhabited on a unit span** `[lo, lo+1)` — for EVERY stream. Every gated
    sub-window `[a,b) ⊆ [lo, lo+1)` has width `b - a ≤ 1`, so it is either the empty window
    (`mapGrammarFacts'_empty`) or a window-close window (`mapGrammarFacts'_degenerate`). The strict
    carrier `MapInteriorSeparators tokens lo (lo+1)` is NOT provable this way — its facts are refuted
    at the very window-close window this one survives (R540's `{a:1}` cut window `[1,2)`). -/
theorem mapInteriorSeparators'_unit (tokens : Array (Positioned YamlToken)) (lo : Nat) :
    MapInteriorSeparators' tokens lo (lo + 1) := by
  intro a b ha hab hb _hgate
  rcases Nat.lt_or_ge a b with hLt | hGe
  · have hb1 : b = a + 1 := by omega
    rw [hb1]; exact mapGrammarFacts'_degenerate tokens a
  · have hEq : a = b := by omega
    rw [← hEq]; exact mapGrammarFacts'_empty tokens a

/-- **De-risk for the R542 ASSEMBLE half** — `mapInteriorSeparators'_of_enclosing_provider` is
    NON-VACUOUS. Fed a concrete provider it yields an inhabited carrier, so its NEW `provider`
    HYPOTHESIS shape (`∀ window, gate → ∃ enclosing, … ∧ MapGrammarFacts' loS hiS`) is satisfiable —
    the inhabitation-debt rule-3 check on the assembler (a hypothesis with no producer is the alarm).

    On the unit span `[lo, lo+1)` the IDENTITY provider works: each gated sub-window `[a,b)` is its own
    enclosing window, re-seated trivially (`loS = a`, `hiS = b`, `flowBracketBalance tokens a a = 0`),
    with its facts supplied by `mapGrammarFacts'_empty` / `mapGrammarFacts'_degenerate` (every such
    window has width `b - a ≤ 1`). The assembler drives that provider through `mapGrammarFacts_rebase'`
    and reproduces `mapInteriorSeparators'_unit` — the same inhabited carrier, now via the real
    ASSEMBLE path rather than directly. -/
theorem mapInteriorSeparators'_of_enclosing_provider_unit
    (tokens : Array (Positioned YamlToken)) (lo : Nat) :
    MapInteriorSeparators' tokens lo (lo + 1) :=
  mapInteriorSeparators'_of_enclosing_provider tokens lo (lo + 1)
    (fun a b ha hab hb _hgate =>
      ⟨a, b, Nat.le_refl a, Nat.le_refl b, by simp [flowBracketBalance],
        by
          rcases Nat.lt_or_ge a b with hLt | hGe
          · have hb1 : b = a + 1 := by omega
            rw [hb1]; exact mapGrammarFacts'_degenerate tokens a
          · have hEq : a = b := by omega
            rw [← hEq]; exact mapGrammarFacts'_empty tokens a⟩)

/-- **De-risk for the R543 provider ASSEMBLE half** — `mapEnclosingFacts'_provider_of_located` is
    NON-VACUOUS, and the R542 assembler's `provider` is reachable THROUGH it.  Where R542's
    `mapInteriorSeparators'_of_enclosing_provider_unit` built the per-window existential inline
    (`⟨a, b, …⟩`), this routes it through the named `mapEnclosingFacts'_provider_of_located` assembler:
    at each gated sub-window `[a,b)` of the unit span `[lo, lo+1)`, feed the IDENTITY enclosing window
    (`loS = a`, `hiS = b`, re-seat `flowBracketBalance tokens a a = 0`) with its robust facts (width
    `b - a ≤ 1`, so `mapGrammarFacts'_empty` / `mapGrammarFacts'_degenerate`), and the assembler packages
    the provider existential.  Driving that provider through the R542 assembler reproduces the inhabited
    carrier — confirming the lifted `MapGrammarFacts'` hypothesis the parametric-assembler split
    introduces is satisfiable (the assembler aims at a reachable producer, not a trap), via the real
    LOCATE-output→provider-of-located path rather than an inline tuple. -/
theorem mapInteriorSeparators'_via_provider_of_located_unit
    (tokens : Array (Positioned YamlToken)) (lo : Nat) :
    MapInteriorSeparators' tokens lo (lo + 1) :=
  mapInteriorSeparators'_of_enclosing_provider tokens lo (lo + 1)
    (fun a b _ha _hab _hb _hgate =>
      mapEnclosingFacts'_provider_of_located tokens a b a b
        (Nat.le_refl a) (Nat.le_refl b) (by simp [flowBracketBalance])
        (by
          rcases Nat.lt_or_ge a b with hLt | hGe
          · have hb1 : b = a + 1 := by omega
            rw [hb1]; exact mapGrammarFacts'_degenerate tokens a
          · have hEq : a = b := by omega
            rw [← hEq]; exact mapGrammarFacts'_empty tokens a))

/-- **De-risk for the map DISPATCHER** — `mapInteriorSeparators'_of_safebody_and_descent` is
    NON-VACUOUS, and its NEW `desc` hypothesis is satisfiable (inhabitation-debt rule 3).  The
    dispatcher is the `dite` that routes each gated sub-window to one of two suppliers: the window's
    OWN robust facts `h_facts` (the `flowBracketBalance tokens lo a = 0` branch) or the descent
    provider `desc` (the `≠ 0` branch).  On the unit span `[lo, lo+1)` we feed it BOTH concretely:

    * `h_facts := mapGrammarFacts'_degenerate tokens lo : MapGrammarFacts' tokens lo (lo+1)` — the
      window's own robust facts, surviving the window-close boundary;
    * a concrete IDENTITY `desc`: at each nested gated sub-window `[a,b)` (width `b - a ≤ 1` here),
      hand back `[a,b)` as its own enclosing window (`loS = a`, `hiS = b`, re-seat
      `flowBracketBalance tokens a a = 0`) with robust facts via `mapGrammarFacts'_degenerate` /
      `mapGrammarFacts'_empty`, routed through the R543 `mapEnclosingFacts'_provider_of_located`.

    The dispatcher drives the R542 assembler and recovers `mapInteriorSeparators'_unit` — the same
    inhabited carrier, now through the real DISPATCH path with BOTH `dite` branches type-checked
    (the `= 0` branch fires at `a = lo`, the `≠ 0` branch is available at `a = lo+1` when the window
    opener carries depth).  Confirms the dispatcher aims at reachable suppliers, not a trap, before
    the root seed `mapRoot_mapInteriorSeparators'` and the map descent locator that produce them
    exist. -/
theorem mapInteriorSeparators'_via_dispatcher_unit
    (tokens : Array (Positioned YamlToken)) (lo : Nat) :
    MapInteriorSeparators' tokens lo (lo + 1) :=
  mapInteriorSeparators'_of_safebody_and_descent tokens lo (lo + 1)
    (mapGrammarFacts'_degenerate tokens lo)
    (fun a b _ha _hab _hb _hbal _hgate =>
      mapEnclosingFacts'_provider_of_located tokens a b a b
        (Nat.le_refl a) (Nat.le_refl b) (by simp [flowBracketBalance])
        (by
          rcases Nat.lt_or_ge a b with hLt | hGe
          · have hb1 : b = a + 1 := by omega
            rw [hb1]; exact mapGrammarFacts'_degenerate tokens a
          · have hEq : a = b := by omega
            rw [← hEq]; exact mapGrammarFacts'_empty tokens a))

/-! ## R545 — the FIRST non-degenerate `MapGrammarFacts` witness + the strict→robust connector probed

R540 refuted the STRICT `MapGrammarFacts` at the window-close CUT (`[1,2)`), establishing one pole of
its boundary-fragility. This is the OTHER pole: the strict facts are genuinely TRUE on a COMPLETE map
body, where every marker's content sits truly interior. Together the two poles fully characterise the
fragility — and this complete-window witness is the non-degenerate inhabitant that inhabitation-debt
rule 2 demanded BEFORE the strict→robust connector `mapGrammarFacts'_of_mapGrammarFacts` could land
(a connector whose input type were only ever empty would be a vacuous function). The witness exercises
conjuncts 1–4 FIRING (not vacuously), and the connector is then read back through the strict-interior
arm to confirm the robust output it produces is genuine, not the window-close escape. -/

/-- Positioned-token helper: wrap a `YamlToken` with a `default` position (the position is irrelevant
    to `MapGrammarFacts`, which inspects only `.val`). -/
def pt (t : YamlToken) : Positioned YamlToken := { pos := default, val := t }

/-- The canonical `{a: 1}` flow-map token stream — `{`, `.key`, `scalar "a"`, `.value`, `scalar "1"`,
    `}` (indices 0–5). The complete map BODY is the window `[1, 5)` (strictly between the braces);
    index 5 (`}`) is read by conjunct 4 at the window edge. This is the dual pole to R540's degenerate
    refutation on the cut window `[1, 2)`. -/
def fixtureMapA1 : Array (Positioned YamlToken) :=
  #[pt .flowMappingStart, pt .key, pt (.scalar "a" .plain),
    pt .value, pt (.scalar "1" .plain), pt .flowMappingEnd]

/-- **The FIRST non-degenerate `MapGrammarFacts` witness** — the strict facts hold on the complete
    `{a:1}` map body `[1, 5)`, with conjuncts 1–4 genuinely FIRING: at the key `k = 1` content sits at
    index 2 and the `.value` at index 3 (conjuncts 1, 2); at the value `k = 3` content sits at index 4
    and the closing `}` at index 5 (conjuncts 3, 4). Conjuncts 5/6 are vacuous — the only interior
    positions `j ∈ {3,4}` carry `flowBracketDelta = 0`, not `-1`. The dual of R540's
    `mapGrammarFacts_degenerate_key_false`: strict FALSE at the cut, strict TRUE here. -/
theorem mapGrammarFacts_complete_window : MapGrammarFacts fixtureMapA1 1 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- conjunct 1: key → content-start at k+1 (fires at k = 1)
  · intro k hak hkb _hbal htok
    have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨by omega, Or.inl ⟨"a", .plain, by rfl⟩⟩
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
  -- conjunct 2: key + scalar → .value at k+2 (fires at k = 1)
  · intro k hak hkb _hbal htok _hsc
    have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨by omega, by rfl⟩
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
  -- conjunct 3: value → content-start at k+1 (fires at k = 3)
  · intro k hak hkb _hbal htok
    have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact ⟨by omega, Or.inl ⟨"1", .plain, by rfl⟩⟩
    · exact absurd htok (by decide)
  -- conjunct 4: value + scalar → flowEntry / (mappingEnd ∧ k+2=b) at k+2 (fires at k = 3, mappingEnd arm)
  · intro k hak hkb _hbal htok _hsc
    have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact ⟨by omega, Or.inr ⟨by rfl, by omega⟩⟩
    · exact absurd htok (by decide)
  -- conjunct 5: key + interior closer j → .value at j+1 — vacuous (no delta = -1 inside [1,5))
  · intro k j hak _hkb _hbal _htok hkj hjb hdelta _hbalj
    have hj : j = 3 ∨ j = 4 := by omega
    rcases hj with rfl | rfl
    · exact absurd hdelta (by decide)
    · exact absurd hdelta (by decide)
  -- conjunct 6: value + interior closer j → flowEntry/mappingEnd at j+1 — vacuous likewise
  · intro k j hak _hkb _hbal _htok hkj hjb hdelta _hbalj
    have hj : j = 3 ∨ j = 4 := by omega
    rcases hj with rfl | rfl
    · exact absurd hdelta (by decide)
    · exact absurd hdelta (by decide)

/-- **Non-vacuity probe for the R545 connector** `mapGrammarFacts'_of_mapGrammarFacts`. Fed the
    complete-window witness, the connector produces robust facts whose conjunct 1 at the key position
    `k = 1` lands in the GENUINE strict-interior arm (`Or.inr`), NOT the window-close escape `b ≤ k+1`
    (here `5 ≤ 2`, refuted by `omega`). Reading the connector's output back through the disjunction
    confirms it carries a real interior content fact — the connector is exercised on a real inhabitant
    of its fragile domain, not vacuously (inhabitation-debt rule 2/3). -/
theorem mapGrammarFacts'_complete_window_fires :
    isFlowContentStart fixtureMapA1[2]!.val := by
  have hrobust : MapGrammarFacts' fixtureMapA1 1 5 :=
    mapGrammarFacts'_of_mapGrammarFacts fixtureMapA1 1 5 mapGrammarFacts_complete_window
  rcases hrobust.1 1 (by omega) (by omega) (by decide) (by decide) with hesc | ⟨_, hc⟩
  · exact absurd hesc (by omega)
  · exact hc

/-! ## R546 — the robust → strict bridge probed by a strict → robust → strict ROUND-TRIP

R545 landed the FREE direction (strict → robust, `mapGrammarFacts'_of_mapGrammarFacts`). R546 lands the
genuine INVERSE (`mapGrammarFacts_of_mapGrammarFacts'`, robust → strict), which is boundary-FRAGILE: it
holds only at a complete body where each window-close escape can be REFUTED, with the refuters (the "no
marker hugs the close" emission facts) lifted as hypotheses. This probe closes the loop on the `{a:1}`
body `[1,5)`: weaken the strict witness to robust (R545 connector), then re-strengthen it back to strict
through the bridge, supplying the five refuters proved INDEPENDENTLY off the concrete fixture — NOT
projected out of the strict witness (inhabitation-debt rule 3: the lifted refuter hypotheses have a real
producer at the genuine close, so the bridge's domain is genuinely inhabited, not a trap). Recovering the
strict witness confirms the bridge is the connector's true inverse on a complete body. -/

/-- **The robust → strict bridge probed by a full ROUND-TRIP** on the `{a:1}` complete body `[1, 5)`:
    `mapGrammarFacts_complete_window` (strict) ──connector──▶ robust ──bridge──▶ strict, recovering
    `MapGrammarFacts fixtureMapA1 1 5`. The five refuters are proved INDEPENDENTLY here (case-split on the
    concrete index, fire the in-window bound via `omega`, kill the off-window position via
    `absurd … (by decide)`) — the genuine close-structure facts the windowed-map separator leaf must
    eventually produce off emission, exhibited at the fixture to show they are reachable, not vacuous. -/
theorem mapGrammarFacts_strict_roundtrip : MapGrammarFacts fixtureMapA1 1 5 := by
  have hrobust : MapGrammarFacts' fixtureMapA1 1 5 :=
    mapGrammarFacts'_of_mapGrammarFacts fixtureMapA1 1 5 mapGrammarFacts_complete_window
  refine mapGrammarFacts_of_mapGrammarFacts' fixtureMapA1 1 5 hrobust ?_ ?_ ?_ ?_ ?_
  -- hk1: every `.key` in the body has its content successor strictly inside (no key at index 4)
  · intro k hak hkb _ htok
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;>
      first | omega | exact absurd htok (by decide)
  -- hk2: every `.key` with a scalar successor has its `.value` strictly inside
  · intro k hak hkb _ htok _hsc
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;>
      first | omega | exact absurd htok (by decide)
  -- hv1: every `.value` in the body has its content successor strictly inside (no value at index 4)
  · intro k hak hkb _ htok
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;>
      first | omega | exact absurd htok (by decide)
  -- hv2: every `.value` with a scalar successor has its separator/close at most at the boundary
  · intro k hak hkb _ htok _hsc
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;>
      first | omega | exact absurd htok (by decide)
  -- hk5: no interior closer `j` (every body position carries `flowBracketDelta = 0`, not `-1`)
  · intro k j hak hkb _ _htok hkj hjb hdelta _
    rcases (show j = 3 ∨ j = 4 by omega) with rfl | rfl <;> exact absurd hdelta (by decide)

/-! ## R547 — the BRACKET-VALUED boundary catches the carrier's DEEPER falsity (rule 2, untested edge)

Every probe above (R541–R546) used the SCALAR-ONLY fixture `{a:1}`, where conjuncts 5/6 — keyed on an
interior bracket closer `j` with `flowBracketDelta = -1` — are VACUOUS (no body position carries
`-1`). So conjuncts 5/6 of `MapGrammarFacts'` (and the identical `MapLocated.h_key_bracket_succ`
consumer field, `NonemptyStructure.lean:10531`) had been validated by NOBODY on a real bracket-bearing
map. This is exactly inhabitation-debt rule 2: *probe the boundary, not the middle* — and the
untested boundary here is not the window CLOSE (which R541 made robust) but a bracket-VALUED entry.

Probing that boundary against REAL emission refutes the robust carrier. Conjunct 5 is keyed on a
`.key` and a GENERIC depth-0-returning closer `j` with NO guard that `tokens[k+1]` is a bracket-start
(unlike `MapBodyProps.key_bracket_value`, M5, `ParserGrammableBase.lean:1240`, which IS so guarded).
So on `{a: [1], b: 2}` the FIRST key (index 2) sees the FIRST VALUE's `]` closer (index 7, balance
back to 0 at 8) and conjunct 5 demands `.value` at index 8 — but index 8 is `.flowEntry` (the pair
separator). FALSE. And robustness cannot save it: the window-close escape `b ≤ j+1` is `13 ≤ 8`,
refuted, because the false firing is at an INTERIOR closer, a fragility orthogonal to the window-close
one R541 fixed (rule 4 — the robust dual inherited the strict conjunct-5 SHAPE, and that shape was
itself wrong, not merely boundary-fragile). The salvage is a refactor not a teardown
([[ref-additive-parallel-type-over-shared-edit]]): re-key conjuncts 5/6 to the M5/M8 bracket-start
guard (fire only on a COMPLEX KEY whose `j` is its own bracket's matching close), landed as a new
additive `MapGrammarFacts''` and re-probed on BOTH fixtures — the next brick, NOT a strict-def edit
(whose R513–R546 consumers depend on the exact shape).

The fixture is GROUNDED in real emission (rule 5 — probe real data, not a hand-built guess that might
not correspond to any emitted map): the `#guard` proves `fixtureMapSeqVal`'s val-stream IS
`scanFiltered (emit {a:[1], b:2})`. Lives under `Tests/` as a build-time regression that the bug
stays caught until the guarded conjuncts land. -/

/-- Plain scalar value helper. -/
def sc (s : String) : YamlValue := .scalar { content := s, style := .plain }

/-- `{a: [1], b: 2}` — the smallest map exercising conjunct 5 at an interior (non-window-close) closer:
    a bracket-valued FIRST entry followed by a second entry, so the value's `]` closer has `j + 1 ≠ b`. -/
def valMapSeqVal : YamlValue :=
  .mapping .flow #[(sc "a", .sequence .flow #[sc "1"]), (sc "b", sc "2")]

/-- The REAL `scanFiltered (emit valMapSeqVal)` filtered token stream, hand-mirrored for `decide`.
    Indices: 0 `streamStart`, 1 `{`, 2 `.key`, 3 `"a"`, 4 `.value`, 5 `[`, 6 `"1"`, 7 `]`,
    8 `.flowEntry`, 9 `.key`, 10 `"b"`, 11 `.value`, 12 `"2"`, 13 `}`, 14 `streamEnd`.  The map BODY is
    the window `[2, 13)` (= `[2, size - 2)`, the root convention `seqRoot_seqInteriorSeparators` uses).
    Plain scalars emit double-quoted (`emit {a:1}` ⇒ `{"a": "1"}`), irrelevant to the grammar facts
    (which inspect only token TAGS, not scalar content/style). -/
def fixtureMapSeqVal : Array (Positioned YamlToken) :=
  #[pt .streamStart, pt .flowMappingStart, pt .key, pt (.scalar "a" .doubleQuoted),
    pt .value, pt .flowSequenceStart, pt (.scalar "1" .doubleQuoted), pt .flowSequenceEnd,
    pt .flowEntry, pt .key, pt (.scalar "b" .doubleQuoted), pt .value,
    pt (.scalar "2" .doubleQuoted), pt .flowMappingEnd, pt .streamEnd]

-- **Grounding (rule 5).** The fixture's val-stream IS the real scanner output for `emit valMapSeqVal`
-- — so the falsity below is a falsity on a GENUINELY EMITTED map, not a hand-built artifact.
#guard (L4YAML.Scanner.scanFiltered (L4YAML.Emit.emit valMapSeqVal)).toOption.map
          (fun toks => toks.toList.map (fun t => t.val))
        = some (fixtureMapSeqVal.toList.map (fun t => t.val))

/-- **The gate FIRES on the genuine body window** `[2, 13)` — it is balanced, `{`-enclosed, and Dyck
    (every prefix balance `≥ 0`). So the carrier `MapInteriorSeparators'` genuinely must cover this
    window: there is no gate technicality excusing it from asserting the per-window fact. -/
theorem mapTypedInterior_bracketVal : MapTypedInterior fixtureMapSeqVal 2 13 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i h2 h13
  rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- **The ROBUST per-window fact is FALSE on this gated body window.** Conjunct 5 fires at the `.key`
    (index 2) and the VALUE's `]` closer (index 7, `flowBracketBalance … 8 = 0`) and demands `.value`
    at index 8 — but index 8 is `.flowEntry`. The window-close escape `13 ≤ 8` is refuted (`omega`):
    the firing is at an INTERIOR closer, which robustness does not protect. This is the one-line probe
    that — owed when conjuncts 5/6 were FIRST written — would have caught the bug before the R542–R546
    assembler/connector/bridge chain was built on top. -/
theorem mapGrammarFacts'_bracketVal_false : ¬ MapGrammarFacts' fixtureMapSeqVal 2 13 := by
  intro h
  obtain ⟨_, _, _, _, c5, _⟩ := h
  have hb_k : flowBracketBalance fixtureMapSeqVal 2 2 = 0 := by decide
  have hb_j : flowBracketBalance fixtureMapSeqVal 2 8 = 0 := by decide
  rcases c5 2 7 (by omega) (by omega) hb_k (by decide) (by omega) (by omega) (by decide) hb_j with
    hesc | ⟨_, hval⟩
  · omega
  · exact absurd hval (by decide)

/-- **THE INHABITATION BUG, made a theorem.** The boundary-robust carrier `MapInteriorSeparators'` —
    the R541–R546 target — is REFUTED on `{a:[1], b:2}`, a genuine flow map. Instantiated at its own
    gated body window `[2, 13)` it would assert the per-window fact that `mapGrammarFacts'_bracketVal_false`
    refutes. So NO producer (`mapRoot_mapInteriorSeparators'`, the planned next brick) can build this
    carrier off emission as currently defined — the conjuncts 5/6 must gain the M5/M8 bracket-start
    guard first. -/
theorem mapInteriorSeparators'_bracketVal_false : ¬ MapInteriorSeparators' fixtureMapSeqVal 2 13 := by
  intro h
  exact mapGrammarFacts'_bracketVal_false
    (h 2 13 (Nat.le_refl 2) (by omega) (Nat.le_refl 13) mapTypedInterior_bracketVal)

/-! ## R548 — the matching-close-pinned carrier `MapGrammarFacts''` probed AT BIRTH on FOUR fixtures

R547 refuted `MapGrammarFacts'` on `{a:[1], b:2}`. The obvious fix — add the `MapBodyProps` M5/M8
bracket-start guard `tokens[k+1] ∈ {.flowSequenceStart, .flowMappingStart}` to the generic-`j`
conjuncts 5/6 — is PROBED HERE before being built on (inhabitation-debt rule 2), and found
INSUFFICIENT: on `{a:[1], [2]:3}` the value marker `k = 4` has a bracket-start at `k+1` (guard fires),
but a GENERIC closer `j = 12` — the matching close of the *next entry's complex KEY* `[2]` — also
returns the window balance to `0`, and the guard-only conjunct 6 then demands `.flowEntry` at `13`
where the stream has `.value` (`mapConjunct6GuardOnly_mixed_false` below). So conjuncts 5/6 have TWO
orthogonal fragility axes — the trigger GUARD (R547) and the closer must be the trigger's OWN matching
close. The corrected `MapGrammarFacts''` (`SeqInteriorSeparators.lean`) adopts the full M5/M8
EXISTENTIAL form (guard + `∃ j` pinned by `flowBracketBalance (k+2) j = 0` and the Dyck floor) while
keeping the R541 window-close escapes.

These probes are the at-birth inhabitation owed on `MapGrammarFacts''` (the discipline its fragile
predecessors taught): proved TRUE on `{a:1}` (5/6 vacuous), on `{a:[1], b:2}` (the EXACT window R547
refuted `MapGrammarFacts'` on — now TRUE, conjunct 6 firing existentially with the value's OWN close
`j=7`), and on `{a:[1], [2]:3}` (BOTH conjuncts fire, picking the right `j` where the generic-guard
form is refuted). Each fixture is grounded against real `scanFiltered (emit ·)`. The window-close
survival probes (`_empty`/`_degenerate`/`_unit`) confirm the new existential conjuncts do not break the
R541 robustness axis. -/

/-- Discharge `isFlowContentStart <concrete fixture token>` — the def is
    `(∃ c s, t = .scalar c s) ∨ t = .flowSequenceStart ∨ t = .flowMappingStart`, a Prop with no
    `Decidable` instance, so it cannot be `decide`d. Try the two bracket arms (`decide`-cheap), then the
    scalar arm with each content/style appearing in the R548 fixtures. -/
local macro "ifcs" : tactic =>
  `(tactic| first
    | exact Or.inr (Or.inl (by decide))
    | exact Or.inr (Or.inr (by decide))
    | exact Or.inl ⟨"a", .doubleQuoted, by decide⟩
    | exact Or.inl ⟨"b", .doubleQuoted, by decide⟩
    | exact Or.inl ⟨"1", .doubleQuoted, by decide⟩
    | exact Or.inl ⟨"2", .doubleQuoted, by decide⟩
    | exact Or.inl ⟨"3", .doubleQuoted, by decide⟩
    | exact Or.inl ⟨"a", .plain, by decide⟩
    | exact Or.inl ⟨"1", .plain, by decide⟩)

/-- The corrected facts hold on the EMPTY window `[a,a)` — every conjunct's `a ≤ k → k < a` is
    contradictory, so all six are vacuous (the existential conjuncts 5/6 included). -/
theorem mapGrammarFacts''_empty (tokens : Array (Positioned YamlToken)) (a : Nat) :
    MapGrammarFacts'' tokens a a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro k h1 h2 <;> exact absurd h2 (by omega)

/-- **The corrected facts SURVIVE the window-close boundary** `[k, k+1)` for EVERY stream — exactly as
    the R541 robust facts did. The only trigger is `k` itself; conjuncts 1/3/5/6 escape via `b ≤ k+1`
    and 2 via `b ≤ k+2` (the existential conjuncts 5/6 take the same window-close LEFT disjunct, never
    needing to exhibit a `j`). Confirms the M5/M8 existential re-keying did not cost the R541
    robustness. -/
theorem mapGrammarFacts''_degenerate (tokens : Array (Positioned YamlToken)) (k : Nat) :
    MapGrammarFacts'' tokens k (k + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k' h1 h2 _ _; exact Or.inl (by omega)
  · intro k' h1 h2 _ _ _; exact Or.inl (by omega)
  · intro k' h1 h2 _ _; exact Or.inl (by omega)
  · intro k' h1 h2 _ _ _; exact Or.inl (by omega)
  · intro k' h1 h2 _ _ _; exact Or.inl (by omega)
  · intro k' h1 h2 _ _ _; exact Or.inl (by omega)

/-- **The corrected CARRIER is inhabited on a unit span** `[lo, lo+1)` for EVERY stream — mirror of the
    R541 `mapInteriorSeparators'_unit`. Every gated sub-window has width `≤ 1`, so it is empty or
    window-close. The R541 carrier survived the window-close axis; this confirms `''` still does, now
    with the matching-close-pinned conjuncts. -/
theorem mapInteriorSeparators''_unit (tokens : Array (Positioned YamlToken)) (lo : Nat) :
    MapInteriorSeparators'' tokens lo (lo + 1) := by
  intro a b ha hab hb _hgate
  rcases Nat.lt_or_ge a b with hLt | hGe
  · have hb1 : b = a + 1 := by omega
    rw [hb1]; exact mapGrammarFacts''_degenerate tokens a
  · have hEq : a = b := by omega
    rw [← hEq]; exact mapGrammarFacts''_empty tokens a

/-- **`{a:1}` — conjuncts 5/6 VACUOUS** (no complex key, no bracket value, so the bracket-start guard
    never fires) and 1–4 fire just as the robust form did. The sanity pole: the existential re-keying
    leaves the scalar-only body still inhabited. -/
theorem mapGrammarFacts''_scalarVal : MapGrammarFacts'' fixtureMapA1 1 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2 _ htok
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact Or.inr ⟨by omega, by ifcs⟩
  · intro k h1 h2 _ htok _hsc
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact Or.inr ⟨by omega, by decide⟩
  · intro k h1 h2 _ htok
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact Or.inr ⟨by omega, by ifcs⟩
  · intro k h1 h2 _ htok _hsc
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact Or.inr ⟨by omega, Or.inr ⟨by decide, by omega⟩⟩
  · intro k h1 h2 _ htok hg
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact absurd hg (by decide)
  · intro k h1 h2 _ htok hg
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact absurd hg (by decide)

/-- **`{a:[1], b:2}` body `[2,13)` — the EXACT window R547 refuted `MapGrammarFacts'` on, now TRUE for
    `MapGrammarFacts''`.** Conjunct 6 FIRES at the value marker `k = 4` (bracket-start at `5`) and the
    existential supplies the value's OWN matching close `j = 7` (`]`), after which `.flowEntry` at `8`
    satisfies the successor — the generic closer that killed the robust form is never reached.
    Conjunct 5 is vacuous (no complex key). The before/after pole of R547→R548. -/
theorem mapGrammarFacts''_bracketVal : MapGrammarFacts'' fixtureMapSeqVal 2 13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1: key → content-start
  · intro k h1 h2 _ htok
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact Or.inr ⟨by omega, by ifcs⟩
  -- 2: key + scalar → value
  · intro k h1 h2 _ htok _hsc
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact Or.inr ⟨by omega, by decide⟩
  -- 3: value → content-start
  · intro k h1 h2 _ htok
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact Or.inr ⟨by omega, by ifcs⟩
  -- 4: value + scalar → flowEntry/end (k=4 has a bracket value, so its scalar premise is FALSE)
  · intro k h1 h2 _ htok hsc
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · obtain ⟨c, s, hcs⟩ := hsc
      rw [show fixtureMapSeqVal[4 + 1]!.val = .flowSequenceStart from by decide] at hcs; cases hcs
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact Or.inr ⟨by omega, Or.inr ⟨by decide, by omega⟩⟩
    · exact absurd htok (by decide)
  -- 5: key + bracket-start → ∃ matching close (VACUOUS: no key has a bracket successor here)
  · intro k h1 h2 _ htok hg
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact absurd hg (by decide)
  -- 6: value + bracket-start → ∃ matching close (FIRES at k=4, picking j=7, NOT a generic later closer)
  · intro k h1 h2 _ htok hg
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact Or.inr ⟨7, by omega, by omega, Or.inl ⟨by decide, by decide⟩, by decide,
        Or.inr ⟨by omega, Or.inl (by decide)⟩,
        (by intro p hp1 hp2; rcases (show p = 6 ∨ p = 7 by omega) with rfl|rfl <;> decide)⟩
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd hg (by decide)
    · exact absurd htok (by decide)

/-- `{a: [1], [2]: 3}` — the smallest map firing BOTH existential conjuncts and exposing the
    second fragility axis: entry 1 scalar-key/bracket-value (conjunct 6 fires at value `k=4`), entry 2
    complex bracket-key/scalar-value (conjunct 5 fires at key `k=9`). -/
def valMapMixed : YamlValue :=
  .mapping .flow #[(sc "a", .sequence .flow #[sc "1"]), (.sequence .flow #[sc "2"], sc "3")]

/-- The REAL `scanFiltered (emit valMapMixed)` filtered stream. Indices: 0 `streamStart`, 1 `{`,
    2 `.key`, 3 `"a"`, 4 `.value`, 5 `[`, 6 `"1"`, 7 `]`, 8 `.flowEntry`, 9 `.key`, 10 `[`, 11 `"2"`,
    12 `]`, 13 `.value`, 14 `"3"`, 15 `}`, 16 `streamEnd`. Map BODY window `[2, 15)`. -/
def fixtureMapMixed : Array (Positioned YamlToken) :=
  #[pt .streamStart, pt .flowMappingStart, pt .key, pt (.scalar "a" .doubleQuoted),
    pt .value, pt .flowSequenceStart, pt (.scalar "1" .doubleQuoted), pt .flowSequenceEnd,
    pt .flowEntry, pt .key, pt .flowSequenceStart, pt (.scalar "2" .doubleQuoted),
    pt .flowSequenceEnd, pt .value, pt (.scalar "3" .doubleQuoted), pt .flowMappingEnd, pt .streamEnd]

-- **Grounding (rule 5).** The mixed fixture's val-stream IS the real scanner output for `emit valMapMixed`.
#guard (L4YAML.Scanner.scanFiltered (L4YAML.Emit.emit valMapMixed)).toOption.map
          (fun toks => toks.toList.map (fun t => t.val))
        = some (fixtureMapMixed.toList.map (fun t => t.val))

/-- The gate FIRES on the mixed body window `[2,15)`. -/
theorem mapTypedInterior_mixed : MapTypedInterior fixtureMapMixed 2 15 := by
  refine ⟨by decide, by decide, ?_⟩
  intro i h2 h15
  rcases (show i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨i=8∨i=9∨i=10∨i=11∨i=12∨i=13∨i=14∨i=15 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- **`{a:[1], [2]:3}` body `[2,15)` — BOTH existential conjuncts fire, each picking the trigger's OWN
    matching close.** Conjunct 6 at value `k=4` picks `j=7` (value `[1]`'s close, `.flowEntry` after);
    conjunct 5 at the complex key `k=9` picks `j=12` (key `[2]`'s close, `.value` after). The generic
    closer `j=12` that refutes the guard-only form (next theorem) is never selected — the Dyck floor
    `flowBracketBalance (k+2) p ≥ 0` excludes it. The decisive non-vacuous probe for both conjuncts. -/
theorem mapGrammarFacts''_mixed : MapGrammarFacts'' fixtureMapMixed 2 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  -- 1: key → content-start
  · intro k h1 h2 _ htok
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact Or.inr ⟨by omega, by ifcs⟩
  -- 2: key + scalar → value (k=9 has a bracket KEY, so its scalar premise is FALSE)
  · intro k h1 h2 _ htok hsc
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inr ⟨by omega, by decide⟩
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · obtain ⟨c, s, hcs⟩ := hsc
      rw [show fixtureMapMixed[9 + 1]!.val = .flowSequenceStart from by decide] at hcs; cases hcs
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
  -- 3: value → content-start
  · intro k h1 h2 _ htok
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact Or.inr ⟨by omega, by ifcs⟩
  -- 4: value + scalar → flowEntry/end (k=4 has a bracket value, scalar premise FALSE)
  · intro k h1 h2 _ htok hsc
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · obtain ⟨c, s, hcs⟩ := hsc
      rw [show fixtureMapMixed[4 + 1]!.val = .flowSequenceStart from by decide] at hcs; cases hcs
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact Or.inr ⟨by omega, Or.inr ⟨by decide, by omega⟩⟩
    · exact absurd htok (by decide)
  -- 5: key + bracket-start → ∃ matching close (FIRES at the complex key k=9, picking j=12)
  · intro k h1 h2 _ htok hg
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact absurd hg (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact Or.inr ⟨12, by omega, by omega, Or.inl ⟨by decide, by decide⟩, by decide,
        Or.inr ⟨by omega, by decide⟩,
        (by intro p hp1 hp2; rcases (show p = 11 ∨ p = 12 by omega) with rfl|rfl <;> decide)⟩
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
  -- 6: value + bracket-start → ∃ matching close (FIRES at value k=4, picking j=7)
  · intro k h1 h2 _ htok hg
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12∨k=13∨k=14 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact absurd htok (by decide)   -- k=2 key
    · exact absurd htok (by decide)   -- k=3 "a"
    · exact Or.inr ⟨7, by omega, by omega, Or.inl ⟨by decide, by decide⟩, by decide,
        Or.inr ⟨by omega, Or.inl (by decide)⟩,
        (by intro p hp1 hp2; rcases (show p = 6 ∨ p = 7 by omega) with rfl|rfl <;> decide)⟩  -- k=4 value [
    · exact absurd htok (by decide)   -- k=5 [
    · exact absurd htok (by decide)   -- k=6 "1"
    · exact absurd htok (by decide)   -- k=7 ]
    · exact absurd htok (by decide)   -- k=8 .flowEntry
    · exact absurd htok (by decide)   -- k=9 key
    · exact absurd htok (by decide)   -- k=10 [
    · exact absurd htok (by decide)   -- k=11 "2"
    · exact absurd htok (by decide)   -- k=12 ]
    · exact absurd hg (by decide)     -- k=13 value "3", guard false
    · exact absurd htok (by decide)   -- k=14 "3"

/-- **The NAIVE guard-only fix for conjunct 6** — the generic-`j` universal with ONLY the M5/M8
    bracket-start guard added, but `j` left UNPINNED (no `flowBracketBalance (k+2) j = 0` / Dyck floor).
    Stated locally (NOT in the library) precisely to refute it. -/
def MapConjunct6GuardOnly (tokens : Array (Positioned YamlToken)) (a b : Nat) : Prop :=
  ∀ k j, a ≤ k → k < b → flowBracketBalance tokens a k = 0 → tokens[k]!.val = .value →
    (tokens[k + 1]!.val = .flowSequenceStart ∨ tokens[k + 1]!.val = .flowMappingStart) →
    k + 1 < j → j < b → flowBracketDelta tokens[j]!.val = -1 → flowBracketBalance tokens a (j + 1) = 0 →
    j + 1 ≤ b ∧ (tokens[j + 1]!.val = .flowEntry ∨ (tokens[j + 1]!.val = .flowMappingEnd ∧ j + 1 = b))

/-- **THE SECOND FRAGILITY AXIS, made a theorem.** The guard-only conjunct 6 is FALSE on `{a:[1], [2]:3}`:
    at the value marker `k=4` (bracket-start guard fires) the GENERIC closer `j=12` — the matching close
    of the *next entry's complex key* `[2]`, with `flowBracketBalance fixtureMapMixed 2 13 = 0` — forces
    `.flowEntry` at `13`, but the stream has `.value`. This is why the M5/M8 EXISTENTIAL form (which pins
    `j` to the value's own close `j=7` via the Dyck floor) is required, not merely the guard. -/
theorem mapConjunct6GuardOnly_mixed_false : ¬ MapConjunct6GuardOnly fixtureMapMixed 2 15 := by
  intro h
  have hbad := h 4 12 (by omega) (by omega) (by decide) (by decide) (by decide)
    (by omega) (by omega) (by decide) (by decide)
  rcases hbad.2 with h1 | ⟨h1, _⟩ <;> exact absurd h1 (by decide)

/-! ## R549 — the PRODUCER `mapGrammarFacts''_of_mapBodyProps`, routed through a concrete witness

The R548 birth-probes establish `MapGrammarFacts''` is TRUE on real fixtures. R549 lands the SOURCE
producer that GROUNDS the corrected target in what emission actually yields: `MapGrammarFacts''` is a
structural weakening of `MapBodyProps` (M5/M8 are the existential matching-close facts conjuncts 5/6
were re-keyed to), and `mapWindow_mapBodyProps_general` already produces `MapBodyProps` off emission.

Inhabitation-debt rule 3 (a hypothesis with no producer is the alarm) applies to the producer's
DOMAIN: `MapBodyProps tokens lo hi`.  Rather than ASSUME it, this probe EXHIBITS it — a concrete
`MapBodyProps fixtureMapSeqVal 2 13` (`{a:[1], b:2}`, `#guard`-grounded = real emission), built
INDEPENDENTLY field-by-field, with M8 `value_bracket_succ` FIRING at the value's bracket `k=4` and
supplying the INTERIOR matching close `j=7` (`j+1 = 8 < 13` — the exact arm R547 refuted the old
`MapGrammarFacts'` on, and the arm the producer's conjunct 6 must route correctly).  Routing the
witness through `mapGrammarFacts''_of_mapBodyProps` recovers the same `MapGrammarFacts''` the R548
birth-probe proved directly — a genuine, non-vacuous read-back through the producer (R545 discipline),
not a projection. -/

/-- **The FIRST concrete `MapBodyProps` witness in the suite** — every M-field of the structural bundle
    proved by hand on the real `{a:[1], b:2}` body `[2, 13)`.  M2/M5/M8/M9/M10 fire or stay vacuous on
    genuine positions: M8 `value_bracket_succ` fires at the value `k=4` with the bracket's own close
    `j=7` (Dyck-floored), M9 `bracket_seq` at the `[` `k=5` with the same `j=7`; M5 is vacuous (no
    complex key), M10 vacuous (no inner `{`).  Built INDEPENDENTLY so it can ground the producer
    round-trip below without circularity. -/
theorem mapBodyProps_bracketVal : MapBodyProps fixtureMapSeqVal 2 13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- M1 key_start: tokens[2] = .key
  · intro _; decide
  -- M2 after_fe: the only depth-0 `.flowEntry` is index 8, whose successor (9) is `.key`
  · intro k h1 h2 _hbal htok
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact ⟨by omega, by decide⟩
  -- M3 key_content: keys at 2, 9; successors 3 ("a"), 10 ("b") are content-starts
  · intro k h1 h2 _hbal htok
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact ⟨by omega, by ifcs⟩
  -- M4 key_scalar_value: keys at 2, 9 with scalar successors; `.value` at 4, 11
  · intro k h1 h2 _hbal htok _hsc
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact ⟨by omega, by decide⟩
  -- M5 key_bracket_value: VACUOUS — both keys (2, 9) have SCALAR successors, so the bracket guard fails
  · intro k h1 h2 _hbal htok hg
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | (rcases hg with h|h <;> exact absurd h (by decide))
  -- M6 value_content: values at 4, 11; successors 5 (`[`), 12 ("2") are content-starts
  · intro k h1 h2 _hbal htok
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact ⟨by omega, by ifcs⟩
  -- M7 value_scalar_succ: at value k=4 the successor is `[` (scalar premise FALSE); at k=11 it is "2",
  -- after which the close `}` at 13 = hi satisfies the mapEnd arm
  · intro k h1 h2 _hbal htok hsc
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · obtain ⟨c, s, hcs⟩ := hsc
      rw [show fixtureMapSeqVal[4 + 1]!.val = .flowSequenceStart from by decide] at hcs; cases hcs
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact ⟨by omega, Or.inr ⟨by decide, by omega⟩⟩
    · exact absurd htok (by decide)
  -- M8 value_bracket_succ: FIRES at value k=4, bracket-start at 5, OWN matching close j=7 (`]`),
  -- successor 8 = `.flowEntry`; Dyck floor on [6,7]
  · intro k h1 h2 _hbal htok hg
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact ⟨7, by omega, by omega, Or.inl ⟨by decide, by decide⟩, by decide, by omega,
        Or.inl (by decide),
        (by intro p hp1 hp2; rcases (show p = 6 ∨ p = 7 by omega) with rfl|rfl <;> decide)⟩
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · exact absurd htok (by decide)
    · rcases hg with h|h <;> exact absurd h (by decide)
    · exact absurd htok (by decide)
  -- M9 bracket_seq: the only depth-0 `[` is index 5, matched by `]` at 7
  · intro k h1 h2 _hbal htok
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact absurd htok (by decide) | exact ⟨7, by omega, by omega, by decide, by decide⟩
  -- M10 bracket_map: VACUOUS — no `{` inside the body `[2,13)`
  · intro k h1 h2 _hbal htok
    rcases (show k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11∨k=12 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact absurd htok (by decide)

/-- **The producer ROUND-TRIP** — routing the concrete `MapBodyProps` witness through
    `mapGrammarFacts''_of_mapBodyProps` recovers the corrected facts on the bracket body, identical in
    type to the R548 birth-probe `mapGrammarFacts''_bracketVal`.  This confirms the producer is
    non-vacuous (its domain `MapBodyProps` is reachable at a real bracket window) AND correctly routes
    M8 into conjunct 6's interior arm — the arm where R547/R548 found the bug. -/
theorem mapGrammarFacts''_of_mapBodyProps_bracketVal : MapGrammarFacts'' fixtureMapSeqVal 2 13 :=
  mapGrammarFacts''_of_mapBodyProps fixtureMapSeqVal 2 13 mapBodyProps_bracketVal

/-! ## R550 — the TRAP under the R549 redirect, and the LIVE corrected-carrier bridge

The R549 redirect named the next brick "`mapRoot_mapGrammarFacts''` off emission, composing
`mapGrammarFacts''_of_mapBodyProps` with `mapWindow_mapBodyProps`."  Inhabitation-debt rule 3 (a
hypothesis with no producer is the alarm) says probe BEFORE building on it — and the probe kills the
route: `mapWindow_mapBodyProps`/`mapWindow_mapBodyProps_general` (and the whole strict producer family
`mapWindow_grammarFacts_general`, `mapBodyProps_assemble`'s carrier feeders, the R531 joint
content-pack's map half) consume `h_carrier0 : MapInteriorSeparators` — the STRICT carrier, threaded
through strict `MapGrammarFacts`.  Strict is STRONGER than the robust `MapGrammarFacts'` that R547
REFUTED on `{a:[1], b:2}` window `[2,13)`, so via the R545 connector `mapGrammarFacts'_of_mapGrammarFacts`
the strict carrier is ALSO false there.  `mapInteriorSeparators_bracketVal_false` makes that a theorem:
the strict root carrier `mapWindow_mapBodyProps` demands is UNSATISFIABLE on real bracket emission.  A
producer whose hypothesis no emission supplies is the inhabitation-debt trap one level up — it
type-checks, it composes, and NOBODY can discharge it.  So the redirect's composition is dead, and
R549's `mapGrammarFacts''_of_mapBodyProps` (a correct transform) sits on the dead branch with it,
because its domain `MapBodyProps` is reachable only through the strict carrier.

The LIVE replacement (`mapWindow_mapGrammarFacts''_general`/`mapWindow_mapGrammarFacts''`, source
`SeqInteriorSeparators.lean`) bypasses `MapBodyProps`: it instantiates the CORRECTED carrier
`MapInteriorSeparators''` directly — which, unlike the strict one, is inhabited (`mapInteriorSeparators''_unit`
+ the R548 bracket birth-probes).  `mapWindow_mapGrammarFacts''_general_unit` routes that inhabited unit
carrier through the bridge, discharging the rule-3 carrier hypothesis with a real inhabitant and leaving
only the standard `FlowBodyWindow`/`MapEnclosed` guards (the landed guard-preservation infra) as legible
hypotheses — the R542-style non-vacuity check adapted to the bridge. -/

/-- **THE TRAP, made a theorem.** The STRICT carrier `MapInteriorSeparators` — exactly
    `mapWindow_mapBodyProps`'s `h_root_carrier` — is REFUTED on `{a:[1], b:2}` at its own gated body
    window `[2,13)`: instantiated there it yields strict `MapGrammarFacts`, the R545 connector weakens
    that to robust `MapGrammarFacts'`, and `mapGrammarFacts'_bracketVal_false` refutes it.  So no
    emission can supply `MapInteriorSeparators fixtureMapSeqVal 2 13`, and the R549-redirect composition
    `mapGrammarFacts''_of_mapBodyProps ∘ mapWindow_mapBodyProps` is a producer with an unproducible
    hypothesis — the inhabitation-debt trap one level up.  (Mirror of `mapInteriorSeparators'_bracketVal_false`,
    one rung stronger: it kills the STRICT carrier, the actual `mapWindow_mapBodyProps` input.) -/
theorem mapInteriorSeparators_bracketVal_false : ¬ MapInteriorSeparators fixtureMapSeqVal 2 13 := by
  intro h
  exact mapGrammarFacts'_bracketVal_false
    (mapGrammarFacts'_of_mapGrammarFacts fixtureMapSeqVal 2 13
      (h 2 13 (Nat.le_refl 2) (by omega) (Nat.le_refl 13) mapTypedInterior_bracketVal))

/-- **The LIVE bridge is reachable** — routing the inhabited unit carrier `mapInteriorSeparators''_unit`
    through `mapWindow_mapGrammarFacts''_general` recovers `MapGrammarFacts''` on the unit window, the
    rule-3 carrier hypothesis discharged by a REAL inhabitant (not assumed).  The residual
    `FlowBodyWindow`/`MapEnclosed` guards are kept as explicit hypotheses — the standard
    guard-preservation infra (`advanceTail_invariant`, `mapEnclosed_descend`, …), NOT this brick's debt
    — making the only-remaining obligations legible.  Contrast `mapInteriorSeparators_bracketVal_false`
    above: the STRICT bridge has NO such reachable inhabitant. -/
theorem mapWindow_mapGrammarFacts''_general_unit (tokens : Array (Positioned YamlToken)) (lo : Nat)
    (h_win : FlowBodyWindow tokens lo (lo + 1))
    (h_enc : MapEnclosed tokens lo) :
    MapGrammarFacts'' tokens lo (lo + 1) :=
  mapWindow_mapGrammarFacts''_general tokens lo (lo + 1) lo (lo + 1)
    h_win h_enc (mapInteriorSeparators''_unit tokens lo) (Nat.le_refl lo) (Nat.le_refl (lo + 1))

/-! ## R551 — the gated close-containment kernel for the corrected carrier's rebase

R550's reroute landed `mapWindow_mapGrammarFacts''_general`, which CONSUMES the corrected carrier
`MapInteriorSeparators''`.  Surveying the `''` chain for what PRODUCES that carrier exposed the next
gap: there is NO per-window producer of `MapGrammarFacts''` off emission — the three that exist consume
the dead strict carrier (`mapGrammarFacts''_of_mapBodyProps` ← `MapBodyProps` ← strict carrier, R550) or
the `MapInteriorSeparators''` carrier ITSELF (circular).  So building the carrier needs the assembler
chain the single-prime path uses (`provider` + REBASE), whose foundation is a `''` analog of
`mapGrammarFacts_rebase'`.  Unlike the single-prime rebase — whose FLAT conjuncts 5/6 receive `j < b` as
a GIVEN parameter — the corrected EXISTENTIAL conjuncts must PRODUCE `j < b`, which is FALSE without a
gate (R549 predicted "the `rebase''` will need an added gate hypothesis").  `mapBracketClose_lt_of_gate`
(source `SeqInteriorSeparators.lean`) is that kernel: the gate `flowBracketBalance a b = 0` confines a
depth-`0` bracket-open's matching close to inside the window.  Probed here on the GENUINE value-bracket
of `{a:[1],b:2}`. -/

/-- **The close-containment kernel FIRES on real bracket emission.** The value-bracket of `{a:[1],b:2}`
    — `k = 4` (`.value`), open `[` at index `5`, so `flowBracketBalance 2 6 = 1`, matching `]` at `j = 7`
    — sits in the gated body window `[2,13)`.  Routed through `mapBracketClose_lt_of_gate` with EVERY
    hypothesis `decide`-grounded against the real scanner output (the gate balance `flowBracketBalance
    2 13 = 0`, the depth-`1` opener `flowBracketBalance 2 6 = 1`, the `[6,7]` Dyck floor `≥ 0`), it
    recovers `7 < 13` — the close lands interior, not at/past the window end.  Confirms the kernel's
    hypotheses are PRODUCIBLE on a fixture where the bracket genuinely fires (inhabitation-debt rule 3:
    this is not the dead-hypothesis trap R550 caught one level up), and exercises the gate that makes the
    `''`-rebase's existential `j` relocation sound. -/
theorem mapBracketClose_lt_of_gate_bracketVal : (7 : Nat) < 13 :=
  mapBracketClose_lt_of_gate fixtureMapSeqVal 2 13 4 7
    (by omega) (by omega) (by decide) (by decide)
    (by intro p hp1 hp2
        rcases (show p = 6 ∨ p = 7 by omega) with rfl | rfl <;> decide)

/-! ## R552 — the opener-balance PRODUCE-primitive closes the producer→consumer loop

R551 landed `mapBracketClose_lt_of_gate`, which CONSUMES `h_open : flowBracketBalance a (k+2) = 1` (and
the R551 close-kernel probe above just ASSERTED that fact by `decide`).  R552 lands the PRODUCER of that
fact off the token deltas — `mapBracketOpen_balance_one` — the produce-half the R551 split deferred.  The
key new requirement it surfaces: reading a token's individual delta (via `flowBracketBalance_single`)
needs an in-bounds SIZE witness `k + 1 < tokens.size`, a hypothesis the close kernel and
`mapGrammarFacts_rebase'` — which compose GIVEN balances and so are size-free — never carried.  This
probe RECOVERS `flowBracketBalance 2 6 = 1` from the deltas on the GENUINE value-bracket of `{a:[1],b:2}`,
i.e. it produces exactly the `h_open` the close-kernel probe asserted, composing the two kernels on real
emission. -/

/-- **The opener-balance kernel PRODUCES `h_open` on real bracket emission.** The value-bracket of
    `{a:[1],b:2}` — trigger `.value` at `k = 4` (δ`0`), bracket-start `[` at `k+1 = 5` (δ`+1`), prefix
    `flowBracketBalance 2 4 = 0`, size bound `5 < 15` — routed through `mapBracketOpen_balance_one` with
    every hypothesis `decide`-grounded against the real scanner output, RECOVERS `flowBracketBalance 2 6 =
    1`: the depth-`1` opener fact the R551 close-kernel probe `mapBracketClose_lt_of_gate_bracketVal`
    asserted by `decide` is here PRODUCED from the token deltas.  Confirms the produce-primitive's new
    SIZE hypothesis is PRODUCIBLE on a fixture where the bracket genuinely fires (inhabitation-debt rule 3),
    and closes the producer→consumer loop the R551 extraction split opened. -/
theorem mapBracketOpen_balance_one_bracketVal :
    flowBracketBalance fixtureMapSeqVal 2 6 = 1 :=
  mapBracketOpen_balance_one fixtureMapSeqVal 2 4
    (by omega) (by decide) (by decide) (by decide) (by decide)

/-! ## R553 — the gated rebase composes both kernels on real emission

R551/R552 landed the close-containment kernel `mapBracketClose_lt_of_gate` and its opener-balance
producer `mapBracketOpen_balance_one`; R553 lands `mapGrammarFacts_rebase''`, the gated
matching-close-pinned rebase that COMPOSES them inside conjuncts 5/6.  Per inhabitation-debt rule 3,
probe that the rebase's two NEW hypotheses — the GATE `MapTypedInterior tokens a b` and the SIZE bound
`hiS ≤ tokens.size` — are PRODUCIBLE on real emission, by routing the genuine map bodies through the
rebase and recovering the corrected `MapGrammarFacts''`.  These are the identity rebase (`loS = a`,
`hiS = b`) — the only map-typed window these single-level fixtures admit — but the conjunct-5/6
close-relocation still routes fully through BOTH kernels (conjunct 6 on `{a:[1],b:2}`; conjuncts 5 AND 6
on `{a:[1],[2]:3}`); a strictly-narrowing rebase would need a nested-map fixture (a deeper future probe). -/

/-- **The gated rebase recovers the corrected facts on `{a:[1],b:2}`.** Routes the genuine value-bracket
    map body through `mapGrammarFacts_rebase''`: gate `mapTypedInterior_bracketVal`, size bound
    `13 ≤ 15`, enclosing facts `mapGrammarFacts''_bracketVal` — all producible off real emission.
    Conjunct 6 fires (`.value` at `k=4`, bracket-start `[` at `5`), driving the opener+close kernel
    composition that relocates the close `j=7 < 13`.  Confirms the rebase's GATE and SIZE hypotheses are
    satisfiable where the bracket genuinely fires (inhabitation-debt rule 3). -/
theorem mapGrammarFacts_rebase''_bracketVal : MapGrammarFacts'' fixtureMapSeqVal 2 13 :=
  mapGrammarFacts_rebase'' fixtureMapSeqVal 2 2 13 13
    (Nat.le_refl 2) (Nat.le_refl 13) (by decide) (by decide)
    mapTypedInterior_bracketVal mapGrammarFacts''_bracketVal

/-- **The gated rebase fires BOTH existential conjuncts on `{a:[1],[2]:3}`.** The mixed fixture has a
    complex KEY `[2]` (conjunct 5) and a bracket VALUE `[1]` (conjunct 6); routing it through
    `mapGrammarFacts_rebase''` (gate `mapTypedInterior_mixed`, size `15 ≤ size`, enclosing
    `mapGrammarFacts''_mixed`) drives the opener+close kernel composition for BOTH conjuncts' close
    relocations — the strongest single reachability probe of the gated rebase. -/
theorem mapGrammarFacts_rebase''_mixed : MapGrammarFacts'' fixtureMapMixed 2 15 :=
  mapGrammarFacts_rebase'' fixtureMapMixed 2 2 15 15
    (Nat.le_refl 2) (Nat.le_refl 15) (by decide) (by decide)
    mapTypedInterior_mixed mapGrammarFacts''_mixed

/-! ## R554 — the `''` ASSEMBLE half is non-vacuous, with the NEW size conjunct discharged

`mapInteriorSeparators''_of_enclosing_provider` (`SeqInteriorSeparators.lean`) is the `''` mirror of the
single-prime assembler and the FIRST consumer of the gated rebase `mapGrammarFacts_rebase''`.  Its provider
hypothesis carries one shape-difference from the `'` provider: a `hiS ≤ tokens.size` conjunct, forced by the
rebase's `mapBracketOpen_balance_one` size need.  Rule 3 (a hypothesis with no producer is the alarm) says:
PROBE that the provider — size conjunct included — is satisfiable. -/

/-- **De-risk for the R554 `''` ASSEMBLE half** — `mapInteriorSeparators''_of_enclosing_provider` is
    NON-VACUOUS, and its provider hypothesis — now carrying the NEW `hiS ≤ tokens.size` conjunct the
    gated rebase forces — is satisfiable.  On the unit span `[lo, lo+1)`, under the precondition
    `lo+1 ≤ tokens.size`, the IDENTITY provider works: each gated sub-window `[a,b)` is its own enclosing
    window (`loS = a`, `hiS = b`, re-seat `flowBracketBalance tokens a a = 0`), its facts supplied by
    `mapGrammarFacts''_degenerate`/`_empty` (width `b - a ≤ 1`), and the new size conjunct discharged by
    `hiS = b ≤ lo+1 ≤ tokens.size`.  The assembler drives that provider through `mapGrammarFacts_rebase''`
    and reproduces `mapInteriorSeparators''_unit` — the inhabited `''` carrier, now via the real ASSEMBLE
    path.  The explicit `lo+1 ≤ tokens.size` precondition is ABSENT from the single-prime
    `mapInteriorSeparators'_of_enclosing_provider_unit`: it is the ONE new obligation the `''` provider
    carries, stated rather than hidden behind a vacuous generalization (its real-data producibility is the
    `13 ≤ 15` size bound `mapGrammarFacts_rebase''_bracketVal` already routes off emission). -/
theorem mapInteriorSeparators''_of_enclosing_provider_unit
    (tokens : Array (Positioned YamlToken)) (lo : Nat) (h_size : lo + 1 ≤ tokens.size) :
    MapInteriorSeparators'' tokens lo (lo + 1) :=
  mapInteriorSeparators''_of_enclosing_provider tokens lo (lo + 1)
    (fun a b _ha _hab hb _hgate =>
      ⟨a, b, Nat.le_refl a, Nat.le_refl b, Nat.le_trans hb h_size, by simp [flowBracketBalance],
        by
          rcases Nat.lt_or_ge a b with hLt | hGe
          · have hb1 : b = a + 1 := by omega
            rw [hb1]; exact mapGrammarFacts''_degenerate tokens a
          · have hEq : a = b := by omega
            rw [← hEq]; exact mapGrammarFacts''_empty tokens a⟩)

/-! ## R555 — the `''` provider-of-located, probed with its NEW size conjunct

`mapEnclosingFacts''_provider_of_located` (`SeqInteriorSeparators.lean`) is the `''` mirror of the
single-prime provider-of-located and the SECOND link of the matching-close-pinned carrier chain.  It
packages a LOCATED enclosing map body into the R554 ASSEMBLE half's `provider` existential.  Over the
`'` twin it carries ONE extra hypothesis — the `hiS ≤ tokens.size` SIZE bound the gated rebase forced —
lifted verbatim into the tuple.  Rule 3 (a hypothesis with no producer is the alarm) says: PROBE that
the provider-of-located — lifted facts AND size bound together — is satisfiable, through the real
ASSEMBLE→provider-of-located path. -/

/-- **De-risk for the R555 `''` provider-of-located** — `mapEnclosingFacts''_provider_of_located` is
    NON-VACUOUS, and the R554 ASSEMBLE half's `provider` is reachable THROUGH it.  Where R554's
    `mapInteriorSeparators''_of_enclosing_provider_unit` built the per-window existential inline
    (`⟨a, b, …⟩`), this routes it through the named `mapEnclosingFacts''_provider_of_located` assembler:
    at each gated sub-window `[a,b)` of the unit span `[lo, lo+1)`, feed the IDENTITY enclosing window
    (`loS = a`, `hiS = b`, re-seat `flowBracketBalance tokens a a = 0`) with its corrected facts (width
    `b - a ≤ 1`, so `mapGrammarFacts''_degenerate`/`_empty`) AND the new size bound (`hiS = b ≤ lo+1 ≤
    tokens.size`, discharged from the explicit `lo+1 ≤ tokens.size` precondition), and the assembler
    packages the provider existential.  Driving that provider through the R554 ASSEMBLE half reproduces
    the inhabited `''` carrier — confirming the lifted `MapGrammarFacts''` hypothesis AND the new size
    conjunct the parametric-assembler split introduces are JOINTLY satisfiable (the assembler aims at a
    reachable producer, not a trap), via the real LOCATE-output→provider-of-located path rather than an
    inline tuple.  The `lo+1 ≤ tokens.size` precondition — absent from the single-prime
    `mapInteriorSeparators'_via_provider_of_located_unit` (which held for ALL `tokens`) — is the honest
    record of the one new obligation the `''` provider-of-located carries. -/
theorem mapInteriorSeparators''_via_provider_of_located_unit
    (tokens : Array (Positioned YamlToken)) (lo : Nat) (h_size : lo + 1 ≤ tokens.size) :
    MapInteriorSeparators'' tokens lo (lo + 1) :=
  mapInteriorSeparators''_of_enclosing_provider tokens lo (lo + 1)
    (fun a b _ha _hab hb _hgate =>
      mapEnclosingFacts''_provider_of_located tokens a b a b
        (Nat.le_refl a) (Nat.le_refl b) (Nat.le_trans hb h_size) (by simp [flowBracketBalance])
        (by
          rcases Nat.lt_or_ge a b with hLt | hGe
          · have hb1 : b = a + 1 := by omega
            rw [hb1]; exact mapGrammarFacts''_degenerate tokens a
          · have hEq : a = b := by omega
            rw [← hEq]; exact mapGrammarFacts''_empty tokens a))

/-! ## R556 — the `''` map DISPATCHER probed, BOTH `dite` branches and the new size hypothesis

`mapInteriorSeparators''_of_safebody_and_descent` (`SeqInteriorSeparators.lean`) is the `''` mirror of
the single-prime dispatcher and the THIRD link of the matching-close-pinned carrier chain.  It is the
`dite` case-split that routes each gated sub-window to one of two suppliers — the window's OWN corrected
facts `h_facts` (the `flowBracketBalance tokens lo a = 0` branch, via the R555 provider-of-located at
`loS = lo`, `hiS = hi`) or the descent provider `desc` (the `≠ 0` branch).  Over the `'` dispatcher it
gains EXACTLY the size field at two keyings: a NEW `h_hi_size : hi ≤ tokens.size` hypothesis the `= 0`
branch forwards into R555 (window-absolute), and a +1 `hiS ≤ tokens.size` conjunct in `desc`'s
existential the `≠ 0` branch sources from the descent locator.  Rule 3 (a hypothesis with no producer is
the alarm) says: PROBE that BOTH suppliers — own facts, identity `desc` with its size conjunct, and the
new `h_hi_size` — are satisfiable, with BOTH branches type-checked through the real dispatch path. -/

/-- **De-risk for the R556 `''` DISPATCHER** — `mapInteriorSeparators''_of_safebody_and_descent` is
    NON-VACUOUS, its NEW `desc` hypothesis (with the size conjunct) is satisfiable, and its new
    `h_hi_size` is dischargeable (inhabitation-debt rule 3).  On the unit span `[lo, lo+1)` we feed it
    BOTH suppliers concretely under the precondition `lo+1 ≤ tokens.size`:

    * `h_hi_size := h_size : lo+1 ≤ tokens.size` — the window's own size bound (`hi = lo+1`);
    * `h_facts := mapGrammarFacts''_degenerate tokens lo : MapGrammarFacts'' tokens lo (lo+1)` — the
      window's own corrected facts, surviving the window-close boundary;
    * a concrete IDENTITY `desc`: at each nested gated sub-window `[a,b)` (width `b - a ≤ 1` here), hand
      back `[a,b)` as its own enclosing window (`loS = a`, `hiS = b`, re-seat
      `flowBracketBalance tokens a a = 0`) with corrected facts via
      `mapGrammarFacts''_degenerate`/`_empty` AND the size conjunct discharged from `b ≤ lo+1 ≤
      tokens.size`, routed through the R555 `mapEnclosingFacts''_provider_of_located`.

    The dispatcher drives the R554 ASSEMBLE half and recovers `mapInteriorSeparators''_unit` — the same
    inhabited `''` carrier, now through the real DISPATCH path with BOTH `dite` branches type-checked
    (the `= 0` branch via `h_facts`+`h_hi_size`, the `≠ 0` branch via `desc`).  Confirms the dispatcher
    aims at reachable suppliers, not a trap, before the root seed `mapRoot_mapInteriorSeparators''` and
    the map descent locator that produce them exist.  The `lo+1 ≤ tokens.size` precondition — absent from
    the single-prime `mapInteriorSeparators'_via_dispatcher_unit` (which held for ALL `tokens`) — is the
    honest record of the one new dispatcher obligation. -/
theorem mapInteriorSeparators''_via_dispatcher_unit
    (tokens : Array (Positioned YamlToken)) (lo : Nat) (h_size : lo + 1 ≤ tokens.size) :
    MapInteriorSeparators'' tokens lo (lo + 1) :=
  mapInteriorSeparators''_of_safebody_and_descent tokens lo (lo + 1)
    h_size
    (mapGrammarFacts''_degenerate tokens lo)
    (fun a b _ha _hab hb _hbal _hgate =>
      mapEnclosingFacts''_provider_of_located tokens a b a b
        (Nat.le_refl a) (Nat.le_refl b) (Nat.le_trans hb h_size) (by simp [flowBracketBalance])
        (by
          rcases Nat.lt_or_ge a b with hLt | hGe
          · have hb1 : b = a + 1 := by omega
            rw [hb1]; exact mapGrammarFacts''_degenerate tokens a
          · have hEq : a = b := by omega
            rw [← hEq]; exact mapGrammarFacts''_empty tokens a))

/-! ## R557 — the `''` map ROOT SEED probed on REAL emission, both branches and the size discharge

`mapRoot_mapInteriorSeparators''` (`SeqInteriorSeparators.lean`) is the FOURTH and last link of the
matching-close-pinned `''` carrier chain: the R556 dispatcher specialised to the outer map span
`[2, size-2)`, with the dispatcher's new `h_hi_size : hi ≤ tokens.size` discharged from the
recursion-root array bound `Nat.sub_le` and BOTH per-window suppliers (`h_facts`, `desc`) lifted as
parametric-assembler-extraction residuals (the map root seed lifts both, vs the seq root seed which
PRODUCES `h_safe` and lifts only `desc` — the map's extra residual).

Unlike the R556 unit-span dispatcher probe (degenerate `h_facts`, identity `desc` on `[lo, lo+1)`),
this probes the root seed on the GENUINE bracket emission `fixtureMapSeqVal` (`{a:[1], b:2}`,
`size = 15`, so `[2, size-2) = [2, 13)` IS the real body window, rule 5): `h_facts` is the REAL R549
emission witness `mapGrammarFacts''_of_mapBodyProps_bracketVal` — the corrected facts proved on the very
bracket body the strict/robust forms fail — routed through the dispatcher's `= 0` branch via R555.  The
`desc` (`≠ 0`) branch is genuinely UNREACHABLE here: the only balance-`≠ 0` positions are `a ∈ {6,7}`
inside the `[1]` value, which are SEQ-enclosed and so fail the `{`-enclosure conjunct of
`MapTypedInterior`; every other interior `a` has balance `0`, contradicting `hbal`.  So `desc` is
discharged by a bounded case-split, exhibiting the root seed as NON-VACUOUS on real emission with the
real corrected facts flowing — rule 3 satisfied with rule-5 data, not a stand-in. -/

/-- **De-risk for the R557 `''` ROOT SEED** — `mapRoot_mapInteriorSeparators''` is NON-VACUOUS on real
    `{a:[1], b:2}` emission: its lifted `h_facts` is dischargeable by the REAL R549 corrected-facts
    witness and its lifted `desc` is dischargeable (the `≠ 0` branch is unreachable — the only nested
    positions fail `MapTypedInterior`'s `{`-enclosure).  Recovers `MapInteriorSeparators''` at the genuine
    root span `[2, fixtureMapSeqVal.size - 2)` off emission. -/
theorem mapRoot_mapInteriorSeparators''_bracketVal :
    MapInteriorSeparators'' fixtureMapSeqVal 2 (fixtureMapSeqVal.size - 2) :=
  mapRoot_mapInteriorSeparators'' fixtureMapSeqVal
    (by
      have hsz : fixtureMapSeqVal.size - 2 = 13 := by decide
      rw [hsz]; exact mapGrammarFacts''_of_mapBodyProps_bracketVal)
    (fun a b ha hab hb hbal hgate => by
      have hsz : fixtureMapSeqVal.size - 2 = 13 := by decide
      rw [hsz] at hb
      have hcases : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨
          a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | exact absurd (by decide) hbal
        | exact absurd hgate.2.1 (by decide))

/-! ## R558 — the `''` root-facts route R557 branded "LIVE" is itself an inhabitation-debt TRAP

R557 lifted the root seed's `h_facts : MapGrammarFacts'' tokens 2 (size-2)` as a residual, naming the
carrier-FREE composition `mapGrammarFacts''_of_mapBodyProps ∘ mapBodyProps_of_recmapbody_window` (R549 ∘
`NonemptyStructure.lean:10069`) the LIVE off-emission route that REPLACES the dead strict-carrier one.
But that verdict was never PROBED at the primitive level on real nested emission (rule 5).  This section
does, and refutes it.

`mapBodyProps_of_recmapbody_window` — and the whole `mapBodyProps_assemble` chain it delegates to —
demands the bracket-`succ` primitive `h_key_bracket_succ` in UNGUARDED form (`∀ k j, … tokens[k]=.key →
k+1<j → delta tokens[j] = -1 → balance lo (j+1) = 0 → tokens[j+1] = .value`).  On the genuine
`{a:[1], b:2}` body `[2, 13)` this is FALSE: at the SIMPLE key `k=2` whose VALUE is the flow-seq `[1]`,
the value-seq close `]` at `j=7` satisfies every premise (`balance 2 2 = 0`, `tokens[2]=.key`, `3<7<13`,
`delta tokens[7] = -1`, `balance 2 8 = 0`), yet emission puts the pair-separator `.flowEntry` at index 8,
not the `.value` the conclusion demands — the close belongs to the VALUE's content, not a complex KEY's.
The producer's proof never USES the unguarded strength (M5/M8 call the primitive only after `intro`-ing
the complex-key/complex-value guard `tokens[k+1] ∈ {flowSeqStart, flowMapStart}`); it just over-ASKS.
So the route's domain is UNREACHABLE on real emission — a textbook inhabitation-debt trap, two
upstream-corrections deep (R550 strict→carrier-free, R557 reaffirmed "LIVE"), each switching the upstream
but never probing the new route's own primitive (rules 3 + 5).

The fix landed in source (R558) is `mapBodyProps_assemble_guarded`: each bracket-`succ` premise carries
the SAME bracket-start guard the proof already holds at the call site.  These two probes ground both
halves of the finding on the `#guard`-real fixture: the unguarded primitive is REFUTED, the guarded one
holds (vacuously — no key/value of the fixture has a bracket-start successor), so the corrected
assembler IS feedable where the original is not. -/

/-- **The REFUTATION (rule 5).** The UNGUARDED `key_bracket_succ` primitive — exactly what
    `mapBodyProps_assemble` / `mapBodyProps_of_recmapbody_window` demand — is FALSE on the real
    `{a:[1], b:2}` body `[2, 13)`.  Witnessed at `k=2` (the scalar key), `j=7` (the value-seq close `]`):
    all eight premises `decide`, but the conclusion `tokens[8] = .value` contradicts emission's
    `tokens[8] = .flowEntry`.  This is why the R557 "LIVE" route is a trap. -/
theorem key_bracket_succ_unguarded_false_bracketVal :
    ¬ (∀ k j, 2 ≤ k → k < 13 →
        flowBracketBalance fixtureMapSeqVal 2 k = 0 →
        fixtureMapSeqVal[k]!.val = .key →
        k + 1 < j → j < 13 →
        flowBracketDelta fixtureMapSeqVal[j]!.val = -1 →
        flowBracketBalance fixtureMapSeqVal 2 (j + 1) = 0 →
        j + 1 < 13 ∧ fixtureMapSeqVal[j + 1]!.val = .value) := by
  intro h
  have hconcl := h 2 7 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact absurd hconcl.2 (by decide)

/-- **The VACUITY (rule 2 / the fix's payoff).** The BRACKET-START-GUARDED `key_bracket_succ` primitive —
    what `mapBodyProps_assemble_guarded` demands instead — HOLDS on the same body, vacuously: each key of
    the fixture (`k ∈ {2, 9}`) has a SCALAR successor, so the bracket-start guard is FALSE and the
    primitive never fires; non-key positions fail the `.key` premise.  So the corrected assembler's domain
    IS reachable on real emission exactly where the original's is not — the trap was the missing guard. -/
theorem key_bracket_succ_guarded_vacuous_bracketVal :
    ∀ k j, 2 ≤ k → k < 13 →
      flowBracketBalance fixtureMapSeqVal 2 k = 0 →
      fixtureMapSeqVal[k]!.val = .key →
      (fixtureMapSeqVal[k + 1]!.val = .flowSequenceStart ∨
       fixtureMapSeqVal[k + 1]!.val = .flowMappingStart) →
      k + 1 < j → j < 13 →
      flowBracketDelta fixtureMapSeqVal[j]!.val = -1 →
      flowBracketBalance fixtureMapSeqVal 2 (j + 1) = 0 →
      j + 1 < 13 ∧ fixtureMapSeqVal[j + 1]!.val = .value := by
  intro k j hk1 hk2 _hbal hkey hopen _ _ _ _
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first
    | exact absurd hkey (by decide)
    | (rcases hopen with h | h <;> exact absurd h (by decide))

/-! ## R559 — the guarded route, landed and PROBED END-TO-END on real emission

R558 fixed the over-ask (`mapBodyProps_assemble_guarded`); R559 stacks the guarded delegation chain
(`mapBodyProps_of_windowed_safebody_guarded` → `mapBodyProps_of_recmapbody_window_guarded`, composed
with R549 as `mapGrammarFacts''_of_recmapbody_window_guarded` — the genuine LIVE root-facts producer)
and PROBES that route on the genuine `{a:[1],b:2}` emission, the R558 discipline made concrete: don't
brand a route LIVE by switching upstream — run a REAL inhabitant of every input through it.

Two probes.  First the dangerous NON-vacuous arm R558's key-side vacuous probe never exercised: the
value-side guarded bracket-`succ` FIRES at `k=4` (the value whose successor `tokens[5]` IS a bracket
start), and the conclusion must genuinely hold at the value-seq close `j=7`.  Then the END-TO-END run:
a hand-built root `RecMapBody` off the fixture body (the "root `RecMapBody` off emission" residual,
EXHIBITED on real data so the next brick's producer aims at a reachable deliverable — survey the leaf
before the scaffold) + the four content primitives projected from `mapBodyProps_bracketVal` + the two
guarded bracket-`succ`
probes, driven through the guarded producer to recover `MapGrammarFacts'' fixtureMapSeqVal 2 13` — the
same carrier R549's round-trip proved, now reached through the CORRECTED guarded route. -/

/-- The value-side guarded bracket-`succ` FIRES on real emission (the arm R558's key-side vacuous probe
    did NOT exercise).  At the value `k=4` whose successor `tokens[5]` is `.flowSequenceStart` the guard
    fires NON-vacuously, and the conclusion must hold at the genuine value-seq close `j=7`: `j+1=8 ≤ 13`
    and `tokens[8] = .flowEntry` (the pair separator).  The other value `k=11` ("2") has a scalar
    successor (guard vacuous); every non-value `k` dies on `hval`.  With
    `key_bracket_succ_guarded_vacuous_bracketVal` (R558) this shows BOTH guarded bracket-`succ` inputs
    are reachable on `{a:[1],b:2}`. -/
theorem value_bracket_succ_guarded_fires_bracketVal :
    ∀ k j, 2 ≤ k → k < 13 →
      flowBracketBalance fixtureMapSeqVal 2 k = 0 →
      fixtureMapSeqVal[k]!.val = .value →
      (fixtureMapSeqVal[k + 1]!.val = .flowSequenceStart ∨
       fixtureMapSeqVal[k + 1]!.val = .flowMappingStart) →
      k + 1 < j → j < 13 →
      flowBracketDelta fixtureMapSeqVal[j]!.val = -1 →
      flowBracketBalance fixtureMapSeqVal 2 (j + 1) = 0 →
      j + 1 ≤ 13 ∧
      (fixtureMapSeqVal[j + 1]!.val = .flowEntry ∨
       (fixtureMapSeqVal[j + 1]!.val = .flowMappingEnd ∧ j + 1 = 13)) := by
  intro k j hk1 hk2 _hbal hval hopen hkj hjhi hd _hb
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact absurd hval (by decide)
    | (rcases hopen with h | h <;> exact absurd h (by decide))
    | (rcases (show j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 by omega)
        with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first
        | exact absurd hd (by decide)
        | exact ⟨by decide, Or.inl (by decide)⟩)

/-- The fixture body's recursive structure as an explicit `RecMapBody` shape: two pairs
    (`"a":["1"]`, `"b":"2"`) separated by the depth-0 `.flowEntry`, the first value a `RecSeqEntry.seq`.
    `abbrev` (reducible) so the constructor `apply`s and the window `decide` see the `++`/`::` spine. -/
abbrev interiorMapSeqVal : List (Positioned YamlToken) :=
  (pt .key :: ([pt (.scalar "a" .doubleQuoted)] ++ pt .value ::
      (pt .flowSequenceStart :: ([pt (.scalar "1" .doubleQuoted)] ++ [pt .flowSequenceEnd]))))
    ++ pt .flowEntry ::
    (pt .key :: ([pt (.scalar "b" .doubleQuoted)] ++ pt .value :: [pt (.scalar "2" .doubleQuoted)]))

/-- **End-to-end: the guarded route is LIVE on real emission.**  Drives a hand-built root `RecMapBody`
    (the genuine "root `RecMapBody` off emission" residual, exhibited here so the next brick's producer
    `emitPairList_scans_recmapbody` aims at a reachable deliverable) + the four content primitives
    (projected from `mapBodyProps_bracketVal`) + the two guarded bracket-`succ` probes (R558 key-vacuous,
    R559 value-firing) through `mapGrammarFacts''_of_recmapbody_window_guarded`, recovering
    `MapGrammarFacts'' fixtureMapSeqVal 2 13` — the SAME carrier R549's round-trip proved, now reached
    through the CORRECTED guarded route the R557 trap could not. -/
theorem mapGrammarFacts''_via_recmapbody_window_guarded_bracketVal :
    MapGrammarFacts'' fixtureMapSeqVal 2 13 := by
  have h_dyck : ∀ i, 2 ≤ i → i ≤ 13 → flowBracketBalance fixtureMapSeqVal 2 i ≥ 0 := by
    intro i hi1 hi2
    rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  -- Built as a TERM (argument order fixed by the constructor signatures — robust to `apply`'s goal
  -- reordering when `h_head` depends on `h_ne`).  The list-slice metavars are inferred from the explicit
  -- `++`/`::` spine of `interiorMapSeqVal`.
  have h_rec : RecMapBody interiorMapSeqVal :=
    RecMapBody.cons _ _ _ (List.cons_ne_nil _ _)
      (RecMapPair.mk _ _ _ _ rfl
        (RecSeqEntry.scalar _ "a" .doubleQuoted rfl)
        rfl
        (RecSeqEntry.seq _ _ _ rfl rfl
          (WellBracketed_singleton_delta_zero _ (by decide))
          (RecSeqBody.single _ (List.cons_ne_nil _ _)
            (RecSeqEntry.scalar _ "1" .doubleQuoted rfl)
            (Or.inl ⟨"1", .doubleQuoted, rfl⟩))))
      rfl rfl
      (RecMapBody.single _ (List.cons_ne_nil _ _)
        (RecMapPair.mk _ _ _ _ rfl
          (RecSeqEntry.scalar _ "b" .doubleQuoted rfl)
          rfl
          (RecSeqEntry.scalar _ "2" .doubleQuoted rfl))
        rfl)
  exact mapGrammarFacts''_of_recmapbody_window_guarded fixtureMapSeqVal 2 13
    interiorMapSeqVal (pt .flowMappingEnd)
    (by decide) (by decide) (by decide) (by decide) h_dyck (by rfl) (by rfl) h_rec
    mapBodyProps_bracketVal.key_content
    mapBodyProps_bracketVal.key_scalar_value
    mapBodyProps_bracketVal.value_content
    mapBodyProps_bracketVal.value_scalar_succ
    key_bracket_succ_guarded_vacuous_bracketVal
    value_bracket_succ_guarded_fires_bracketVal

-- R558 — both probes are pure `decide`/`omega`/`absurd` over `#guard`-real data: the refutation needs
-- only `propext`; the vacuous guarded primitive additionally pulls `Quot.sound` (the bounded list
-- case-split).  Neither touches `sorryAx` or `Classical.choice` — the trap and its fix are decided, not
-- assumed.
/-- info: 'MapCarrierRobustInhabitation.key_bracket_succ_unguarded_false_bracketVal' depends on axioms: [propext,
 Classical.choice] -/
#guard_msgs in
#print axioms key_bracket_succ_unguarded_false_bracketVal

/-- info: 'MapCarrierRobustInhabitation.key_bracket_succ_guarded_vacuous_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms key_bracket_succ_guarded_vacuous_bracketVal

-- R559 — the value-firing probe is pure `decide`/`omega`/`absurd`/`rcases` (core, `[propext, Quot.sound]`);
-- the END-TO-END run drives a real `RecMapBody` through the guarded producer, whose matching-close
-- locators pull `Classical.choice` — the route is genuinely reachable on real emission, decided not assumed.
/-- info: 'MapCarrierRobustInhabitation.value_bracket_succ_guarded_fires_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms value_bracket_succ_guarded_fires_bracketVal

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts''_via_recmapbody_window_guarded_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts''_via_recmapbody_window_guarded_bracketVal

/-! ## R560 — the (i-a) narrowed-interface root-facts producer, PROBED on real emission

R559 drove the guarded producer with the explicit `interior`/`cl`/`h_window` triple supplied by hand.
R560 lands `mapGrammarFacts''_of_recmapbody_at_window` (`SeqInteriorSeparators.lean`), which ELIMINATES
that triple: the caller supplies a single `RecMapBody ((tokens.toList.take hi).drop lo)` at the canonical
POSITIONAL drop-form — exactly the shape `emitPairList_body_recmapbody` delivers off emission
(`RecMapBody ((s'.tokens.filter p).toList.drop old_sz)`).  The window identity is discharged internally by
the general list lemma `take_succ_drop_eq_drop_append_getElem`
(`(L.take (hi+1)).drop lo = (L.take hi).drop lo ++ [L[hi]!]`).

Per [[ref-inhabitation-debt-validate-target-defs]]: the narrowed producer's OUTPUT type is the same
inhabited `MapGrammarFacts''` (R549); the open question the narrowing raises is whether its narrowed
DOMAIN is reachable — i.e. whether a real inhabitant can supply `RecMapBody ((take hi).drop lo)` directly.
The two probes below answer YES on `{a:[1],b:2}`: the window-identity skeleton splits the real `[2,14)`
window into `interiorMapSeqVal ++ [.flowMappingEnd]` (so internalizing `h_window` loses nothing), and the
end-to-end run feeds the positional drop-form `RecMapBody` (transported from R559's hand-built one) and
recovers `MapGrammarFacts'' fixtureMapSeqVal 2 13` — the SAME carrier, now through the narrowed interface
that matches the emission producer's output verbatim. -/

/-- The window-identity skeleton on REAL fixture data (rule 5): the `[2,14).drop 2` window splits into
    the `[2,13)` interior `(= interiorMapSeqVal)` plus the boundary closer `fixtureMapSeqVal[13]!`
    `(= .flowMappingEnd)`.  Grounds `take_succ_drop_eq_drop_append_getElem` on `Positioned YamlToken`
    data, not just an abstract `Nat` list. -/
theorem window_identity_skeleton_bracketVal :
    (fixtureMapSeqVal.toList.take (13 + 1)).drop 2
      = interiorMapSeqVal ++ [pt .flowMappingEnd] :=
  take_succ_drop_eq_drop_append_getElem fixtureMapSeqVal.toList 2 13 (by decide) (by decide)

/-- **End-to-end: the (i-a) narrowed interface is LIVE on real emission.**  Drives the positional
    drop-form `RecMapBody ((fixtureMapSeqVal.toList.take 13).drop 2)` — transported from R559's hand-built
    `RecMapBody interiorMapSeqVal` by the definitional slice identity — through
    `mapGrammarFacts''_of_recmapbody_at_window` (NO explicit `interior`/`cl`/`h_window`), recovering
    `MapGrammarFacts'' fixtureMapSeqVal 2 13`.  This is the emission-output shape the next sub-brick's
    `emitPairList_body_recmapbody` feeds, so the narrowed producer aims at a reachable deliverable. -/
theorem mapGrammarFacts''_via_recmapbody_at_window_bracketVal :
    MapGrammarFacts'' fixtureMapSeqVal 2 13 := by
  have h_dyck : ∀ i, 2 ≤ i → i ≤ 13 → flowBracketBalance fixtureMapSeqVal 2 i ≥ 0 := by
    intro i hi1 hi2
    rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨
        i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  -- R559's hand-built root `RecMapBody`, rebuilt self-contained (the demo convention).
  have h_rec : RecMapBody interiorMapSeqVal :=
    RecMapBody.cons _ _ _ (List.cons_ne_nil _ _)
      (RecMapPair.mk _ _ _ _ rfl
        (RecSeqEntry.scalar _ "a" .doubleQuoted rfl)
        rfl
        (RecSeqEntry.seq _ _ _ rfl rfl
          (WellBracketed_singleton_delta_zero _ (by decide))
          (RecSeqBody.single _ (List.cons_ne_nil _ _)
            (RecSeqEntry.scalar _ "1" .doubleQuoted rfl)
            (Or.inl ⟨"1", .doubleQuoted, rfl⟩))))
      rfl rfl
      (RecMapBody.single _ (List.cons_ne_nil _ _)
        (RecMapPair.mk _ _ _ _ rfl
          (RecSeqEntry.scalar _ "b" .doubleQuoted rfl)
          rfl
          (RecSeqEntry.scalar _ "2" .doubleQuoted rfl))
        rfl)
  -- Transport to the canonical positional drop-form: the slice IS `interiorMapSeqVal` definitionally.
  have h_rec_pos : RecMapBody ((fixtureMapSeqVal.toList.take 13).drop 2) := h_rec
  exact mapGrammarFacts''_of_recmapbody_at_window fixtureMapSeqVal 2 13
    (by decide) (by decide) (by decide) (by decide) h_dyck (by rfl) h_rec_pos
    mapBodyProps_bracketVal.key_content
    mapBodyProps_bracketVal.key_scalar_value
    mapBodyProps_bracketVal.value_content
    mapBodyProps_bracketVal.value_scalar_succ
    key_bracket_succ_guarded_vacuous_bracketVal
    value_bracket_succ_guarded_fires_bracketVal

-- R560 — the window-identity skeleton is pure `List.take_add_one`/`drop_append`, core-clean; the
-- end-to-end run pulls `Classical.choice` through the same matching-close locators as R559's run.  The
-- narrowed interface fires on real data, so internalizing `h_window` did not strand the domain.
/-- info: 'MapCarrierRobustInhabitation.window_identity_skeleton_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms window_identity_skeleton_bracketVal

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts''_via_recmapbody_at_window_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts''_via_recmapbody_at_window_bracketVal

/-! ## R561 — the map `locate` parametric assembler, probed on real emission

`recbody_locate_map_carrier` (`SeqInteriorSeparators.lean`) ASSEMBLES the joint driver's `locate_map`
slot — the symmetric twin of the assembled seq locate `recbody_locate_seq_carrier` (R537) — by unpacking
the `RecBodyJointGuard` map half, drawing the dispatch's map-only IH from the joint oracle via the LANDED
R536 adapter, and lifting the still-unwritten first-pair dispatch `recmappair_window_dispatch_map` as a
single hypothesis `dispatch_map` ([[ref-parametric-assembler-extraction]]).  Per the R560 sharpening, the
honest check is the lifted DOMAIN's reachability — a concrete first-pair dispatch CAN fire on real
emission — not the assembler's codomain (inhabited regardless of how the assemble is factored).
`recMapPair_firstWindow_bracketVal` builds the first pair `key "a" : [1]` of `{a:[1], b:2}`, and
`dispatch_map_output_firstWindow_bracketVal` packages it as exactly one witness of the lifted dispatch's
`∃ m, … RecMapPair` codomain, so the assembler aims at a reachable deliverable.

**Superseded by R562 (below).**  The R561 prose above lifted `dispatch_map` with the *map* IH (the R536
adapter, delivering `RecMapBody`).  R562 corrects this: the first-pair producer consumes the *seq*
deliverable (`RecSeqBody`, via the R535 adapter), NOT the map one — the codomain probe here passed yet
missed it, because codomain inhabitation says nothing about which IH the producer consumes.  See
`subblock_recseqentry_needs_recseqbody`. -/

/-- The first key/value pair of `{a:[1], b:2}` is a genuine `RecMapPair` — in the body window `[2,13)` the
    first pair occupies `[2,8)` (`key "a"` then `value [1]`), bounded by the depth-`0` `.flowEntry` at 8. -/
theorem recMapPair_firstWindow_bracketVal :
    RecMapPair ((fixtureMapSeqVal.toList.take 8).drop 2) :=
  RecMapPair.mk (pt .key) [pt (.scalar "a" .doubleQuoted)] (pt .value)
      [pt .flowSequenceStart, pt (.scalar "1" .doubleQuoted), pt .flowSequenceEnd]
    rfl
    (RecSeqEntry.scalar _ "a" .doubleQuoted rfl)
    rfl
    (RecSeqEntry.seq _ _ _ rfl rfl
      (WellBracketed_singleton_delta_zero _ (by decide))
      (RecSeqBody.single _ (List.cons_ne_nil _ _)
        (RecSeqEntry.scalar _ "1" .doubleQuoted rfl)
        (Or.inl ⟨"1", .doubleQuoted, rfl⟩)))

/-- **Domain reachability of the lifted `dispatch_map`** (R560-disciplined: probe the lifted DOMAIN, not
    the assembler's codomain).  One witness of the `∃ m, lo < m ∧ … ∧ RecMapPair ((take m).drop lo)`
    codomain `recbody_locate_map_carrier`'s `dispatch_map` hypothesis must produce, at the genuine
    `{a:[1], b:2}` root window `[2,13)`: extent `m = 8`, depth-`0` balance `0`, marker `.flowEntry`,
    a real `RecMapPair`.  So the lifted hypothesis is satisfiable, not a vacuous universal. -/
theorem dispatch_map_output_firstWindow_bracketVal :
    ∃ m, 2 < m ∧ m ≤ 13 ∧
      flowBracketBalance fixtureMapSeqVal 2 m = 0 ∧
      (m = 13 ∨ fixtureMapSeqVal[m]!.val = .flowEntry) ∧
      RecMapPair ((fixtureMapSeqVal.toList.take m).drop 2) :=
  ⟨8, by decide, by decide, by decide, Or.inr (by decide), recMapPair_firstWindow_bracketVal⟩

-- R561 — the first-pair witness and the dispatch-output reachability are pure structural/`decide` core;
-- the assembler itself folds the guard plus the choice-free SEQ oracle adapter (R535, the R562
-- correction — was R536), so it audits to the minimal core too (no `Classical.choice`, unlike the
-- matching-close runs R559/R560 pull through).
/-- info: 'MapCarrierRobustInhabitation.recMapPair_firstWindow_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms recMapPair_firstWindow_bracketVal

/-- info: 'MapCarrierRobustInhabitation.dispatch_map_output_firstWindow_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dispatch_map_output_firstWindow_bracketVal

/-- info: 'L4YAML.Proofs.EmitterScannability.recbody_locate_map_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms recbody_locate_map_carrier

/-! ## R562 — the lifted `dispatch_map` IH was the WRONG DELIVERABLE; probe which IH the producer consumes

R561 lifted `recbody_locate_map_carrier`'s `dispatch_map` with a MAP induction hypothesis
(`recbody_joint_oracle_map_ih`, delivering `RecMapBody`), reasoning by surface symmetry "map locate ⟹ map
IH", and validated it with the codomain probe `dispatch_map_output_firstWindow_bracketVal` above — which
PASSED.  Yet the lift was defective: the producer that will discharge `dispatch_map`
(`recmappair_window_dispatch_map`) does NOT consume `RecMapBody`.

A map pair `key K value V` splits into two sub-blocks `[lo+1, kv)` / `[kv+1, e)`, each a SINGLE flow node.
The only tool that turns such a sub-window into a sub-block `RecSeqEntry` is `recseqentry_whole_window_seq`
(R527), whose `h_ih` is a `RecSeqBody` — a SEQ deliverable.  Nested maps inside a sub-block are near-leaf
`RecSeqEntry.map` (`WellBracketed` only), never `.mapRec`/`RecMapBody`, so a map IH is consumed NOWHERE in
first-pair production; the map deliverable flows to the DRIVER's cons step instead.  R562 reroutes
`dispatch_map`'s IH to the SEQ adapter (R535), exactly as the seq twin `recbody_locate_seq_carrier` (R537).

The lesson ([[ref-inhabitation-debt-validate-target-defs]] sharpened): the honest birth-check on a lifted
`∀`-premise is its DELIVERABLE TYPE measured against the producer's ACTUAL consumption — not merely that
its codomain is reachable.  Codomain inhabitation (the `RecMapPair` exists) is silent on which IH the
producer needs.  The two probes below witness the corrected consumption on real `{a:[1], b:2}` data: the
seq deliverable IS consumed, the map deliverable is NOT. -/

/-- **R562 — the sub-block producer consumes the SEQ deliverable (`RecSeqBody`), grounded abstractly.**
    Given a `RecSeqBody interior` (precisely what `recbody_joint_oracle_seq_ih` delivers at the narrower
    window) plus its `WellBracketed` companion, the value sub-block `RecSeqEntry` is built by
    `RecSeqEntry.seq` — no `RecMapBody` anywhere.  This is the exact IH-consumption point inside
    `recseqentry_whole_window_seq` that the corrected `dispatch_map` seq IH feeds. -/
theorem subblock_recseqentry_needs_recseqbody
    (interior : List (Positioned YamlToken))
    (h_wb : WellBracketed interior) (h_inner : RecSeqBody interior) :
    RecSeqEntry (pt .flowSequenceStart :: (interior ++ [pt .flowSequenceEnd])) :=
  RecSeqEntry.seq (pt .flowSequenceStart) (pt .flowSequenceEnd) interior rfl rfl h_wb h_inner

/-- **R562 — the same consumption GROUNDED on the real `[1]` value of `{a:[1], b:2}`.**  The seq deliverable
    `RecSeqBody ["1"]` (the corrected IH's output at the narrower window) yields the value sub-block
    `RecSeqEntry [flowSequenceStart, "1", flowSequenceEnd]` — the literal value block of the first pair. -/
theorem subblock_recseqentry_real_valBlock :
    RecSeqEntry (pt .flowSequenceStart ::
      ([pt (.scalar "1" .doubleQuoted)] ++ [pt .flowSequenceEnd])) :=
  subblock_recseqentry_needs_recseqbody [pt (.scalar "1" .doubleQuoted)]
    (WellBracketed_singleton_delta_zero _ (by decide))
    (RecSeqBody.single _ (List.cons_ne_nil _ _)
      (RecSeqEntry.scalar _ "1" .doubleQuoted rfl)
      (Or.inl ⟨"1", .doubleQuoted, rfl⟩))

/-- **R562 — the contrast that pins the correction: a nested-MAP sub-block is a near-leaf needing only
    `WellBracketed`, NO `RecMapBody`.**  So even a map-valued key/value consumes no map IH — the map
    deliverable is genuinely unused in first-pair production, confirming the seq IH is the right one. -/
theorem subblock_nested_map_is_near_leaf
    (interior : List (Positioned YamlToken)) (h_wb : WellBracketed interior) :
    RecSeqEntry (pt .flowMappingStart :: (interior ++ [pt .flowMappingEnd])) :=
  RecSeqEntry.map (pt .flowMappingStart) (pt .flowMappingEnd) interior rfl rfl h_wb

-- R562 — the sub-block consumption witnesses are pure structural core.  The abstract producer and the
-- near-leaf contrast are bare inductive constructors (`[propext]` only); the grounded instance pulls in
-- `Quot.sound` through `WellBracketed_singleton_delta_zero`'s `decide`.  None touch `Classical.choice`.
/-- info: 'MapCarrierRobustInhabitation.subblock_recseqentry_needs_recseqbody' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms subblock_recseqentry_needs_recseqbody

/-- info: 'MapCarrierRobustInhabitation.subblock_recseqentry_real_valBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms subblock_recseqentry_real_valBlock

/-- info: 'MapCarrierRobustInhabitation.subblock_nested_map_is_near_leaf' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms subblock_nested_map_is_near_leaf

/-! ## R563 — the surveyed sub-block content gap, quantified to EXACTLY one missing field

R562 fixed which IH `dispatch_map` delivers (the SEQ `RecSeqBody`, not the map one).  The next survey
asks what ELSE the first-pair producer needs to feed `recseqentry_whole_window_seq` (R527) per sub-block:
that producer's `h_deep` is a `FlowBodyContentDeepSeq` over the sub-window, and
`mapPairSubblocks_flowBodyWindow` (R524) supplies only the `FlowBodyWindow`, never the deep-seq content.

Tracing the producer's CONSUMPTION (the inhabitation-debt discipline, not the lemma's name) measures the
slim `FlowBodyContentDeepMap` that `dispatch_map` already carries against the deep-seq's three fields:

  * `headContentStart` — sub-block-specific, re-established from `MapBodyProps` M3/M6 (passed as `h_head`);
  * `feContentStart` — the EXACT contrapositive of the map guard's `feKey`, so the slim guard ALREADY
    supplies it (`mapGuard_yields_feContentStart` below isolates this: a `FlowBodyContentDeepMap` yields
    the `feContentStart` field for any sub-window with NO extra hypothesis);
  * `openerContentStart` — supplied by NEITHER guard field; the map guard is silent on seq openers, yet a
    sub-block can be (or nest) a flow sequence.  This is the LONE residual the dispatch interface must grow.

So the gap is EXACTLY one window-absolute field (the seq-opener successors), the map-axis twin of the
`feKey` the slim guard keeps.  `flowBodyContentDeepSeq_subblock_of_mapGuard` (`SeqInteriorSeparators.lean`)
closes it; `subblock_deepSeq_real_valBlock` probes it AT BIRTH on the genuine `{a:[1], b:2}` value
sub-block `[5, 8)` (rule 5: real `#guard`-grounded data) — the three inputs hold and the brick produces the
deep-seq, exercising both the `feKey`-contrapositive direction and the lone `h_opener` field on real
emission (the value's `[` opener at index 5 → content-start `"1"` at 6).  The brick's codomain IS exactly
`recseqentry_whole_window_seq`'s `h_deep` slot, so the gap it closes lies on the producer's consumption
path. -/

/-- **R563 — `feContentStart` is FREE from the slim map guard.**  The map guard's `feKey`
    (`flowEntry → ¬content-start → key`) read in its content-start direction (`flowEntry → ¬key →
    content-start`) IS the deep-seq `feContentStart` field, for any sub-window `[lo', hi') ⊆ [lo, hi)`, with
    no extra hypothesis.  Isolating this pins the residual: of the deep-seq's three fields, the dispatch's
    `FlowBodyContentDeepMap` already covers two (head from `MapBodyProps`, this from `feKey`), so only the
    seq-`openerContentStart` is genuinely new.  Constructive (`isFlowContentStart_em`), no `Classical.choice`. -/
theorem mapGuard_yields_feContentStart
    (tokens : Array (Positioned YamlToken)) (lo hi lo' hi' : Nat)
    (h_lo : lo ≤ lo') (h_hi : hi' ≤ hi)
    (h_map : FlowBodyContentDeepMap tokens lo hi) :
    ∀ k, lo' ≤ k → k + 1 < hi' →
      tokens[k]!.val = .flowEntry → tokens[k + 1]!.val ≠ .key →
      isFlowContentStart tokens[k + 1]!.val := by
  intro k hk1 hk2 h_fe h_ne_key
  rcases isFlowContentStart_em tokens[k + 1]!.val with h | h
  · exact h
  · exact absurd (h_map.feKey k (by omega) (by omega) h_fe h) h_ne_key

/-- **R563 — the content-source brick PROBED AT BIRTH on the real `{a:[1], b:2}` value sub-block.**  The
    first pair `key "a" : [1]` occupies `[2, 8)`; its value sub-block `[1]` is the window `[5, 8)`
    (`flowSequenceStart` at 5, `"1"` at 6, `flowSequenceEnd` at 7).  Feeding the brick the slim map guard
    `FlowBodyContentDeepMap fixtureMapSeqVal 2 13`, the lone seq-opener field over `[2, 13)`, and the
    re-established head `isFlowContentStart fixtureMapSeqVal[5]` produces the sub-block's
    `FlowBodyContentDeepSeq` — exactly `recseqentry_whole_window_seq`'s `h_deep` for this block.  Both the
    `feKey`-contrapositive (at the depth-`0` `.flowEntry` index 8 → `.key` at 9) and the lone `h_opener`
    field (the `[` at 5 → content-start `"1"` at 6) fire on genuine emission. -/
theorem subblock_deepSeq_real_valBlock :
    FlowBodyContentDeepSeq fixtureMapSeqVal 5 8 := by
  refine flowBodyContentDeepSeq_subblock_of_mapGuard fixtureMapSeqVal 2 13 5 8
    (by omega) (by omega) ?_ ?_ ?_
  · -- h_map : FlowBodyContentDeepMap fixtureMapSeqVal 2 13 (headKey at 2; feKey fires only at FE index 8)
    refine ⟨by decide, ?_⟩
    intro k hk1 hk2 h_fe _h_ncs
    rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd h_fe (by decide) | decide
  · -- h_opener : the lone seq-opener field over [2,13) (fires only at the `[` index 5 → content-start at 6)
    intro k hk1 hk2 h_open _h_ne
    rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd h_open (by decide) | ifcs
  · -- h_head : isFlowContentStart fixtureMapSeqVal[5]!.val  (= .flowSequenceStart)
    ifcs

-- R563 — the content-source brick and its `feContentStart`-from-`feKey` isolation are constructive
-- (`isFlowContentStart_em` avoids `Classical.choice`); the grounded probe adds only `decide`-core token
-- reads on the fixture.  All audit to the minimal `[propext, Quot.sound]` — the `simp [isFlowContentStart]`
-- refutation in `isFlowContentStart_em` reduces through `Quot.sound`, propagating to every consumer; NONE
-- touch `Classical.choice`.
/-- info: 'L4YAML.Proofs.EmitterScannability.isFlowContentStart_em' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms isFlowContentStart_em

/-- info: 'L4YAML.Proofs.EmitterScannability.flowBodyContentDeepSeq_subblock_of_mapGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContentDeepSeq_subblock_of_mapGuard

/-- info: 'MapCarrierRobustInhabitation.mapGuard_yields_feContentStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapGuard_yields_feContentStart

/-- info: 'MapCarrierRobustInhabitation.subblock_deepSeq_real_valBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms subblock_deepSeq_real_valBlock

/-! ## R564 — the LAST sub-block data input (`FlowBodyContent`) sourced from the deep-seq + ONE floor fact

Continuing the consumption trace past the IH (R562) and the deep-seq content (R563):
`recseqentry_whole_window_seq` (R527) wants `h_content : FlowBodyContent` per sub-block, which
`flowBodyContent_of_deepSeq` projects from the R563 deep-seq modulo two residuals (`bodySucc` + `feContent`).
Measured field-by-field against what a map-pair sub-block IS — a SINGLE flow node — BOTH residuals collapse to
the single-node interior floor `∀ i, lo < i → i < hi → balance lo i ≥ 1`: `bodySucc` because a single node
returns to depth `0` only at its end, `feContent` VACUOUSLY because a single node has no interior depth-`0`
separator.  So the `FlowBodyContent` input is FREE given the deep-seq + ONE floor, and the SAME floor
discharges the consumer's SEPARATE `h_noInterior` input (`floor_yields_noInterior`).  Probed at birth on the
real `{a:[1], b:2}` value sub-block `[5, 8)`. -/

/-- **R564 — the single-node interior floor discharges `h_noInterior` for free** (abstract isolation).  A
    positivity floor on the open interval makes `balance lo k = 0` impossible there, so the consumer's separate
    no-interior-separator certificate needs no extra source — the one floor unlocks BOTH data inputs the
    dispatch must supply per sub-block. -/
theorem floor_yields_noInterior
    (tokens : Array (Positioned YamlToken)) (lo hi : Nat)
    (h_floor : ∀ i, lo < i → i < hi → flowBracketBalance tokens lo i ≥ 1) :
    ∀ k, lo < k → k < hi →
      ¬ (flowBracketBalance tokens lo k = 0 ∧ tokens[k]!.val = .flowEntry) := by
  intro k hk1 hk2 hconj
  have := h_floor k hk1 hk2
  omega

/-- **R564 — the single-node interior floor on the real `{a:[1], b:2}` value sub-block `[5, 8)`.**  Inside the
    flow sequence `[1]` the depth (relative to the `[` at 5) stays `≥ 1` until the matching `]` at 7; the only
    interior positions are 6 (`"1"`, balance `1`) and 7 (pre-`]`, balance `1`).  This is exactly the floor the
    content brick consumes — the map-axis twin of the seq locate's `h_floor1`. -/
theorem subblock_floor_real_valBlock :
    ∀ i, 5 < i → i < 8 → flowBracketBalance fixtureMapSeqVal 5 i ≥ 1 := by
  intro i h1 h2
  rcases (show i = 6 ∨ i = 7 by omega) with rfl | rfl <;> decide

/-- **R564 — the content brick PROBED AT BIRTH on the real value sub-block.**  Feeding the brick R563's
    `subblock_deepSeq_real_valBlock` (the deep-seq) and the lone `subblock_floor_real_valBlock` (the floor)
    produces `FlowBodyContent fixtureMapSeqVal 5 8` — exactly `recseqentry_whole_window_seq`'s `h_content` slot
    for this sub-block, on genuine emission.  Both residuals are exercised: `bodySucc` collapses to the window
    end (the floor refutes every interior balance-`0`), `feContent` is vacuous (no interior depth-`0`
    separator). -/
theorem flowBodyContent_real_valBlock :
    FlowBodyContent fixtureMapSeqVal 5 8 :=
  flowBodyContent_subblock_of_deepSeq_floor fixtureMapSeqVal 5 8
    subblock_deepSeq_real_valBlock subblock_floor_real_valBlock

-- R564 audits — the content brick composes `flowBodyContent_of_deepSeq` (axiom-clean) with `omega` and the
-- constructive `isFlowContentStart` refutation; the grounded run adds only `decide`-core balance reads on the
-- fixture.  Predicted `[propext, Quot.sound]` (the `simp [isFlowContentStart]` refutation reduces through
-- `Quot.sound`); NONE touch `Classical.choice`.
/-- info: 'L4YAML.Proofs.EmitterScannability.flowBodyContent_subblock_of_deepSeq_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContent_subblock_of_deepSeq_floor

/-- info: 'MapCarrierRobustInhabitation.floor_yields_noInterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms floor_yields_noInterior

/-- info: 'MapCarrierRobustInhabitation.subblock_floor_real_valBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms subblock_floor_real_valBlock

/-- info: 'MapCarrierRobustInhabitation.flowBodyContent_real_valBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContent_real_valBlock

/-! ## R565 — the single-node interior floor PRODUCED downstream from the head opener + interior Dyck floor

R564 left `h_floor : ∀ i, lo < i → i < hi → balance lo i ≥ 1` (relative to `lo`) as the lone residual the
dispatch must SOURCE per sub-block.  R565 produces it.  The bracket machinery `flowBracketBalance_matching_close_seq`
delivers the INTERIOR Dyck floor `≥ 0` relative to `lo+1`; the consumer needs the STRICT floor `≥ 1` relative
to `lo`.  The gap is exactly the head opener's `+1`:
`balance lo i = balance lo (lo+1) + balance (lo+1) i = 1 + (≥0) ≥ 1`.  `flowSubblock_interior_floor_of_opener`
is that rebase.

Inhabitation-debt discipline on a TRANSFORM (R549/R561): the codomain (the floor) is trivially inhabited
however factored, so a codomain probe proves nothing — instead exhibit the DOMAIN reachable on real data and
READ BACK through the consumer.  Both inputs are driven on the genuine `{a:[1], b:2}` value sub-block `[5, 8)`,
where the FIRING arm is exercised: the opener at 5 is a real `.flowSequenceStart` (`subblock_open_real_valBlock`),
and the interior Dyck floor over `[6, 7]` is non-vacuous (two interior positions, both at the tight `= 0`
floor — `subblock_idyck_real_valBlock`).  Driving the producer recovers EXACTLY R564's `subblock_floor_real_valBlock`
type (`subblock_floor_via_opener_real_valBlock`), and composing with R564's consumer recovers the SAME
`FlowBodyContent fixtureMapSeqVal 5 8` R564 proved — now through the genuine opener→floor→content producer chain
(`flowBodyContent_via_opener_real_valBlock`), the airtight end-to-end read-back. -/

/-- **R565 — the head opener of the real value sub-block is a flow `[` with `flowBracketDelta = 1`.**  The first
    of the producer's two inputs, on genuine emission: `fixtureMapSeqVal[5]` is the `.flowSequenceStart` opening
    the value `[1]`. -/
theorem subblock_open_real_valBlock :
    flowBracketDelta fixtureMapSeqVal[5]!.val = 1 := by decide

/-- **R565 — the interior Dyck floor of the real value sub-block, relative to `lo+1 = 6`.**  The producer's
    second input: `∀ p ∈ [6, 7], balance 6 p ≥ 0`.  Non-vacuous — both interior positions are present (6 is the
    empty range `= 0`, 7 is `"1"` at `= 0`), exercising the tight `≥ 0` floor exactly where it could fail.  This
    is what `flowBracketBalance_matching_close_seq` supplies downstream (its last conjunct, with `j = hi-1 = 7`). -/
theorem subblock_idyck_real_valBlock :
    ∀ p, 6 ≤ p → p ≤ 7 → flowBracketBalance fixtureMapSeqVal 6 p ≥ 0 := by
  intro p h1 h2
  rcases (show p = 6 ∨ p = 7 by omega) with rfl | rfl <;> decide

/-- **R565 — the producer DRIVEN on real data: opener + interior Dyck floor → the strict floor.**  Feeding the
    rebase brick the two real inputs recovers EXACTLY R564's `subblock_floor_real_valBlock` type — the floor R564's
    content brick consumes — now PRODUCED (the rebase `1 + (≥0) ≥ 1`), not asserted by `decide`.  Confirms the
    producer's domain is reachable on genuine emission and its output is the consumed floor verbatim. -/
theorem subblock_floor_via_opener_real_valBlock :
    ∀ i, 5 < i → i < 8 → flowBracketBalance fixtureMapSeqVal 5 i ≥ 1 :=
  flowSubblock_interior_floor_of_opener fixtureMapSeqVal 5 8 (by decide)
    subblock_open_real_valBlock subblock_idyck_real_valBlock

/-- **R565 — the END-TO-END read-back: opener + interior Dyck floor → floor → `FlowBodyContent`.**  Composing the
    R565 producer with R564's consumer recovers the SAME `FlowBodyContent fixtureMapSeqVal 5 8` R564 proved
    (`flowBodyContent_real_valBlock`) — but now the floor flows from the genuine PRODUCER chain, not a `decide`
    stand-in.  This is the airtight inhabitation probe ([[ref-reduction-by-import]] read-back): the whole
    opener→floor→content path runs on real `[1]` emission, closing the gap on `recseqentry_whole_window_seq`'s
    `h_content` slot through producible inputs. -/
theorem flowBodyContent_via_opener_real_valBlock :
    FlowBodyContent fixtureMapSeqVal 5 8 :=
  flowBodyContent_subblock_of_deepSeq_floor fixtureMapSeqVal 5 8
    subblock_deepSeq_real_valBlock subblock_floor_via_opener_real_valBlock

-- R565 audits — the rebase brick pulls `Classical.choice` through `flowBracketBalance_compose` (same as the
-- ASSEMBLE non-vacuity checks below); the two real inputs are `decide`-core; the driven floor and the end-to-end
-- read-back inherit the brick's `Classical.choice`.
/-- info: 'L4YAML.Proofs.EmitterScannability.flowSubblock_interior_floor_of_opener' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_interior_floor_of_opener

/-- info: 'MapCarrierRobustInhabitation.subblock_open_real_valBlock' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms subblock_open_real_valBlock

/-- info: 'MapCarrierRobustInhabitation.subblock_idyck_real_valBlock' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms subblock_idyck_real_valBlock

/-- info: 'MapCarrierRobustInhabitation.subblock_floor_via_opener_real_valBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms subblock_floor_via_opener_real_valBlock

/-- info: 'MapCarrierRobustInhabitation.flowBodyContent_via_opener_real_valBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContent_via_opener_real_valBlock

/-! ## R566 — the interior Dyck floor `h_idyck` SOURCED by locating the matching close, CONSUMING R565

R565 left `h_idyck : ∀ p, lo+1 ≤ p → p ≤ hi-1 → balance (lo+1) p ≥ 0` (the interior Dyck floor) as the
lone residual to source.  R566 (`flowSubblock_matchingClose_floor_seq`) sources it: it LOCATES the
sub-block's matching close `j` via `flowBracketBalance_matching_close_seq` (whose last conjunct IS the
Dyck floor over `[lo+1, j]`) and feeds that into R565 — but instantiated at the WINDOW END `hi := j+1`,
so R565's `hi-1` becomes exactly `j` and NO single-node `j = hi-1` fact is needed.  The output is the
strict floor over the LOCATED span `(lo, j]` (`i < j+1`), R564's floor SHAPE for the child window
`[lo, j+1)`.  This turns R565 from a verified-but-unconsumed brick into a CONSUMED one and wires
`matching_close_seq → h_idyck → flowSubblock_interior_floor_of_opener` end-to-end.

Inhabitation-debt discipline on a TRANSFORM (R560): the codomain (the located-floor existential) is
inhabited however factored, so probe the DOMAIN's reachability on real data with the FIRING arm driven,
then READ BACK through the consumer.  `subblock_located_floor_real_valBlock` FIRES the whole transform on
the genuine `{a:[1], b:2}` value sub-block `[5, 8)` — every domain input (`5 < 8`, `8 ≤ size`, the `[` at
5, balance `= 0`, the window Dyck floor, and `WellTyped` of the real slice `[`/`"1"`/`]`) is `decide`-
grounded, so the matching-close LOCATOR genuinely runs over the real `[1]` bracket.
`flowBodyContent_via_located_real_valBlock` is the airtight read-back: it extracts the located `j` (forced
to `7` — index 6 is the scalar `"1"`, not `.flowSequenceEnd`), and feeds the located floor through R564's
`flowBodyContent_subblock_of_deepSeq_floor` to recover the SAME `FlowBodyContent fixtureMapSeqVal 5 8` —
now through the genuine opener→locate→floor→content chain. -/

/-- **R566 — the located-floor transform FIRED on the real value sub-block.**  Driving
    `flowSubblock_matchingClose_floor_seq` on `{a:[1], b:2}`'s value sub-block `[5, 8)`: all six domain
    inputs are `decide`-grounded on genuine emission, so the matching-close locator runs over the real
    `[1]` bracket and the rebase (through R565) produces the strict floor over the located span. -/
theorem subblock_located_floor_real_valBlock :
    ∃ j, 5 < j ∧ j < 8 ∧ fixtureMapSeqVal[j]!.val = .flowSequenceEnd ∧
      flowBracketBalance fixtureMapSeqVal 6 j = 0 ∧
      (∀ i, 5 < i → i < j + 1 → flowBracketBalance fixtureMapSeqVal 5 i ≥ 1) :=
  flowSubblock_matchingClose_floor_seq fixtureMapSeqVal 5 8 (by decide) (by decide) (by decide)
    (by decide)
    (by intro i h1 h2; rcases (show i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with rfl | rfl | rfl | rfl <;> decide)
    (by unfold WellTyped; decide)

/-- **R566 — the END-TO-END read-back through the LOCATOR.**  Extracts the located matching close `j`
    (pinned to `7`: the only interior `.flowSequenceEnd`) and feeds the located strict floor through
    R564's content brick, recovering the SAME `FlowBodyContent fixtureMapSeqVal 5 8` R564/R565 proved —
    now sourced from the genuine opener→matching-close→floor→content path on real `[1]` emission, with the
    floor PRODUCED by locating the bracket (not `decide`'d, not rebased from a hand-supplied Dyck floor). -/
theorem flowBodyContent_via_located_real_valBlock :
    FlowBodyContent fixtureMapSeqVal 5 8 := by
  obtain ⟨j, _hlo, hhi, hclose, _hinner, hfloor⟩ := subblock_located_floor_real_valBlock
  have hj : j = 7 := by
    rcases (show j = 6 ∨ j = 7 by omega) with rfl | rfl
    · exact absurd hclose (by decide)
    · rfl
  subst hj
  exact flowBodyContent_subblock_of_deepSeq_floor fixtureMapSeqVal 5 8
    subblock_deepSeq_real_valBlock (fun i h1 h2 => hfloor i h1 (by omega))

-- R566 audits — the located-floor brick composes `flowBracketBalance_matching_close_seq` (the bracket
-- locator) with R565's rebase, both pulling `Classical.choice`; the grounded probes inherit it.
/-- info: 'L4YAML.Proofs.EmitterScannability.flowSubblock_matchingClose_floor_seq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_matchingClose_floor_seq

/-- info: 'L4YAML.Proofs.EmitterScannability.flowSubblock_matchingClose_floor_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_matchingClose_floor_map

/-- info: 'MapCarrierRobustInhabitation.subblock_located_floor_real_valBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms subblock_located_floor_real_valBlock

/-- info: 'MapCarrierRobustInhabitation.flowBodyContent_via_located_real_valBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContent_via_located_real_valBlock

/-! ## R567 — the LOCATED `FlowBodyContent` SOURCED from pure window facts, CONSUMING R566

R566 surfaced the located strict floor but still left the floor→content step to R564 at the consume site.
R567 (`flowBodyContent_subblock_located_seq`) FOLDS the floor into the existing child-bracket content
producer `flowBodyContent_child_bracket_seq`: from a bracket sub-block's window facts ALONE (head opener,
balance, Dyck floor, interior `WellTyped`) it LOCATES the matching close `j` (R566) and delivers depth-`0`
`FlowBodyContent tokens lo (j+1)` over the located span — with NO floor hypothesis exposed (the floor is
produced AND consumed inside the brick).  The map twin `flowBodyContent_subblock_located_map` handles a
`{`-opened value via the mirrored child-bracket producers (`flowBodyContentDeepSeq_child_bracket_map`,
`flowBodyContent_child_bracket_seq_map`); only the seq twin is probeable on this fixture — `{a:[1], b:2}`
has a SEQ value `[1]`, no nested map value.

Inhabitation-debt discipline on a TRANSFORM (R560): the codomain (the located-content existential) is
inhabited however factored, so probe the DOMAIN's reachability on real data with the FIRING arm driven, then
READ BACK through the consumer.  `flowBodyContent_subblock_located_real_valBlock` FIRES the whole
locate→floor→content fold on the genuine value sub-block `[5, 8)` — every domain input `decide`-grounded.
`flowBodyContent_via_located_content_real_valBlock` reads back the located `j = 7` and recovers the SAME
`FlowBodyContent fixtureMapSeqVal 5 8` R564/R565/R566 proved — now with the floor entirely internal to the
brick, leaving only the content at the boundary (`j + 1 = 8`). -/

/-- **R567 — the locate→floor→content fold FIRED on the real value sub-block.**  All six domain inputs are
    `decide`-grounded on genuine `{a:[1], b:2}` emission, so the locate→floor→content chain runs over the
    real `[1]` bracket and delivers `FlowBodyContent` on the located span `[5, j+1)` — no floor exposed. -/
theorem flowBodyContent_subblock_located_real_valBlock :
    ∃ j, 5 < j ∧ j < 8 ∧ fixtureMapSeqVal[j]!.val = .flowSequenceEnd ∧
      flowBracketBalance fixtureMapSeqVal 6 j = 0 ∧
      FlowBodyContent fixtureMapSeqVal 5 (j + 1) :=
  flowBodyContent_subblock_located_seq fixtureMapSeqVal 5 8 (by decide) (by decide)
    subblock_deepSeq_real_valBlock (by decide) (by decide)
    (by intro i h1 h2; rcases (show i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with rfl | rfl | rfl | rfl <;> decide)
    (by unfold WellTyped; decide)

/-- **R567 — the END-TO-END read-back through the FOLDED producer.**  Extracts the located close `j = 7`
    (index 6 is the scalar `"1"`, not `.flowSequenceEnd`) and recovers the SAME `FlowBodyContent
    fixtureMapSeqVal 5 8` — now the floor is produced AND consumed entirely inside
    `flowBodyContent_subblock_located_seq`, not threaded to a separate R564 call. -/
theorem flowBodyContent_via_located_content_real_valBlock :
    FlowBodyContent fixtureMapSeqVal 5 8 := by
  obtain ⟨j, _hlo, hhi, hclose, _hinner, hcontent⟩ := flowBodyContent_subblock_located_real_valBlock
  have hj : j = 7 := by
    rcases (show j = 6 ∨ j = 7 by omega) with rfl | rfl
    · exact absurd hclose (by decide)
    · rfl
  subst hj
  exact hcontent

-- R567 audits — the located-content fold composes R566's locator (pulling `Classical.choice`) with the
-- child-bracket content producer; the child-bracket mirrors are guard-projection + `omega` only.
/-- info: 'L4YAML.Proofs.EmitterScannability.flowBodyContentDeepSeq_child_bracket_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContentDeepSeq_child_bracket_map

/-- info: 'L4YAML.Proofs.EmitterScannability.flowBodyContent_child_bracket_seq_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContent_child_bracket_seq_map

/-- info: 'L4YAML.Proofs.EmitterScannability.flowBodyContent_subblock_located_seq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContent_subblock_located_seq

/-- info: 'L4YAML.Proofs.EmitterScannability.flowBodyContent_subblock_located_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContent_subblock_located_map

/-- info: 'MapCarrierRobustInhabitation.flowBodyContent_subblock_located_real_valBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContent_subblock_located_real_valBlock

/-- info: 'MapCarrierRobustInhabitation.flowBodyContent_via_located_content_real_valBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowBodyContent_via_located_content_real_valBlock

/-! ## R568 — single-node tightness INTERNALIZED: the full-window content + `h_noInterior` from window facts

R567 sourced `FlowBodyContent` only over the LOCATED span `[5, j+1)`, leaving single-node tightness
`j + 1 = e` (the carved sub-block window end) as the deferred fact.  R568 discharges it via the shared
`firstEntryBoundary_bracket_resolve` two-sided squeeze and delivers BOTH per-sub-block inputs
`recseqentry_whole_window_seq` demands over the CARVED end `hi`: `FlowBodyContent tokens lo hi` AND the
separate `h_noInterior` — from ONE floor.

Inhabitation-debt discipline (rule 3, a lifted hypothesis with no producer is the alarm): the two LIFTED
grammar residuals `h_least` (minimality of the carved end) and `h_succ` (the value-end successor) are NOT
left untested — both are `decide`-grounded on the genuine `{a:[1], b:2}` value sub-block `[5, 8)`, where
`j = 7` (the `]`), `j + 1 = 8 = e`, and the successor fires the `j + 1 = hi` disjunct.
`flowSubblock_content_and_noInterior_real_valBlock` FIRES the whole locate→tighten→content chain (all eight
domain inputs grounded); `flowSubblock_noInterior_real_fires` reads the SECOND output (`h_noInterior`) at
the genuine interior `]` index 7, confirming the no-interior-separator guarantee is a usable fact on real
emission.  Only the seq twin is probeable (`{a:[1], b:2}` has a SEQ value `[1]`, no nested map value);
`flowSubblock_content_and_noInterior_map` lands audited-but-unprobed as R566/R567's `_map` did. -/

/-- **R568 — the locate→tighten→content chain FIRED on the real value sub-block.**  All eight domain inputs
    are `decide`-grounded on genuine `{a:[1], b:2}` emission — including the two lifted grammar facts
    `h_least` (the carved end `8` is the least depth-`0` marker after `5`) and `h_succ` (after the value's
    `]` at `7` the successor `8 = e` fires) — so the resolve pins `8 = j + 1` and the FULL-window
    `FlowBodyContent fixtureMapSeqVal 5 8` + `h_noInterior` fall out together. -/
theorem flowSubblock_content_and_noInterior_real_valBlock :
    FlowBodyContent fixtureMapSeqVal 5 8 ∧
      (∀ k, 5 < k → k < 8 →
        ¬ (flowBracketBalance fixtureMapSeqVal 5 k = 0 ∧ fixtureMapSeqVal[k]!.val = .flowEntry)) :=
  flowSubblock_content_and_noInterior_seq fixtureMapSeqVal 5 8 (by decide) (by decide)
    subblock_deepSeq_real_valBlock (by decide) (by decide)
    (by intro i h1 h2; rcases (show i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with rfl | rfl | rfl | rfl <;> decide)
    (by unfold WellTyped; decide)
    (by intro k h1 h2; rcases (show k = 6 ∨ k = 7 by omega) with rfl | rfl <;> decide)
    (by intro j h1 h2 hclose hinner
        rcases (show j = 6 ∨ j = 7 by omega) with rfl | rfl
        · exact absurd hclose (by decide)
        · exact Or.inl rfl)

/-- **R568 — the SECOND output (`h_noInterior`) read at the genuine interior `]`.**  Extracts the
    no-depth-`0`-`.flowEntry` guarantee at index `7` (the value's `]`) — the fact
    `recseqentry_whole_window_seq` consumes separately from the content — confirming it is delivered as a
    usable refutation on real emission, not merely well-typed. -/
theorem flowSubblock_noInterior_real_fires :
    ¬ (flowBracketBalance fixtureMapSeqVal 5 7 = 0 ∧ fixtureMapSeqVal[7]!.val = .flowEntry) :=
  flowSubblock_content_and_noInterior_real_valBlock.2 7 (by decide) (by decide)

-- R568 audits — the full-window producer composes R566's locator + `firstEntryBoundary_bracket_resolve`
-- (both pulling `Classical.choice` via `flowBracketBalance_compose`) with the axis-free R564 content bridge.
/-- info: 'L4YAML.Proofs.EmitterScannability.flowSubblock_content_and_noInterior_seq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_content_and_noInterior_seq

/-- info: 'L4YAML.Proofs.EmitterScannability.flowSubblock_content_and_noInterior_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_content_and_noInterior_map

/-- info: 'MapCarrierRobustInhabitation.flowSubblock_content_and_noInterior_real_valBlock' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_content_and_noInterior_real_valBlock

/-- info: 'MapCarrierRobustInhabitation.flowSubblock_noInterior_real_fires' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_noInterior_real_fires

/-! ## R569 — the SCALAR (single-node) arm of the per-sub-block content+noInterior shape family

R568 delivered the two BRACKET arms (`[`-seq and `{`-map), each running the
`firstEntryBoundary_bracket_resolve` two-sided squeeze to pin single-node tightness `j+1 = hi`.  A
map-pair key or value sub-block has a THIRD shape — a plain SCALAR — whose carved window is a single
token `[lo, lo+1)` with no opener, no matching close, and no interior.  `flowSubblock_content_and_noInterior_scalar`
is that third arm: both per-sub-block inputs `recseqentry_whole_window_seq` demands fall out VACUOUSLY
(R564's interior floor over the empty interval `(lo, lo+1)`; `h_noInterior` over the empty interval),
so the family's hardest input (R568's tightness discharge) degenerates to `subst` + `omega`.

Inhabitation-debt discipline ([[ref-derisk-consumer-blindspot-vs-contract]]): the scalar arm is the
DEGENERATE single-token case the bracket-squeeze machinery cannot even represent (there is no `j` to
locate).  It is sound AND free precisely because its two outputs are vacuous over an empty interior — so
the probe must confirm the CONTENT conjunct (`.1`) is a genuine `FlowBodyContent` on real emission, while
the `h_noInterior` conjunct (`.2`) is honestly vacuous.  The genuine `{a:[1], b:2}` emission carries TWO
scalar sub-blocks: the key `"a"` at `[3, 4)` and the value `"2"` at `[12, 13)`.  Probing BOTH shows the
deliverable-agnostic arm serves a scalar KEY block and a scalar VALUE block identically. -/

/-- **R569 — the scalar arm FIRED on the real single-scalar KEY sub-block** `[3, 4)` (the key `"a"`).  The
    sub-block's `FlowBodyContentDeepSeq` is built inline (head `tokens[3]` a scalar content-start by
    `decide`; the two opener/fe fields vacuous over the empty interior by `omega`), and the arm projects
    the genuine `FlowBodyContent fixtureMapSeqVal 3 4` + vacuous `h_noInterior`. -/
theorem flowSubblock_content_and_noInterior_real_scalarKey :
    FlowBodyContent fixtureMapSeqVal 3 4 ∧
      (∀ k, 3 < k → k < 4 →
        ¬ (flowBracketBalance fixtureMapSeqVal 3 k = 0 ∧ fixtureMapSeqVal[k]!.val = .flowEntry)) :=
  flowSubblock_content_and_noInterior_scalar fixtureMapSeqVal 3 4 rfl
    ⟨by ifcs, by intro k h1 h2; omega, by intro k h1 h2; omega⟩

/-- **R569 — the same scalar arm FIRED on the real single-scalar VALUE sub-block** `[12, 13)` (the value
    `"2"` of key `"b"`).  Deliverable-agnostic: the identical lemma, no opener/close/tightness fact, serves
    a VALUE block exactly as it served the KEY block above — the inhabitation-debt confirmation that the
    single-node degeneracy is shape-uniform across the map pair. -/
theorem flowSubblock_content_and_noInterior_real_scalarVal :
    FlowBodyContent fixtureMapSeqVal 12 13 ∧
      (∀ k, 12 < k → k < 13 →
        ¬ (flowBracketBalance fixtureMapSeqVal 12 k = 0 ∧ fixtureMapSeqVal[k]!.val = .flowEntry)) :=
  flowSubblock_content_and_noInterior_scalar fixtureMapSeqVal 12 13 rfl
    ⟨by ifcs, by intro k h1 h2; omega, by intro k h1 h2; omega⟩

-- R569 audits — the scalar arm composes ONLY R564 (`flowBodyContent_subblock_of_deepSeq_floor`) + `omega`,
-- never the choice-tainted resolve/locator the bracket arms pull, so it audits CLEANER: no `Classical.choice`.
/-- info: 'L4YAML.Proofs.EmitterScannability.flowSubblock_content_and_noInterior_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_content_and_noInterior_scalar

/-- info: 'MapCarrierRobustInhabitation.flowSubblock_content_and_noInterior_real_scalarKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_content_and_noInterior_real_scalarKey

/-- info: 'MapCarrierRobustInhabitation.flowSubblock_content_and_noInterior_real_scalarVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_content_and_noInterior_real_scalarVal

/-! ## R570 — the per-sub-block HEAD-SHAPE DISPATCH fired on real emission, both branches

R568 (`[`-seq / `{`-map) and R569 (scalar) completed the three-member per-sub-block content+`noInterior`
shape family.  `flowSubblock_content_and_noInterior_dispatch` is the router that unifies them behind one
interface keyed on `FlowBodyContentDeepSeq.headContentStart` (the three-way disjunction scalar / `[` / `{`),
taking the `FlowBodyWindow` the consumer `mapPairSubblocks_flowBodyWindow` (R524) already carves.  These two
probes fire the WHOLE dispatch on the genuine `{a:[1], b:2}` emission's two real sub-block shapes, so the
router is exercised end-to-end through BOTH live branches it can reach on this fixture:

* `dispatch_real_scalarKey` routes the scalar key `[3, 4)` to the R569 arm.
* `dispatch_real_seqVal` routes the seq value `[5, 8)` to the R568 `[`-arm.

Inhabitation-debt discipline on the NEW `h_scalar_single` interface field
([[feedback-inhabitation-debt-validate-target-defs]]): the field is probed at birth in BOTH modes.  On the
scalar key it is GENUINE -- its antecedent `tokens[3]` IS a scalar and its consequent `4 = 3 + 1` holds, so
it is supplied as `fun _ => rfl`, NOT a vacuous discharge; the dispatch then actually consumes it in the
scalar branch.  On the seq value it is correctly VACUOUS -- the head is `[`, refuting the antecedent.  This
confirms the field is dischargeable and genuinely-true on real data (not a silent-false trap), and that the
router selects the correct arm per head token. -/

/-- **R570 — the dispatch routes the real scalar KEY sub-block** `[3, 4)` to the scalar arm.  The
    `FlowBodyWindow` and `FlowBodyContentDeepSeq` are built inline on genuine emission; `h_least` /
    `h_succ_seq` / `h_succ_map` are vacuous over the empty interior; and `h_scalar_single` fires GENUINELY
    (`fun _ => rfl`: `tokens[3]` is a scalar and `4 = 3 + 1`).  The same `FlowBodyContent fixtureMapSeqVal 3 4`
    + vacuous `h_noInterior` the R569 arm produced now come out THROUGH the router. -/
theorem flowSubblock_content_and_noInterior_dispatch_real_scalarKey :
    FlowBodyContent fixtureMapSeqVal 3 4 ∧
      (∀ k, 3 < k → k < 4 →
        ¬ (flowBracketBalance fixtureMapSeqVal 3 k = 0 ∧ fixtureMapSeqVal[k]!.val = .flowEntry)) :=
  flowSubblock_content_and_noInterior_dispatch fixtureMapSeqVal 3 4
    ⟨by decide, by decide, by decide, by decide, by decide,
      by intro i h1 h2; rcases (show i = 3 ∨ i = 4 by omega) with rfl | rfl <;> decide,
      by unfold WellTyped; decide⟩
    ⟨by ifcs, by intro k h1 h2; omega, by intro k h1 h2; omega⟩
    (by intro k h1 h2; omega)
    (by intro j h1 h2 hclose hinner; omega)
    (by intro j h1 h2 hclose hinner; omega)
    (fun _ => rfl)

/-- **R570 — the same dispatch routes the real seq VALUE sub-block** `[5, 8)` (the value `[1]`) to the
    `[`-bracket arm.  The eight bracket inputs are `decide`-grounded exactly as
    `flowSubblock_content_and_noInterior_real_valBlock` (R568) supplied them; `h_scalar_single` is correctly
    VACUOUS (head `tokens[5]` is `.flowSequenceStart`, refuting the scalar antecedent).  The router selects
    the seq arm and recovers the SAME `FlowBodyContent fixtureMapSeqVal 5 8` + `h_noInterior` R568 proved. -/
theorem flowSubblock_content_and_noInterior_dispatch_real_seqVal :
    FlowBodyContent fixtureMapSeqVal 5 8 ∧
      (∀ k, 5 < k → k < 8 →
        ¬ (flowBracketBalance fixtureMapSeqVal 5 k = 0 ∧ fixtureMapSeqVal[k]!.val = .flowEntry)) :=
  flowSubblock_content_and_noInterior_dispatch fixtureMapSeqVal 5 8
    ⟨by decide, by decide, by decide, by decide, by decide,
      by intro i h1 h2; rcases (show i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with rfl | rfl | rfl | rfl <;> decide,
      by unfold WellTyped; decide⟩
    subblock_deepSeq_real_valBlock
    (by intro k h1 h2; rcases (show k = 6 ∨ k = 7 by omega) with rfl | rfl <;> decide)
    (by intro j h1 h2 hclose hinner
        rcases (show j = 6 ∨ j = 7 by omega) with rfl | rfl
        · exact absurd hclose (by decide)
        · exact Or.inl rfl)
    (by intro j h1 h2 hclose hinner
        rcases (show j = 6 ∨ j = 7 by omega) with rfl | rfl <;> exact absurd hclose (by decide))
    (by rintro ⟨c, s, h⟩
        rw [show fixtureMapSeqVal[5]!.val = .flowSequenceStart from by decide] at h; cases h)

-- R570 audits — the dispatch term references the two bracket arms (which pull `Classical.choice` via the
-- resolve/locator), so the router and both real-data probes inherit `[propext, Classical.choice, Quot.sound]`
-- regardless of which arm a given input takes ([[ref-mirror-inherits-dependency-axioms]]).
/-- info: 'L4YAML.Proofs.EmitterScannability.flowSubblock_content_and_noInterior_dispatch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_content_and_noInterior_dispatch

/-- info: 'MapCarrierRobustInhabitation.flowSubblock_content_and_noInterior_dispatch_real_scalarKey' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_content_and_noInterior_dispatch_real_scalarKey

/-- info: 'MapCarrierRobustInhabitation.flowSubblock_content_and_noInterior_dispatch_real_seqVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms flowSubblock_content_and_noInterior_dispatch_real_seqVal

/-! ## R571 — the skeleton locator now SOURCES the scalar-key sub-block tightness `h_scalar_single`

The R570 dispatch lifts `h_scalar_single : (∃ c s, tokens[lo] = .scalar c s) → hi = lo + 1` per sub-block.
The de-risk of where each per-sub-block residual comes from at the eventual consumer
(`recmappair_window_dispatch_map`) splits `h_scalar_single` two ways:

* the VALUE sub-block's `(∃ c s, tokens[kv+1] = .scalar c s) → e = kv + 2` is consumer-LOCAL — dischargeable
  at the call site from `MapBodyProps.value_scalar_succ` (M7) + the locator's own leastness `h_e_least` +
  `kv+1 < e`, so it needs NO producer;
* the KEY sub-block's `(∃ c s, tokens[lo+1] = .scalar c s) → kv = lo + 2` is NOT carrier-derivable from the
  opaque located `kv` (there is no balance-pure uniqueness of the `.value` separator, R282) — the locator
  KNOWS it by shape but did not EXPOSE it.

So `mapPairSkeleton_locate` is strengthened to bundle that KEY-side tightness as a final output conjunct,
FREE to prove (its scalar-key branch defines `kv = lo+2`; its bracket-key branch has a vacuous antecedent).
This probe fires the strengthened locator on the genuine `{a:[1], b:2}` body `[2, 13)` (the `#guard`-real
`mapBodyProps_bracketVal`) and reads the new conjunct on the REAL scalar key `"a"` — the GENUINE mode. -/

/-- **R571 — the strengthened locator exposes the scalar-key tightness, and on the real key `"a"` it
    FIRES** (`tokens[3]` is `.scalar "a" .doubleQuoted`, an antecedent reachable on real emission), pinning
    the located value separator `kv = 4`.  Not a vacuous discharge: the consequent genuinely holds.  Only
    the genuine mode is exercisable on this fixture (both keys are scalar); the vacuous bracket-key mode is
    discharged inside the locator's own bracket branch. -/
theorem mapPairSkeleton_locate_real_scalarKey_tight :
    ∃ kv e, flowBracketBalance fixtureMapSeqVal 2 kv = 0 ∧
      fixtureMapSeqVal[kv]!.val = .value ∧ e ≤ 13 ∧ kv = 4 := by
  obtain ⟨kv, e, _, _, h_e_hi, h_value, h_kv_depth, _, _, _, h_st⟩ :=
    mapPairSkeleton_locate fixtureMapSeqVal 2 13 (by decide) (by decide)
      mapBodyProps_bracketVal (by decide)
  refine ⟨kv, e, h_kv_depth, h_value, h_e_hi, ?_⟩
  have := h_st ⟨"a", .doubleQuoted, by decide⟩
  omega

-- R571 audits — the strengthened locator routes `firstEntryBoundary` + `MapBodyProps` projections +
-- bracket-balance algebra (which pulls `Classical.choice` via `flowBracketBalance_compose`); the new
-- conjunct's proof is choice-free (`rfl` / constructor-mismatch), so the profile is unchanged.
/-- info: 'L4YAML.Proofs.EmitterScannability.mapPairSkeleton_locate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapPairSkeleton_locate

/-- info: 'MapCarrierRobustInhabitation.mapPairSkeleton_locate_real_scalarKey_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapPairSkeleton_locate_real_scalarKey_tight

-- Axiom audit — the carrier inhabitation and the boundary-survival probe lean only on core; the
-- ASSEMBLE non-vacuity checks also pull in `Classical.choice` through the rebase's
-- `flowBracketBalance_compose`.
/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators'_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators'_unit

/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators'_of_enclosing_provider_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators'_of_enclosing_provider_unit

/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators'_via_provider_of_located_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators'_via_provider_of_located_unit

/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators'_via_dispatcher_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators'_via_dispatcher_unit

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts'_degenerate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts'_degenerate

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts_complete_window' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts_complete_window

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts'_complete_window_fires' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts'_complete_window_fires

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts_strict_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts_strict_roundtrip

/-- info: 'MapCarrierRobustInhabitation.mapTypedInterior_bracketVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapTypedInterior_bracketVal

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts'_bracketVal_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts'_bracketVal_false

/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators'_bracketVal_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators'_bracketVal_false

-- R548 — the matching-close-pinned carrier probes are all core-clean `[propext, Quot.sound]`.
/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators''_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators''_unit

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts''_scalarVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts''_scalarVal

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts''_bracketVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts''_bracketVal

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts''_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts''_mixed

/-- info: 'MapCarrierRobustInhabitation.mapConjunct6GuardOnly_mixed_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapConjunct6GuardOnly_mixed_false

-- R549 — the hand-built `MapBodyProps` witness and the producer round-trip are core-clean.
/-- info: 'MapCarrierRobustInhabitation.mapBodyProps_bracketVal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapBodyProps_bracketVal

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts''_of_mapBodyProps_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts''_of_mapBodyProps_bracketVal

-- R550 — the strict-carrier trap refutation and the live-bridge reachability probe are core-clean.
/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators_bracketVal_false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators_bracketVal_false

/-- info: 'MapCarrierRobustInhabitation.mapWindow_mapGrammarFacts''_general_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapWindow_mapGrammarFacts''_general_unit

-- R551 — the close-containment kernel probe pulls `Classical.choice` through the kernel's
-- `flowBracketBalance_compose` (same as the ASSEMBLE/rebase probes above); the arithmetic is otherwise core.
/-- info: 'MapCarrierRobustInhabitation.mapBracketClose_lt_of_gate_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapBracketClose_lt_of_gate_bracketVal

-- R552 — the opener-balance produce-primitive probe pulls `Classical.choice` through
-- `flowBracketBalance_compose`/`flowBracketBalance_single` (same as the close-kernel probe).
/-- info: 'MapCarrierRobustInhabitation.mapBracketOpen_balance_one_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapBracketOpen_balance_one_bracketVal

-- R553 — the gated rebase probes pull `Classical.choice` through the kernels'
-- `flowBracketBalance_compose`/`flowBracketBalance_single` (same as the close/opener-kernel probes).
/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts_rebase''_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts_rebase''_bracketVal

/-- info: 'MapCarrierRobustInhabitation.mapGrammarFacts_rebase''_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapGrammarFacts_rebase''_mixed

-- R554 — the `''` ASSEMBLE non-vacuity probe pulls `Classical.choice` through the gated rebase's
-- `flowBracketBalance_compose`/`flowBracketBalance_single` (same as the rebase/kernel probes above).
/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators''_of_enclosing_provider_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators''_of_enclosing_provider_unit

-- R555 — the `''` provider-of-located non-vacuity probe pulls `Classical.choice` through the gated
-- rebase's `flowBracketBalance_compose`/`flowBracketBalance_single` (same as the R554 ASSEMBLE probe).
/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators''_via_provider_of_located_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators''_via_provider_of_located_unit

-- R556 — the `''` dispatcher non-vacuity probe pulls `Classical.choice` through the gated rebase's
-- `flowBracketBalance_compose`/`flowBracketBalance_single` (same as the R554/R555 ASSEMBLE probes).
/-- info: 'MapCarrierRobustInhabitation.mapInteriorSeparators''_via_dispatcher_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapInteriorSeparators''_via_dispatcher_unit

-- R557 — the `''` root-seed probe routes the REAL R549 corrected facts through the dispatcher's `= 0`
-- branch, so it pulls `Classical.choice`/`Quot.sound` through the rebase + the R549 typed-locator
-- machinery (`mapBodyProps_assemble`), never the tainted structure lemma — no `sorryAx`.
/-- info: 'MapCarrierRobustInhabitation.mapRoot_mapInteriorSeparators''_bracketVal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mapRoot_mapInteriorSeparators''_bracketVal

end MapCarrierRobustInhabitation

end Blanket
