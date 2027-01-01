/-
Copyright (c) 2026 California Institute of Technology. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Tests.Guards.Proofs.FlowWalkProof
import L4YAML.Proofs.GrammarEquivalence.IffGapCensus
import L4YAML.Proofs.GrammarEquivalence.OwedStepSplit
import Tests.Guards.Proofs.QuoteSitesPrice

/-!
# The per-site route to the quote leaves of `scans`, PRICED (item 944)

What a double-quoted raise site reads at the raising state, the relation that carries it along a member's scan
without `Owed`'s `start` field, and the leaf `ScansAt k` from named OPEN statements.  Nothing here is proved
beyond the assembly: every `def … : Prop` below is a statement, and no leaf is paid.

Capstone 7.7 (`parse_iff_grammar`), through `scans.k` for k = 3, 4, 5, 6 (then 2, 14, 20, 23).

Rule 8: `i` is the input, `s`, `p`, `s'` scanner states, `q` a surface position; no index over the scan's history.
-/

namespace L4YAML.Tests.Guards.PerSitePrice
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf scanSeed)
open L4YAML.Tests.Guards.OwedStatement
open L4YAML.Tests.Guards.OwedStepSplit
open L4YAML.Tests.Guards.IffGapCensus (ScansAt)

/-! ## What a site reads -/

/-- What the sites of 2, 3, 4, 5, 6 and 23 read at the raising state: the grammar reads a double-quoted scalar where
the scanner lands on `"`, at some indentation and context.  A projection of the state alone. -/
def DqAt (s : ScannerState) : Prop := ∀ p q, scanNextToken_preprocess s = .ok (some (p, '"')) →
  ScannerSurfCorr p q → ∃ n c y, SCDoubleQuoted n c q y

/-- What `Site20` reads: the same at the landing's indentation.  `Site14` reads `DqAt` and `NoMarkerInQuote`. -/
def DqPinnedAt (s : ScannerState) : Prop := ∀ p q, scanNextToken_preprocess s = .ok (some (p, '"')) →
  ScannerSurfCorr p q → ∃ c y, SCDoubleQuoted (p.currentIndent + 1).toNat c q y

/-- OPEN, a retyping: the walks `blockBare`, `blockProp`, `flowWalk` already take `Cursor i s` and nothing else of
`Owed`; `quoteReadingAt_of_walks` reads `hO.here` only. -/
def PinnedOfHere : Prop := ∀ i s, ScanPrefix i s → Cursor i s → DqPinnedAt s

/-- OPEN, a retyping of the proved `site_k` (k = 2, 3, 4, 5, 6, 23), which pass `Owed i s` to the reading and to
nothing else; OPEN in full for 14 and 20. -/
def SiteAt (k : Nat) : Prop := ∀ (i : String) (s p : ScannerState) (e : ScanError), ScanPrefix i s → DqAt s →
  scanNextToken_preprocess s = .ok (some (p, '"')) → scanNextToken_dispatchContent (adOf p) '"' = .error e →
  e.ctorIdx ≠ k

/-- OPEN, `Site20`'s content: the site of 20 against the pinned reading. -/
def SitePinnedAt (k : Nat) : Prop := ∀ (i : String) (s p : ScannerState) (e : ScanError), ScanPrefix i s →
  DqPinnedAt s → scanNextToken_preprocess s = .ok (some (p, '"')) →
  scanNextToken_dispatchContent (adOf p) '"' = .error e → e.ctorIdx ≠ k

/-! ## The carrier: `Owed`'s field `here`, alone -/

/-- OPEN: `OwedSeed`'s field `here`. -/
def HereSeed : Prop := ∀ i, (∃ ev, TraceOf i ev) → Cursor i (scanSeed i)

/-- One arm of the step of `Cursor` alone: `Leaf .here a` with `Cursor i s` for `Owed i s`. -/
def HereLeaf (a : Arm) : Prop := ∀ i s s' p c, (∃ ev, TraceOf i ev) → ScanPrefix i s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' → Cursor i s'

/-- The arms with no proof from `Cursor i s`: the 13 open `here` leaves, and `flowEntry` and `blockScalar`, whose proofs
(`cursor_flowEntry`, reading the `flow` and `here` fields; `here_blockScalar`, item 1014) are typed over `Owed i s`. -/
def openArms : List Arm :=
  [.seqStart, .seqEnd, .mapStart, .mapEnd, .flowEntry, .blockEntry, .key, .value, .anchor, .alias, .tag,
   .blockScalar, .doubleQuoted, .singleQuoted, .plain]
#guard openArms.length == 15
#guard (Arm.all.filter fun a => payment .here a == .open).length == 13  -- item 1018: `here × blockScalar` is paid
#guard (Arm.all.filter fun a => payment .here a == .open).all openArms.contains
#guard (Arm.all.filter fun a => !openArms.contains a) == [.docStart, .docEnd, .directive]

/-- The three arms that are paid as they stand: their proof takes no field of `Owed`. -/
lemma hereLeaf_docStart : HereLeaf .docStart := fun _ _ _ _ _ m path _ h hpre ha =>
  OwedHere.cursor_marker m path h hpre ha.1 (.inl ha.2)

lemma hereLeaf_docEnd : HereLeaf .docEnd := fun _ _ _ _ _ m path _ h hpre ha =>
  OwedHere.cursor_marker m path h hpre (OwedHere.docEnd_boundary h hpre ha).2
    (.inr ⟨(OwedHere.docEnd_boundary h hpre ha).1, ha⟩)

/-- **`here × directive`** (item 952).  Membership is a premise and is not spent. -/
lemma hereLeaf_directive : HereLeaf .directive := fun _ _ _ _ _ m path hC h hpre ha =>
  OwedHere.cursor_directive m path hC h hpre ha

/-- **A `Cursor`-typed arm pays the `here` leaf of the split**: `Leaf .here a` takes `Owed i s` and is given its
field `here`.  Uniform in the arm, so a `here` leaf stated on `Cursor i s` still pays the split's leaf.  The converse does not
hold by typing: a proof of `Leaf .here a` may read `indents`, `flow` or `start` (`flowEntry`'s reads `flow`). -/
lemma leaf_of_hereLeaf {a : Arm} (h : HereLeaf a) : Leaf .here a :=
  fun i s s' p c m path hO hs hpre ha => h i s s' p c m path hO.here hs hpre ha

lemma here_directive : Leaf .here .directive := leaf_of_hereLeaf hereLeaf_directive

/-- The step of `Cursor` alone, of its 15 open arms. -/
lemma hereStep (L : ∀ a ∈ openArms, HereLeaf a) {i : String} {s s' : ScannerState} (m : ∃ ev, TraceOf i ev)
    (path : ScanPrefix i s) (hC : Cursor i s) (h : scanNextToken s = .ok (some s')) : Cursor i s' := by
  obtain ⟨p, c, a, hpre, ha⟩ := step_arm h
  by_cases hm : a ∈ openArms
  · exact L a hm i s s' p c m path hC h hpre ha
  · cases a <;> first
      | exact hereLeaf_docStart i s s' p c m path hC h hpre ha
      | exact hereLeaf_docEnd i s s' p c m path hC h hpre ha
      | exact hereLeaf_directive i s s' p c m path hC h hpre ha
      | exact absurd (by decide) hm

/-- **`Cursor` along a member's scan**, from its seed and its 15 open arms; `Owed`'s `start` field is not read. -/
lemma hereAlong (seed : HereSeed) (L : ∀ a ∈ openArms, HereLeaf a) {i : String} {s : ScannerState}
    (m : ∃ ev, TraceOf i ev) (path : ScanPrefix i s) : Cursor i s := by
  induction path with
  | seed => exact seed i m
  | step path h ih => exact hereStep L m path ih h

/-! ## From the scan's refusal to the raising state -/

/-- OPEN (item 938's `QuoteSiteOf [k]`): a scan refused with `k` stops at a dispatch on `"`.  False for 2, 14, 20
and 23, which single-quoted and plain scalars raise too. -/
def RaisedAtQuote (k : Nat) : Prop := ∀ i e, scan i = .error e → e.ctorIdx = k →
  ∃ s p, ScanPrefix i s ∧ scanNextToken_preprocess s = .ok (some (p, '"')) ∧
    scanNextToken_dispatchContent (adOf p) '"' = .error e

/-- `RaisedAtQuote k` is item 938's `QuoteSiteOf` at one constructor of its list: one statement, not two. -/
lemma raisedAtQuote_of {ks : List Nat} {k : Nat} (h : QuoteSitesPrice.QuoteSiteOf ks) (hk : k ∈ ks) : RaisedAtQuote k :=
  fun i e hs he => h i e hs (he ▸ hk)

/-- `HereSeed` is the field `here` of `OwedSeed`. -/
lemma hereSeed_of (h : OwedSeed) : HereSeed := fun i m => (h i m).here

/-! ## The leaf -/

/-- **`scans.k` by the per-site route** (k = 2, 3, 4, 5, 6, 23), from the named OPEN statements. -/
lemma scansAt_of {k : Nat} (seed : HereSeed) (L : ∀ a ∈ openArms, HereLeaf a) (pin : PinnedOfHere)
    (site : SiteAt k) (stop : RaisedAtQuote k) : ScansAt k := by
  intro i e hs hk hm
  obtain ⟨s, p, path, hpre, hd⟩ := stop i e hs hk
  exact site i s p e path (fun p q hp hq => ⟨_, pin i s path (hereAlong seed L hm.1 path) p q hp hq⟩) hpre hd hk

/-- **`scans.20` by the per-site route**, its stop restated with the two other loops is not priced here. -/
lemma scansAt_pinned_of {k : Nat} (seed : HereSeed) (L : ∀ a ∈ openArms, HereLeaf a) (pin : PinnedOfHere)
    (site : SitePinnedAt k) (stop : RaisedAtQuote k) : ScansAt k := by
  intro i e hs hk hm
  obtain ⟨s, p, path, hpre, hd⟩ := stop i e hs hk
  exact site i s p e path (pin i s path (hereAlong seed L hm.1 path)) hpre hd hk

#print axioms leaf_of_hereLeaf
#print axioms raisedAtQuote_of
#print axioms hereSeed_of
#print axioms hereAlong
#print axioms scansAt_of
#print axioms scansAt_pinned_of

end L4YAML.Tests.Guards.PerSitePrice
