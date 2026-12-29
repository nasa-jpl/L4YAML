module

public import L4YAML.Proofs.Production.StreamAccum
public import L4YAML.Output.Events
public meta import L4YAML.Output.Events
public import L4YAML.Output.EventsIx

public meta import L4YAML.Output.EventsIx
variable {dF : L4YAML.Surface.SurfPos → Prop}

@[expose] public section Blanket

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The block-indicator escape, by CLASS and by ROUTE (DOCS items 184–203)

The off-column class is retired from the library: its actual-column witness
now comes from scanner state. The old interface is retained below as a private
adversarial control, together with its singleton-chain helper.

`block_dispatch_deferred` is `PendingNodeF.pendingFlow`'s only producer, so
R3 — row 12's β.5 deletion — is the emptying of this escape.  Its applications
have been counted since item 183 (`FlipConsumerSurface`, FOUR definitions and
~~ELEVEN~~ **NINE** applications — five and twelve before item 186, eleven
before item 209 refuted the compact class), and the count is not
the price: an escape's price is its DOMAIN, and the two are independent in both
directions (Reflection 645).

Item 184 partitioned the twelve by the branch that reaches them, in the CODE
rather than in prose, and read 9 stamp / 2 inline / 1 bare.  Item 185 measured
the NINE and found them three questions with three different prices — the
consumer splits again on the park's value pack, and the two compact sites take
a different route entirely.  Each wrapper carries its branch's own hypothesis,
so the assignment is checked by the elaborator and a class emptying is a
wrapper's deletion rather than a total drifting:

| wrapper | applications | what reaches it | what empties it |
|---|---|---|---|
| `_stamp_offcol` | **3** in 3 definitions | the park HAS a value pack, at `nv`, and the landing is at `k ≠ nv` | a reason the two indices agree — `[187]`'s `s-indent(n)` is exact.  **Item 189 (§8) paid its first domain** and **item 190 (§9) the other two sites'**: where `nv ≠ k` because the park holds TWO frames and offered the inner one, the landing now reads the outer one — from `h_vpackUp` at the landed `?`, from `h_kslotUp` at the compact one.  ~~What is left is a landing TWO frames up~~ — **item 191 (§10) paid that too**, by carrying the ancestors as a LIST instead of naming one; **item 192 (§11)** carried the list across a flow CONSTRUCT, and **item 193 (§12)** across an awaited SEQUENCE ENTRY at the landed `?` |
| `_stamp_nopack` | **3** in 3 definitions | the park carries no value pack at all, and its register is LIVE | a CARRIER: the `?` frame's value slot at the landing's column, U2's residue proper — priced at item 186 (§5), RE-priced at item 187 (§6), and its first DOMAIN paid at item 188 (§7) |
| `_stamp_compact` | **2** in 2 definitions | the fill is COMPACT, and `[189]`'s value is `s-l+block-node`, so the face cannot stand in for the stamp | the stamp, or a refutation |
| `_inline` | ~~**2** in 2 definitions~~ ~~**8**~~ **7** in 3 (items 287–288) | the mid-line indicator (`inline_residue_of_landing`) | ~~`KeyPackPunt`'s two surviving reasons (item 102)~~ — **item 286 (§3.1): five callers and seven arms** — four empty at the runtime, two a relay (item 211), the seventh accepted input its park's slot serves; since item 287 each arm applies the wrapper itself, and none is refuted in the proof yet |
| bare | **1** | `pendingFlow`'s own arm, which this escape PRODUCES | the constructor (item 35's structural note) |

**The classes OVERLAP; only the sites are partitioned.**  `_stamp_compact`'s
two sites hold the inline residue's discriminator as well, and their premise
records both — so item 184's three "classes" are three branches of the proof,
not three disjoint sets of inputs, and a wrapper's count is a count of SITES.

**What the three stamp wrappers now share** (item 185).  `scanValue`'s
`explicitValue` is a conjunction of three tests and item 125's split read two
of them, so the escape's branch was the negation of a disjunction WEAKER than
`explicitValue = true` and had nothing to spend.  With
`scanValue_stamp_of_cleared_key` supplying the third alternative the split is
total: the branch's premise IS `explicitValue = true`, the `:` is `[197]
l-block-map-explicit-value`'s own, and — since the scanner ADMITTED it —
`explicit_at_indent_of_dispatch` reads `s-indent(n)` off the same state.  Every
one of the nine sites produces that equation, so the datum a route into the `?`
frame's value slot has to land on is known present at ALL of them rather than
at the ones a reading happened to check.

**One of them WAS refutable, and item 186 spent it.**  `_stamp_nopack` stood
at four sites, the fourth being `accum_block_on_noPending`'s — which item 185
read as "in the class by construction", a virgin park having no pack to hold.
It was not in the class at all: a `noPending` park in block context is the
stream's seed (item 116 counted the constructor's eight producers and the other
seven are flow-interior), so nothing behind it has been scanned and the
explicit-key register is dead.  `noPending.h_noek` states that, the eight
producers pay it the way they pay `h_nodoc`, and the landed `:` now DECIDES its
stamp source where it used to split on it.  §5 pins the field and the family.

**The three that remain now carry a proposition of their own** (item 187).
Item 185 read this class as having none — "the field's other alternative is
`True`" — and that is true of the PACK and false of the branch: the branch
reads the explicit-key register LIVE, and `ekl_disp_none_of_park_none` carries that
reading back to the park the carrier would have to be paid at.  `_h_park` is
that fact, and it is what refutes the cheap carrier item 186 priced.  §6 pins
the re-pricing, the census that re-derives it, and the class's own inputs.

**And the first of the eight is PAID** (item 188).  The family §6 measured as
STARVED — a `?` frame whose key is a LANDED sequence — is derivable, through
the alternative of `[185]` that item 92 named and set aside: `s-l+block-node`,
where `seq-spaces(nv + 1, block-out) = nv` lets the entries sit at the frame's
OWN column.  `slotLandedSeq` is that derivation and `pendingBlock.h_kslot` now
carries the frame's value line across the landing, so the landed `:` fires
`colon_open_map_explicit` where it used to escape.  **No wrapper count moves**,
and that is the point: a payment against an escape narrows a DOMAIN, and every
instrument in this file that counts SITES is blind to it.  §7 pins the
derivation, the inhabitation of its guard, and the family at the runtime.

**And the MAPPING twin of it, where the funder was SHADOWED rather than
missing** (item 189).  The same slot filled by a landed MAPPING needs `[185]`'s
other crossing — `slotLandedMap`, at `nv + 1 ≤ k`, one column right of the
sequence's bound because `[187] l+block-mapping(n)` carries no `seq-spaces`.
But unlike the dash arm, the park the landed `?` opens ALREADY had a funder:
its own `[187]` frame, in `h_expl`.  `?⏎  ?⏎: w` holds two frames at once, at
columns 2 and 0, and the landed `:` is on the outer one — while
`explFrameValueLine` reads the two as ONE datum and prefers the park's own, so
the index offered was always the inner frame's and the consumer's `nv = k`
split correctly rejected it.  That is `_stamp_offcol`, and the shadowing is a
POLICY: swapping the two arms builds green.  Item 189 splits them at the one
place that knows the landing's column, and `_stamp_offcol` loses its first
domain.  §8 pins the bound, the composition, the family and the boundaries.

**And the COMPACT twin of THAT, where the funder was narrowed by its
PRODUCTION** (item 190).  The same two frames are reached by a same-line `-`,
which lands on the OTHER two `_stamp_offcol` sites, and item 189's payment does
not arrive there: `pendingMapValue.h_kslot` is premised on the AWAITED NODE —
`[195]`'s `s-l+block-node`, all that production admits — while a compact fill
is `[186]`'s SLOT, which no `SBlockNode` names.  One field was serving two
productions at their INTERSECTION and the `?`-headed payer had to narrow itself
to fit.  Splitting it by production (`h_explUp`) and carrying the result to the
landing (`h_kslotUp`) pays both sites; what still exits is a landing TWO frames
up, which a second field cannot reach.  §9 pins the composition, the family,
that boundary, and the four flip readings that locate the new fields against
the ones they twin.

**None of the classes that REMAIN is refutable.**  §2's family is accepted by the
scanner and read identically by PyYAML 6.0.3 at the event level; §3's is the
implicit-key pack's punt, whose own price this file pins beside it.  §4 is the
compact route, whose own family the runtime refuses at every input a sweep of
35 937 three-line programs and all 351 `yaml-test-suite` sources produced — an
emptiness that is measured, not proved, and so a refutation TARGET rather than
a refutation.

**What `_inline` costs, measured two ways that agree.**  The pack's two live
punt reasons are `KeyPackPunt.dedent` (**7** applications in 5 definitions:
both entry-pack producers twice each, and the flow open, the implicit `:` and
the props `:` once each) and `KeyPackPunt.noKeyContext` (**6** in 5: the flow
close's own pack, the routed content dispatch twice, and the same three
consumers once each).  Deleting each constructor and building breaks exactly
those applications, and `FlipConsumerSurface`'s PACK PUNT lane counts the same
rows from the elaborated environment — a narrowing patch and an environment
census, agreeing row for row.  **Item 297 deletes `dedent`**: both producers
key a fresh document at a landing whose width names no frame (items 296/297,
row 19's over-approximation), so the lane reads no `dedent` row and the
escape's inline applications are the two `noKeyContext` arms' and the dead
arm's.

`noKeyContext` has no NAMED input (item 102 left it "a frame class rather than
a construct"), which by Reflection 646 is the signature of a branch that may be
a phantom; `dedent`'s is `k:⏎  :⏎b: 2`, §3's first row.  Both are pinned below
as the boundary, not as a claim about which of the two the escape needs.

**Item 286: the class is wider than the pack's punt** — five callers hand its
two sites a stream, and the implicit-key pack's punt is two of them.  §3.1 names
the five and what the runtime says each reason stands for. -/

namespace L4YAML.Tests.Guards.BlockDeferralClasses

open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.Proofs.StreamAccum
  L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/- The old free-domain witnesses remain local to these adversarial controls.
   Production consumers now use actual marked-column coverage. -/
private lemma frameChainOneTest {P : Nat → Prop} {a : Nat} (ha : P a) : ∀ x ∈ [a], P x := by
  rintro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ha
  · exact absurd hx' List.not_mem_nil

private lemma stampOffcolTest
    (sp_start sp_X sp_scan' : SurfPos) (s' : ScannerState) {s_dis : ScannerState}
    {ns : List Nat} {k : Nat}
    (h_stream : SLYamlStream sp_start sp_X)
    (h_arm : (s'.simpleKeyAllowed = true ∧ s'.simpleKey.possible = false) ∨ 0 < sp_scan'.col)
    (hcorr : ScannerSurfCorr s' sp_scan')
    (h_nodir : s'.allowDirectives = false)
    (_h_src : ¬(s_dis.explicitKeyLine = none ∨
      (scanValueClearKey s_dis).simpleKey.possible = true ∨
      (s_dis.col : Int) ≠ s_dis.explicitKeyCol))
    (_h_indent : (s_dis.col : Int) = s_dis.currentIndent)
    (_h_ne : k ∉ ns)
    (h_nic0 : sp_scan'.col = 0 → s'.needIndentCheck = true)
    (h_live0 : s'.simpleKeyAllowed = true ∨ s'.simpleKey.possible = true)
    (h_gate : ∃ sp_g, GStar SSWhite sp_g sp_scan' ∧
        (sp_g = sp_scan' → s'.col ≠ 0 → ¬ (L4YAML.Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#'))) :
    ∃ sp_gram' sp_block' sp_flow' sp_scan',
      SLYamlStream sp_start sp_gram' ∧
      BlockStack sp_gram' sp_block' ∧
      FlowStackB sp_start 0 0 none s' 0 #[] #[] .sep sp_block' sp_flow' ∧
      PendingNode s' false sp_start sp_flow' sp_scan' ∧
      ScannerSurfCorr s' sp_scan' :=
  block_dispatch_deferred sp_start sp_X sp_scan' s' h_stream h_arm hcorr h_nodir h_nic0 h_live0 h_gate

/-! ## §1  The wrappers, pinned by APPLICATION

Each `example` applies its wrapper at the exact hypotheses the branch holds.
A wrapper that loses a premise — or gains one — fails to elaborate here, so the
class's definition cannot drift away from what the DOCS record says it is. -/

/-- The three stamp wrappers' SHARED premise, named once: item 125's split
    taken negatively, with item 185's third alternative in it, beside the
    `s-indent(n)` equation the same state then yields. -/
private def StampBranch (s_dis : ScannerState) : Prop :=
  ¬(s_dis.explicitKeyLine = none ∨
    (scanValueClearKey s_dis).simpleKey.possible = true ∨
    (s_dis.col : Int) ≠ s_dis.explicitKeyCol)

/-- …and that it is exactly what the dispatch's own admission reads
    `s-indent(n)` off.  This is the branch's residue as DATA. -/
example {s_dis s' : ScannerState}
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_dis ':' = .ok (some s'))
    (h_noflow : s_dis.inFlow = false) (h : StampBranch s_dis) :
    (s_dis.col : Int) = s_dis.currentIndent :=
  explicit_at_indent_of_dispatch h_dispatch h_noflow h

/-- The split is TOTAL: all three alternatives stamp, so the branch above is
    the complement of the stamp rather than a part of it. -/
example {s s' : ScannerState}
    (h : scanValue s = .ok s') (h_noflow : s.inFlow = false)
    (h_peek : s.peek? = some ':')
    (h_src : s.explicitKeyLine = none ∨
      (scanValueClearKey s).simpleKey.possible = true ∨
      (s.col : Int) ≠ s.explicitKeyCol) :
    s'.implicitValueLine = some s'.line :=
  scanValue_stamp_of_src h h_noflow h_peek h_src

/-- `offcol`: the frames the park holds and the landing's column, and the
    NON-MEMBERSHIP between them — `colon_open_map_explicit` fires only at a
    frame whose index the landing matches.

    **Item 192: `k ∉ ns`, not `nv ≠ k`.**  Item 185 wrote the premise against
    the one index a park could name; items 189–191 made the holding a chain,
    and the honest statement of what is left is that the landing is on NONE of
    the frames the park is standing inside. -/
example (sp_start sp_X sp_scan' : SurfPos) (s' s_dis : ScannerState)
    (ns : List Nat) (k : Nat)
    (h_stream : SLYamlStream sp_start sp_X)
    (h_arm : (s'.simpleKeyAllowed = true ∧ s'.simpleKey.possible = false) ∨ 0 < sp_scan'.col)
    (hcorr : ScannerSurfCorr s' sp_scan')
    (h_nodir : s'.allowDirectives = false)
    (h_src : StampBranch s_dis)
    (h_indent : (s_dis.col : Int) = s_dis.currentIndent)
    (h_ne : k ∉ ns)
    (h_nic0 : sp_scan'.col = 0 → s'.needIndentCheck = true)
    -- Item 293: the escape's park reads `flag ∨ live`.
    (h_live0 : s'.simpleKeyAllowed = true ∨ s'.simpleKey.possible = true)
    (h_gate : s'.col ≠ 0 → ¬(Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#')) :
    ∃ sp_gram' sp_block' sp_flow' sp_scan'',
      SLYamlStream sp_start sp_gram' ∧
      BlockStack sp_gram' sp_block' ∧
      FlowStackB sp_start 0 0 none s' 0 #[] #[] .sep sp_block' sp_flow' ∧
      PendingNode s' false sp_start sp_flow' sp_scan'' ∧
      ScannerSurfCorr s' sp_scan'' :=
  stampOffcolTest sp_start sp_X sp_scan' s' h_stream h_arm
    hcorr h_nodir h_src h_indent h_ne h_nic0 h_live0
    ⟨sp_scan', GStar.nil _, fun _ => h_gate⟩

/-- `nopack`: nothing about the pack — and, since item 187, the PARK's own
    register, read LIVE.  That is the class's proposition: it is what says the
    `?` frame is open where the pack is missing, and so what refutes the cheap
    carrier (`… ∨ explicitKeyLine = none` is false at every site here). -/
example (sp_start sp_X sp_scan' : SurfPos) (s' sc s_dis : ScannerState)
    (h_stream : SLYamlStream sp_start sp_X)
    (h_arm : (s'.simpleKeyAllowed = true ∧ s'.simpleKey.possible = false) ∨ 0 < sp_scan'.col)
    (hcorr : ScannerSurfCorr s' sp_scan')
    (h_nodir : s'.allowDirectives = false)
    (h_src : StampBranch s_dis)
    (h_indent : (s_dis.col : Int) = s_dis.currentIndent)
    (h_park : sc.explicitKeyLine ≠ none)
    (h_nic0 : sp_scan'.col = 0 → s'.needIndentCheck = true)
    -- Item 293: the escape's park reads `flag ∨ live`.
    (h_live0 : s'.simpleKeyAllowed = true ∨ s'.simpleKey.possible = true)
    (h_gate : s'.col ≠ 0 → ¬(Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#')) :
    ∃ sp_gram' sp_block' sp_flow' sp_scan'',
      SLYamlStream sp_start sp_gram' ∧
      BlockStack sp_gram' sp_block' ∧
      FlowStackB sp_start 0 0 none s' 0 #[] #[] .sep sp_block' sp_flow' ∧
      PendingNode s' false sp_start sp_flow' sp_scan'' ∧
      ScannerSurfCorr s' sp_scan'' :=
  block_dispatch_deferred_stamp_nopack sp_start sp_X sp_scan' s' h_stream h_arm
    hcorr h_nodir h_src h_indent h_park h_nic0 h_live0
    ⟨sp_scan', GStar.nil _, fun _ => h_gate⟩

/-- …and the transport that produces it at each of the three sites: the branch
    reads the register on the DISPATCH state, and the park is where a carrier
    would have to be paid. -/
example {sc s_prep : ScannerState} {c : Char}
    (h : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h0 : sc.explicitKeyLine = none) :
    (if s_prep.allowDirectives then
      { s_prep with allowDirectives := false, documentEverStarted := true }
    else s_prep).explicitKeyLine = none :=
  ekl_disp_none_of_park_none h h0

/-! ~~`compact`: the stamp branch AND the inline residue, which is what says the
    two classes overlap at these two sites.~~  **Item 209 deleted the wrapper**
    — the overlap was real and the class was empty, so what stands in its place
    is the refutation rather than a pin of its premise.  The two facts item 204
    could not spend are `pendingBlock.h_park_top` (ring 1's seventh arm) and the
    mid-line step's stack, which `preprocess_some_ssl_comments_landing` now
    carries; §28 pins both. -/


/-- The inline class's premise is `inline_residue_of_landing`'s conclusion: the
    park is off column 0 and only `s-white` stands between it and the
    indicator.  Item 287: the escape's three premises about its park are read
    off the dispatch, which every arm that applies the wrapper holds. -/
example (sp_start sp_X sp_scan' sp_park : SurfPos) {sc s_prep s' : ScannerState} (c : Char)
    (h_stream : SLYamlStream sp_start sp_X)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) c = .ok (some s'))
    (hcorr : ScannerSurfCorr s' sp_scan')
    (h_res : InlineResidue sp_park c)
    (h_gate : s'.col ≠ 0 → ¬(Proofs.ScannerCoupling.CommentOk s' ∧ s'.peek? = some '#')) :
    ∃ sp_gram' sp_block' sp_flow' sp_scan'',
      SLYamlStream sp_start sp_gram' ∧
      BlockStack sp_gram' sp_block' ∧
      FlowStackB sp_start 0 0 none s' 0 #[] #[] .sep sp_block' sp_flow' ∧
      PendingNode s' false sp_start sp_flow' sp_scan'' ∧
      ScannerSurfCorr s' sp_scan'' :=
  block_dispatch_deferred_inline sp_start sp_X sp_scan' h_stream h_preprocess h_dispatch
    hcorr h_res
    ⟨sp_scan', GStar.nil _, fun _ => h_gate⟩

/-- `InlineResidue`'s own shape, pinned: the class is about a park OFF a line
    start, which is what makes it the mid-line `:` rather than a landing. -/
example (sp : SurfPos) (c : Char) (h : InlineResidue sp c) : sp.col ≠ 0 := h.1

/-! ## §2  The stamp class's family, at the runtime

`ParkFaceCoupling` §3 pins two inputs as accepted-and-still-deferred; the rows
below say which coordinate of that shape carries the deferral.  The scanner's
verdict and BOTH pipelines' events are pinned, so a runtime move flips this
loudly. -/

private def scanPhase (input : String) : String :=
  let rec go (s : ScannerState) (fuel : Nat) : String :=
    match fuel with
    | 0 => "fuel"
    | fuel' + 1 =>
      match scanNextToken s with
      | .ok (some s') => go s' fuel'
      | .ok none =>
        match scanLoop_checkDanglingNode s with
        | .error e => s!"scan-EOF-refused {repr e}"
        | .ok () =>
          match scanLoop_checkFlowValueIndent s with
          | .ok () => "scan-accepted"
          | .error e => s!"scan-EOF-refused {repr e}"
      | .error e => s!"scan-refused {repr e}"
  go ((ScannerState.mk' input).emit .streamStart) 200

private def flat (s : String) : String :=
  String.intercalate " " ((s.splitOn "\n").filter (· ≠ ""))

private def evBoth (input : String) : String :=
  match Events.streamToEvents input, Events.streamToEventsIx input with
  | .ok a, .ok b => if a == b then flat a else s!"MISMATCH {flat a} ≠ {flat b}"
  | .error a, .error b =>
      if reprStr a == reprStr b then s!"ERR {repr a}" else s!"ERR-MISMATCH {repr a} ≠ {repr b}"
  | .ok a, .error b => s!"SPLIT ok {flat a} / err {repr b}"
  | .error a, .ok b => s!"SPLIT err {repr a} / ok {flat b}"

private def pins (input : String) : String × String := (scanPhase input, evBoth input)

-- The residue itself: a FLOW-collection explicit key whose value is a
-- same-line compact mapping.  PyYAML 6.0.3 (`yaml.parse`) reads both with the
-- same event shape.
#guard pins "? [a]\n: b: c\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ [] =VAL :a -SEQ +MAP =VAL :b =VAL :c -MAP -MAP -DOC -STR")
#guard pins "? {x: y}\n: b: c\n" == ("scan-accepted", "+STR +DOC +MAP +MAP {} =VAL :x =VAL :y -MAP +MAP =VAL :b =VAL :c -MAP -MAP -DOC -STR")

-- The same compact value at a PLAIN key, which `ParkFaceCoupling` §3 pins as a
-- face PAYER: so the deferral is not the compact fill by itself.  The props and
-- quoted keys below are measured ACCEPTED here and nothing more — which arm
-- they take is not a runtime question and this file does not claim it.
#guard pins "? a\n: b: c\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a +MAP =VAL :b =VAL :c -MAP -MAP -DOC -STR")
#guard pins "? &p a\n: b: c\n" == ("scan-accepted", "+STR +DOC +MAP =VAL &p :a +MAP =VAL :b =VAL :c -MAP -MAP -DOC -STR")
#guard pins "? \"a\"\n: b: c\n" == ("scan-accepted", "+STR +DOC +MAP =VAL \"a +MAP =VAL :b =VAL :c -MAP -MAP -DOC -STR")

-- …and the same FLOW key with the value shapes `ParkFaceCoupling` §3 pins as
-- composing (`? [a]⏎: v`) or item 96 closed (`? [1]⏎: - w`): so the deferral is
-- not the flow key by itself either.  Both coordinates together carry it.
#guard pins "? [a]\n: v\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ [] =VAL :a -SEQ =VAL :v -MAP -DOC -STR")
#guard pins "? [a]\n: - w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ [] =VAL :a -SEQ +SEQ =VAL :w -SEQ -MAP -DOC -STR")
#guard pins "? [a]\n: |\n    x\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ [] =VAL :a -SEQ =VAL |x\\n -MAP -DOC -STR")

-- The family's own width: nested and multi-element flow keys, a second entry
-- in the compact value, an indented frame, and an explicit value inside it.
#guard pins "? [a, b]\n: c: d\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ [] =VAL :a =VAL :b -SEQ +MAP =VAL :c =VAL :d -MAP -MAP -DOC -STR")
#guard pins "? [[a]]\n: b: c\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ [] +SEQ [] =VAL :a -SEQ -SEQ +MAP =VAL :b =VAL :c -MAP -MAP -DOC -STR")
#guard pins "? [a]\n: b: c\n  d: e\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ [] =VAL :a -SEQ +MAP =VAL :b =VAL :c =VAL :d =VAL :e -MAP -MAP -DOC -STR")
#guard pins "- ? [a]\n  : b: c\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP +SEQ [] =VAL :a -SEQ +MAP =VAL :b =VAL :c -MAP -MAP -SEQ -DOC -STR")
#guard pins "k:\n  ? [a]\n  : b: c\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP +SEQ [] =VAL :a -SEQ +MAP =VAL :b =VAL :c -MAP -MAP -MAP -DOC -STR")
#guard pins "? [a]\n: ? x\n  : y\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ [] =VAL :a -SEQ +MAP =VAL :x =VAL :y -MAP -MAP -DOC -STR")

-- The SAME-LINE `:` after a flow key is a different reading and not this
-- class's — the key is implicit there and the `?` entry closes empty.
#guard pins "? [a]: b\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ [] =VAL :a -SEQ =VAL :b -MAP =VAL : -MAP -DOC -STR")

/-! ## §3  The inline class, and what it is made of

Item 102 measured this class as the implicit-key pack's punt rather than a
shape of its own: the mid-line `:` composes whenever `colon_fires_implicit_key`
gets a pack.  The rows below are the punt's named input, the mid-line `:`
families that DO compose, and the one the runtime refuses outright.

The reference here is the suite, not PyYAML: `k:⏎  :⏎b: 2`'s inner entry has an
empty implicit key, and PyYAML refuses every one of those — its known `[192]`
gap, recorded at item 173, not a datum about this reading. -/

-- The dedent landing's named input (items 39/40/99; `KeyPackPunt.dedent`'s
-- until item 297) and its value twin.
#guard pins "k:\n  :\nb: 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP =VAL : =VAL : -MAP =VAL :b =VAL :2 -MAP -DOC -STR")
#guard pins "k:\n  : v\nb: 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP =VAL : =VAL :v -MAP =VAL :b =VAL :2 -MAP -DOC -STR")

-- The mid-line `:` that COMPOSES, at each frame the pack serves — the class's
-- lower boundary, and why its runtime shape is an upper bound on it.
#guard pins "a: 1\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a =VAL :1 -MAP -DOC -STR")
#guard pins "k:\n  a: 1\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP =VAL :a =VAL :1 -MAP -MAP -DOC -STR")
#guard pins "- a: 1\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP =VAL :a =VAL :1 -MAP -SEQ -DOC -STR")
#guard pins "? a\n: b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a =VAL :b -MAP -DOC -STR")
#guard pins "[1] : b\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ [] =VAL :1 -SEQ =VAL :b -MAP -DOC -STR")

-- …and the mid-line `:` the RUNTIME refuses, so no arm owes it a reading
-- (item 48's `nestedMappingOnLine`).
#guard pins "k: a: 1\n" == ("scan-refused L4YAML.ScanError.nestedMappingOnLine 0 4", "ERR L4YAML.ScanError.nestedMappingOnLine 0 4")

/-! ## §3.1  The class's domain, re-derived (item 286)

Neither of `block_dispatch_deferred_inline`'s two sites decides anything: each
spends a STREAM its caller handed down (`h_stream_fallback`), so the class is
the set of callers that hand a stream rather than a refutation.
`lake run price -- inline-class feeders` narrows that stream to `False` in the
three lemmas that take it and builds: a caller that refutes still elaborates,
and a caller that hands a stream breaks once, at the stream it hands.

| caller | park | what reaches the site through it |
|---|---|---|
| `accum_block_pending` | `pendingContent` | `colon_fires_implicit_key`'s `dedent`, `noKeyContext` and ~~`¬ possible`~~ arms — and its two crossed-break arms, vacuously; `¬ possible` **refuted at item 293**, an inline `:` finding a live key at every content park |
| `accum_block_pending` | `pendingBlockContent` | the same, through `h_generic` |
| `accum_block_pending` | `pendingProps` | `colon_fires_props_key`'s ~~`tab`,~~ `dedent` and `noKeyContext` arms — and its two crossed-break arms, vacuously; `tab` **refuted at item 289**, the reason carrying the saved key's possibility and line |
| `accum_block_pending` | `pendingMapValue` | the explicit value park whose `h_vslot` declines — the seventh arm, **refuted at item 288**: the decline is the stamp |
| `accum_block_on_pendingBlock` | — | the dedent `-`, a LANDED branch: vacuous |
| `accum_block_pending` | `pendingFlow` | the dead arm, which goes with the constructor |

Item 184 read the class as the implicit-key pack's punt, which is the first two
rows; item 211 had already found the props `:`'s three.

The runtime decides what the reasons stand for.  `census` reads every
yaml-test-suite case and the hand-written rows here at the scanner state the
consumers read: a content or property park off column 0, then a same-line `:`
dispatched as a block VALUE indicator.  Every accepted one holds a live key on
its line, and every one whose own landing popped landed on an open MAPPING
level.  So the `¬ possible` arm is empty over the corpus — item 293 refutes it —
and `dedent`'s
`FrameLevel.map w ∉ ks` is false wherever the frames cover the stack
(`preprocess_landing_mem_or_seq`); the sequence case is the `:`'s own
`trailingContent` (§8.2.1), refused in the rows below.  The props park's `tab`
input is refused too, and item 289 refutes its arm.  ~~`noKeyContext` is still the relay item 211 measured:
its one deciding production is reached only by refused input, and the rest
relay their callers' contexts.~~  Corrected at item 294 (DOCS) and item 295:
six of item 211's seven "relays" call a producer (item 212), and the content
cascade's four decisions are reached only by refused input or refuted by the
sites' own facts — but the depth-0 flow close hands `noKeyContext` too, and
three of its classes were ACCEPTED: the under-run open (`k:⏎[1]: b`), the
compact open at a `-`/`?`/`:` park (`- [1]: b`, M2N8's `? []: x`), and a
property run with a break before the bracket (`&p⏎[1]: b`).  Item 295 gives
each of their frames the landing's key route.

The seventh arm is not empty at the runtime: `? a⏎: - b` is accepted, and the
explicit value's `[185]` slot is what serves it.  The arm is the park that
declines the slot, and `h_vslot` declines it with `True`.  Narrowing that
`True` to the stamp — `sc.implicitValueLine = some sc.line`, the reason
`h_ivl` already names — breaks 8 errors in 6 declarations: the four producers
that decline (`colon_open_map`, `colon_open_map_implicit`, `colon_open_map_props`,
and `compact_open_map`'s `:` branch) and two consumers that re-read the slot
with `.imp _ id`.  Each producer pays `h_ivl` with the stamp in the same
argument list, so the arm's carrier is named and its first ring measured. -/

/-- `lake run price -- inline-class feeders`, checked from the script's side —
    the tree as it stood at item 286.  Item 287 retired the fallback the mode
    narrows, so on a later tree it says so and stops. -/
-- 2026-11-26 (actual marked-column correspondence):
-- The retired off-column and singleton witnesses are private test controls; production callers use the maintained scanner-state domain.
def expectedInlineFeeders : String :=
  "errors=6 decls=2 feeders=accum_block_on_pendingBlock/-,accum_block_pending/pendingBlockContent,accum_block_pending/pendingContent,accum_block_pending/pendingFlow,accum_block_pending/pendingMapValue,accum_block_pending/pendingProps"

/-- **Item 287: the class's sites are its arms.**  `accum_block_on_closeThenBlock`'s
    fallback merged into `h_vslot` as the caller's own reading of an inline
    residue, and the two `:` consumers take their punt as a builder, so every
    arm says what the residue at its park is: the five crossed-break arms
    refute it (`sslComments_refutes_inline_residue`) and the seven above apply
    the escape where their reason stands.  `lake run price -- inline-class arms`
    deletes the wrapper and locates every application the tree then lacks:
    eight, at the seven arms and the dead `pendingFlow` one.

    **Item 288 refutes the seventh arm**: `pendingMapValue.h_vslot` declines its
    slot with the stamp, so the value park's frameless arm is the stamped
    branch's refusal (`dispatch_refutes_sameLine`).  Seven applications are
    left, at the six arms and the dead one.

    **Item 289 refutes the props consumer's `tab`**: the reason carries the
    saved key's possibility and line, which `scanValue_tab_keyrun_ne` reads and
    both producers hold.  Six applications are left, at the five arms and the
    dead one.

    **Item 293 refutes the implicit consumer's `¬ possible`**: every content
    park carries `h_live` — an inline `:` finds a live key — so five
    applications are left, at the four arms (`dedent` and `noKeyContext` at
    both consumers) and the dead one.

    **Item 297 deletes `dedent`**: both pack exits key a fresh document at the
    landing, so the constructor has no production and its two arms go with it.
    Three applications are left, at the two `noKeyContext` arms and the dead
    one. -/
def expectedInlineArms : String :=
  "apps=3 decls=3 arms=accum_block_pending/pendingFlow,colon_fires_implicit_key/noKeyContext,colon_fires_props_key/noKeyContext"

/-- `lake run price -- inline-class census`, checked from the script's side. -/
def expectedInlineCensus : String :=
  "rows=432 accepted=371 nokey=0 popped=37 onto-map=37 onto-seq=0 off-level=0"

-- The dedent family: content after a landing that popped, then a same-line
-- `:`.  Accepted where the landing is an open mapping level…
#guard pins "- a:\n    b:\n  c: 1\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP =VAL :a +MAP =VAL :b =VAL : -MAP =VAL :c =VAL :1 -MAP -SEQ -DOC -STR")
#guard pins "- a:\n    :\n  c: 1\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP =VAL :a +MAP =VAL : =VAL : -MAP =VAL :c =VAL :1 -MAP -SEQ -DOC -STR")
#guard pins "a:\n  b:\n    c:\nd: 1\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a +MAP =VAL :b +MAP =VAL :c =VAL : -MAP -MAP =VAL :d =VAL :1 -MAP -DOC -STR")
#guard pins "a:\n  b:\n    c:\n  d: 1\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a +MAP =VAL :b +MAP =VAL :c =VAL : -MAP =VAL :d =VAL :1 -MAP -MAP -DOC -STR")
-- …refused where it is no level at all (preprocessing's own pop check)…
#guard pins "k:\n    a:\n  b: 2\n" == ("scan-refused L4YAML.ScanError.trailingContent 2 2", "ERR L4YAML.ScanError.trailingContent 2 2")
#guard pins "a:\n  b:\n    c:\n e: 1\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 1", "ERR L4YAML.ScanError.trailingContent 3 1")
-- …and refused at the `:` where it is a SEQUENCE level (§8.2.1).
#guard pins "- a:\n    :\nb: 1\n" == ("scan-refused L4YAML.ScanError.trailingContent 2 0", "ERR L4YAML.ScanError.trailingContent 2 0")

-- The props park: its `tab` arm's input is refused…
#guard pins "k:\n \t&p : 1\n" == ("scan-refused L4YAML.ScanError.tabInIndentation 1 2", "ERR L4YAML.ScanError.tabInIndentation 1 2")
-- …and its dedent twin is accepted, on an open mapping level.
#guard pins "k:\n  :\n&p : 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP =VAL : =VAL : -MAP =VAL &p : =VAL :2 -MAP -DOC -STR")

/-! ## §4  The COMPACT route, and why its family is a refutation target

`_stamp_compact`'s two sites are reached only by a `:` — the `?` arm of the
consumers' `hcv.elim` discharges `c = ':'` by `absurd`, and the `-` is handled
before the split — so the shape is a MID-LINE `:` whose dispatch state has a
live `explicitKeyLine` and stands at `explicitKeyCol`.

The register is set by the most recent `?` (or restored by the matching flow
close), so the shape wants a `?` mid-line at column c on one line and a `:`
mid-line at the SAME column on a later one.  **First reading (item 204):** every
input of that shape the measurement found was REFUSED, by §8.2.2 [197]'s own
`s-indent(n)` test — the one `explicit_at_indent_of_dispatch` reads forwards.
Two instruments agreed: a sweep of 35 937 three-line programs over a 33-fragment
line alphabet (5 186 accepted, 1 412 of them carrying a landed class-A `:`,
**zero** carrying a compact one) and all 351 `yaml-test-suite` sources (zero of
EITHER).

**Current reading (item 337).**  The stale-key hook now fires on a `-` strictly
left of the `?`'s column, so the register is DEAD before the later line's `:`
is dispatched: the `:` is an ordinary empty-key implicit value, the inputs
below are ACCEPTED (both pipelines, identical event streams), and the compact
premise is never reached (`CompactRouteCensus`: 0 of 35 937 reach it, 8 514
accepted; the 170 that moved are all `… - ? a⏎- : b`, which libyaml refuses as
`- : b` block-mapping errors — the empty-key divergence item 333 records, not
the [197] test).  The emptiness is therefore no longer a refusal measured at
the runtime; it is unreachability of the premise, and this section stays as the
boundary that documents the change: the `:` shapes that were refused and are
now accepted, beside the `?`/`-` neighbours that always were. -/

-- The compact route's own shape, at three depths: the mid-line `:` standing at
-- what USED to be a live `explicitKeyCol` (dead since item 337).  `currentIndent`
-- is the third number of the historical refusals' positions.
#guard pins "- ? a\n- : b\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP =VAL :a =VAL : -MAP +MAP =VAL : =VAL :b -MAP -SEQ -DOC -STR")
#guard pins "- ? [x]\n- : b\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP +SEQ [] =VAL :x -SEQ =VAL : -MAP +MAP =VAL : =VAL :b -MAP -SEQ -DOC -STR")
#guard pins "- - ? a\n- - : b\n" == ("scan-accepted", "+STR +DOC +SEQ +SEQ +MAP =VAL :a =VAL : -MAP -SEQ +SEQ +MAP =VAL : =VAL :b -MAP -SEQ -SEQ -DOC -STR")

-- The SAME coordinate with a `?` or a `-` instead: accepted before item 337
-- too, and neither indicator ever reaches the deferral — the historical
-- refusal above was the `:`'s.
#guard pins "- ? a\n- ? b\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP =VAL :a =VAL : -MAP +MAP =VAL :b =VAL : -MAP -SEQ -DOC -STR")
#guard pins "- ? a\n- - b\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP =VAL :a =VAL : -MAP +SEQ =VAL :b -SEQ -SEQ -DOC -STR")

-- A mid-line `:` OFF the register's column composes, which is why the class is
-- the coordinate and not the position.
#guard pins "? : a\n: b\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL : =VAL :a -MAP =VAL :b -MAP -DOC -STR")
#guard pins "? ? a\n: b\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :a =VAL : -MAP =VAL :b -MAP -DOC -STR")
#guard pins "? - a\n: b\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ =VAL :b -MAP -DOC -STR")

/-! ## §5  The site item 186 paid out, and the carrier's price for the rest

The virgin park's register face, pinned as DATA: were `h_noek` to lose its
premise or its conclusion, the `have`'s explicit type would stop elaborating. -/

example {sc : ScannerState} {sp_start sp : SurfPos}
    (h : PendingNode sc false sp_start sp sp) : True := by
  cases h with
  | noPending _ _ _ _ _ h_noek =>
    have : sc.inFlow = false → sc.explicitKeyLine = none := h_noek
    trivial
  | _ => trivial

/-! The family behind it.  A `:` landing off a virgin park is the shape the
fourth site used to defer; with the register dead the `:` takes the keyless
opener, and — since `explicitValue` is then FALSE — `scanValue`'s epilogue
STAMPS.  The stamp is visible at the runtime: a same-line block collection
after that `:` is refused (§8.2.2 [194]), which is the field's own consequence
rather than a separate reading.  A comment prefix ahead of the landing leaves
the park virgin and changes nothing; the `---` row is the MARKER park's
neighbour, parked by `pendingDocStart` rather than by this constructor, and is
here as the boundary of the family and not as a case of it. -/

#guard pins ": b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL : =VAL :b -MAP -DOC -STR")
#guard pins ":\n" == ("scan-accepted", "+STR +DOC +MAP =VAL : =VAL : -MAP -DOC -STR")
#guard pins ": - w\n" == ("scan-refused L4YAML.ScanError.sameLineBlockCollection 0 2", "ERR L4YAML.ScanError.sameLineBlockCollection 0 2")
#guard pins "# c\n: b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL : =VAL :b -MAP -DOC -STR")
#guard pins "%YAML 1.2\n---\n: b\n" == ("scan-accepted", "+STR +DOC --- +MAP =VAL : =VAL :b -MAP -DOC -STR")

-- The other two indicators off the same park, which never read the register.
#guard pins "- a\n" == ("scan-accepted", "+STR +DOC +SEQ =VAL :a -SEQ -DOC -STR")
#guard pins "? a\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a =VAL : -MAP -DOC -STR")

/-! **What the three remaining sites cost, measured rather than guessed.**  The
carrier they want is the `?` frame's value slot, and the instrument item 186
priced it with is a NARROWING patch: replace the pack field's `∨ True` with
`∨ sc.explicitKeyLine = none` and build.  Three fields, three builds of ~30 s,
**29 errors**: `pendingBlock.h_kslot` 7 (in `accum_block_on_noPending`,
`…_closeThenBlock` ×2, `…_pendingBlock` ×3, `…_pendingBlockContent`),
`pendingBlockContent.h_kslot` 6 (`accum_content_on_pendingBlock_indented` ×3,
`accum_content_pending` ×3), `pendingContent.h_vpack` 10
(`content_dispatch_routed` ×2, `accum_content_on_pendingMapValue_indented` ×3,
`accum_content_pending` ×5), plus `flowVPack_of_close` to re-type and four
transport sites at the two dispatchers.

~~So the carrier is an invariant strengthening across the park producers, and
that is its price: 23 payments across 8 definitions.~~  **Item 187 measured the
price and it is neither the number nor the shape** — §6 carries the correction
and the instrument that produced it. -/

/-! ## §6  The carrier RE-PRICED, and the class's own inputs (item 187)

Item 186's 29 errors are the FIRST RING of a closure, not a bill.  Two
measurements say so, and both are re-derivable.

**The instrument.**  Pay two of the 29 — one `-` site and one content site —
with the transports that already exist (`dispatchContent_preserves_explicitKeyLine`,
`scanBlockEntry_preserves_explicitKey` through `dispatchBlockIndicators_dash_scan`,
both under `ExplicitKeyCoupling`) and rebuild.  Neither discharges: the
`Or.inr` they thread has type `True`, because the pack is RESTATED at the
consumer lemmas' own signatures and fed by four MORE punting fields.  So a
site count over one ring under-prices, and the census that re-derives the
carrier's surface is the pack's own tail —

    grep 'SLYamlStream sp_start sp_v) ∨ True)' StreamAccum.lean

reads **31 punt alternatives across 16 declarations**, of which **8 are
constructor fields** (`pendingContent.h_vpack`, `pendingProps.h_kslot` and
`h_kslotE`, `pendingBlockContent.h_kslot`, `pendingBlock.h_kslot`,
`pendingMapValue.h_expl`, `h_vslot` and `h_kslot`) and 23 are restatements on
`flowVPack_of_close`, `explFrameValueLine`, `flowKeyRoute_of_open`,
`entryKeyPack_of_dispatch`, `entryPropsKeyPack_of_dispatch` and the five
consumers.  A number no instrument can re-derive is a guess; this one is one
grep whose pattern is the proposition itself.

The command lives HERE and not in the file it searches, because it read **32**
the first time: a pattern quoted inside its own search space becomes one of its
own hits, and the thirty-second match was the sentence recording the
thirty-one.  `StreamAccum`'s docstring therefore names this section instead of
repeating the pattern.

**And the register is the wrong carrier, not merely an expensive one.**  §1's
`_h_park` states why: at every site in this class the branch reads
`explicitKeyLine ≠ none`, and `ekl_disp_none_of_park_none` carries that reading back to
the park.  So `… ∨ sc.explicitKeyLine = none` is FALSE wherever the class
stands; narrowing the punt relocates the obligation onto the producers rather
than discharging it, and there it is the PACK that must be paid.

**The class's inputs, and they are STARVED rather than false.**  A `?` frame
whose KEY is filled by a LANDED block indicator — the seq-spaces alternative of
`[188]`'s `s-l+block-indented`, which `accum_block_on_closeThenBlock`'s dash arm
punted in as many words — is accepted, and its `:` is class A with the register
LIVE.  The parser reads the sequence as the frame's key, so the production the
pack asks for EXISTS; what was missing is the derivation, and the datum for it
was already at that arm in `h_vslot`'s inner pack.  Item 188 wrote it; §7.

The rows below pin the family at the scanner and at both event pipelines, and
`classAReg` pins the register the branch reads — `(explicitKeyLine,
explicitKeyCol, col)` at the first class-A `:`, or `none` where there is no such
dispatch.  The last four rows are the NEGATIVE control: a reader that answered
`some` everywhere would pin nothing. -/

/-- The explicit-key register at the FIRST class-A `:` dispatch, read exactly as
    the escape's branch reads it (item 125's three alternatives, all refuted). -/
private def classAReg (input : String) : Option (Option Nat × Int × Nat) :=
  let rec go (s : ScannerState) (fuel : Nat) : Option (Option Nat × Int × Nat) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match scanNextToken_preprocess s with
      | .ok (some (s_prep, c)) =>
        let s_dis := if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep
        if c == ':' && !s_dis.inFlow && s_dis.explicitKeyLine != none
            && !(scanValueClearKey s_dis).simpleKey.possible
            && (s_dis.col : Int) == s_dis.explicitKeyCol then
          some (s_dis.explicitKeyLine, s_dis.explicitKeyCol, s_dis.col)
        else
          match scanNextToken s with
          | .ok (some s') => go s' fuel'
          | _ => none
      | _ => none
  go ((ScannerState.mk' input).emit .streamStart) 200

-- The seq-spaces KEY of an explicit frame: the `-` LANDS, so the fill is not
-- compact ~~and the frame's value line stays with the deferral~~ — item 188
-- derives it through `[185]`'s OTHER alternative and these five rows are paid
-- (§7).  They stay here because they are also the register's own family.
#guard pins "?\n-\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL : -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- a\n: - w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ +SEQ =VAL :w -SEQ -MAP -DOC -STR")
#guard pins "?\n- a\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ =VAL :w -MAP -DOC -STR")

-- The COMPACT fill at the same coordinate, whose pack was already paid
-- (`compact_open_map`) — ~~so the deferral is the LANDING, not the
-- sequence~~.  Item 188: it was the landing, and the landing is paid now;
-- this row is the twin the derivation was modeled on.
#guard pins "? -\n: - w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL : -SEQ +SEQ =VAL :w -SEQ -MAP -DOC -STR")

-- The props ride at an indented landing — `content_dispatch_routed`'s own
-- fresh punt standing in front of a class-A `:`.
#guard pins "?\n  &p a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL &p :a =VAL :w -MAP -DOC -STR")

-- …and the same ride at column 0, which §9.2 REFUSES at the landing: the
-- dispatch is reached, so the register reads the same, but no production is
-- owed.  That is the boundary of the family, not a case of it.
#guard pins "?\na\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 0", "ERR L4YAML.ScanError.invalidBareDocument 1 0")

-- The register the branch reads: LIVE at the frame's own column, at every row.
#guard classAReg "?\n-\n: w\n" == some (some 0, 0, 0)
#guard classAReg "?\n- a\n: w\n" == some (some 0, 0, 0)
#guard classAReg "?\n- a\n: - w\n" == some (some 0, 0, 0)
#guard classAReg "?\n- a\n- b\n: w\n" == some (some 0, 0, 0)
#guard classAReg "?\n  - a\n: w\n" == some (some 0, 0, 0)
#guard classAReg "? -\n: - w\n" == some (some 0, 0, 0)
#guard classAReg "?\n  &p a\n: w\n" == some (some 0, 0, 0)
-- Item 333: the sibling `a` at the `?`'s column ends the register in
-- preprocessing, so the `:` below reads it DEAD and the row leaves class A.
#guard classAReg "?\na\n: w\n" == none
-- Item 301: the row above reads the register at a `:` the scanner then REFUSES
-- (`invalidBareDocument 1 0` — a plain scalar at the frame's own column); the
-- register family is not the accepted family.  §30.
#guard pins "?\na\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 0", "ERR L4YAML.ScanError.invalidBareDocument 1 0")

-- The NEGATIVE control: no `?` frame, a `:` off the frame's column, and §3's
-- dedent input — all three read `none`, so the rows above are a reading and
-- not a constant.  The last is `? a⏎: b`, which IS class A: the discriminator
-- is the frame, not the landing's shape.
#guard classAReg "a: 1\n" == none
#guard classAReg "? a: b\n" == none
#guard classAReg "k:\n  :\nb: 2\n" == none
#guard classAReg "? a\n: b\n" == some (some 0, 0, 0)

/-! ## §7  The starved family, DERIVED (item 188)

§6 named the carrier: `[185] s-l+block-indented`'s `s-l+block-node`
alternative, filled by the collection a LANDED `-` opens.  It is one lemma.

**What the `-1` buys.**  `SBlockIndented.node` crosses to `SBlockNode (nv + 1)`
(item 179's shift), and `seq-spaces(nv + 1, block-out) = nv` — so `[183]`'s
auto-detected `m` may be ZERO and the entries may sit at the frame's OWN
column.  That is the whole of `?⏎-⏎: w`: a `?` at column 0 and a `-` at column
0.  The block-IN reading has no such case (`seq-spaces(n, block-in) = n`, so
`nestedBlockSeq` needs `m` to cover the gap), which is why the compact
alternative item 92 paid could not serve a landing and why this is a second
lemma rather than a reuse. -/

example {sp sp₂ sp' : SurfPos} (h_ssl : SSLComments sp sp₂)
    (h_entries : SBlockSeqEntries 0 sp₂ sp') :
    SBlockIndented 0 .blockOut sp sp' :=
  slotLandedSeq (Nat.le_refl 0) h_ssl h_entries

/-- …and at an INDENTED landing, which is the same lemma's `0 < m`
    (`?⏎  - a⏎: w`, `- ?⏎  - a⏎  : w`). -/
example {sp sp₂ sp' : SurfPos} (h_ssl : SSLComments sp sp₂)
    (h_entries : SBlockSeqEntries 2 sp₂ sp') :
    SBlockIndented 0 .blockOut sp sp' :=
  slotLandedSeq (by omega) h_ssl h_entries

/-! **The guard, INHABITED.**  A derivation nothing can reach is not a payment
(§9 — force inhabitation before pricing proofs about a definition), and what
the dash arm's payment reads is the closed park's `h_vslot` with a REAL inner
pack.  Exactly one park can hand it one: `pendingMapValue` on its explicit
branch, whose `h_expl` is the `?` frame's own route.  The composition below is
`accum_block_pending`'s, stated with **no `∨ True` anywhere in the
conclusion** — so it cannot be satisfied by punting. -/

example {sp_start sp_scan sp_q : SurfPos} {nmv : Nat}
    (h_qlit : GLit '?' sp_q sp_scan)
    (route : ∀ sp_v : SurfPos, SBlockMapEntry nmv sp_q sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail nmv sp_v sp_e →
      DocStream dF sp_start sp_e) :
    ∀ sp_m : SurfPos, SBlockIndented nmv .blockOut sp_scan sp_m →
    ∀ sp_i sp_c : SurfPos, SIndent nmv sp_m sp_i → GLit ':' sp_i sp_c →
    ∀ sp_v : SurfPos, SBlockIndented nmv .blockOut sp_c sp_v →
    ResumeFrames (DocStream dF sp_start) [FrameLevel.map nmv] sp_v :=
  fun sp_m h_key sp_i sp_c h_iv h_lit sp_v h_sbi =>
    ResumeFrames.one (route sp_v (SBlockMapEntry.explicit nmv sp_q sp_scan sp_m sp_i sp_c sp_v
      h_qlit h_key h_iv h_lit h_sbi))

/-! …and the two composed: the frame's route, across the landed sequence, is
the value-line pack `pendingBlock.h_kslot` carries.  This is the payment at
`accum_block_on_closeThenBlock`'s dash arm, re-derived here from its own
hypotheses — again with no punt alternative in the conclusion. -/

example {sp_start sp_scan sp_mid sp_i0 sp_scan' sp_q : SurfPos} {nv k : Nat}
    (hnk : nv ≤ k) (h_ssl : SSLComments sp_scan sp_mid)
    (h_ind : SIndent k sp_mid sp_i0) (h_dash : GLit '-' sp_i0 sp_scan')
    (h_gnot : GNot SNsChar sp_scan')
    (h_qlit : GLit '?' sp_q sp_scan)
    (route : ∀ sp_v : SurfPos, SBlockMapEntry nv sp_q sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail nv sp_v sp_e →
      DocStream dF sp_start sp_e) :
    ∀ sp_m : SurfPos, SBlockIndented k .blockIn sp_scan' sp_m →
    ∀ sp_e : SurfPos, SCompactSeqTail k sp_m sp_e →
    ∀ sp_i sp_c : SurfPos, SIndent nv sp_e sp_i → GLit ':' sp_i sp_c →
    ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
    ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v :=
  fun _ h_indented sp_e h_tail sp_i sp_c h_iv h_lit sp_v h_sbi =>
    ResumeFrames.one (route sp_v (SBlockMapEntry.explicit nv sp_q sp_scan sp_e sp_i sp_c sp_v
      h_qlit
      (slotLandedSeq hnk h_ssl
        (Proofs.NodeProduction.SBlockSeqEntries_of_compactTail
          h_ind h_dash h_gnot h_indented h_tail))
      h_iv h_lit h_sbi))

/-! **The family, at the runtime.**  §6's five rows are the ones the derivation
was written for; these five extend the shapes it has to cover — a nested
collection, a frame at a NON-ZERO index (`nv = 2`, twice), a second frame after
the first, and a sibling entry after the frame's value.  The `-SEQ` immediately
before the frame's `=VAL :w` is the sequence being read AS the key, which is
the reading the pack asserts.  These rows pin the RUNTIME: which of them the
payment reaches depends on the route field each park carries, and no event
string can say that. -/

#guard pins "?\n-\n  - b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL :b -SEQ -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "a:\n  ?\n  - x\n  : w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a +MAP +SEQ =VAL :x -SEQ =VAL :w -MAP -MAP -DOC -STR")
#guard pins "- ?\n  - a\n  : w\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP +SEQ =VAL :a -SEQ =VAL :w -MAP -SEQ -DOC -STR")
#guard pins "?\n- a\n?\n- b\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ =VAL : +SEQ =VAL :b -SEQ =VAL : -MAP -DOC -STR")
#guard pins "?\n- a\n: w\nx: 1\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ =VAL :w =VAL :x =VAL :1 -MAP -DOC -STR")

/-! **The family's BOUNDARY, and it is the scanner's rather than the proof's.**
A landing LEFT of the frame is refused outright, so `nv ≤ k`'s failing side has
no input here to serve; and a frame whose key slot is already FILLED on the
`?` line takes no landed sequence at all.  Neither is a case the derivation
declines — they never reach it. -/

#guard pins "a:\n  ?\n- x\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 2 0", "ERR L4YAML.ScanError.invalidBareDocument 2 0")
#guard pins "? k\n- a\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 0", "ERR L4YAML.ScanError.invalidBareDocument 1 0")

/-! **The MAPPING twin, named** ~~and NOT paid~~ — **paid at item 189, §8**.  The
same slot filled by a landed MAPPING is a different input class, and the
runtime splits it where the sequence's does not: at column 0 the frame closes
empty and the map is a sibling (`?⏎k: v⏎: w` reads `=VAL : =VAL :` then
`k: v`), while INDENTED it IS the key (`?⏎  k: v⏎: w` reads
`+MAP +MAP … -MAP =VAL :w`).  So the twin exists but only above the frame's
column — `[185]`'s `blockMap` alternative, where `l+block-mapping(n)` has no
`seq-spaces` and cannot reach down a column.  That asymmetry is the whole
reason the sequence needed its own lemma, and it is why the twin is a separate
item rather than a generalization of this one. -/

#guard pins "?\nk: v\n: w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL : =VAL : =VAL :k =VAL :v =VAL : =VAL :w -MAP -DOC -STR")
#guard pins "?\n  k: v\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k =VAL :v -MAP =VAL :w -MAP -DOC -STR")

/-! **And what the SITE instrument says — measured on both sides of the
payment.**  Delete `pendingBlock.h_kslot`'s `∨ True` and build, at `f0adfcc8`
and at this commit:

| | sites | declarations | errors |
|---|---|---|---|
| before item 188 | **11** | **7** | **21** |
| after item 188 | **11** | **7** | **24** |

Same eleven sites both times (`accum_flow_open_depth0` ×2,
`accum_block_on_noPending`, `accum_block_on_closeThenBlock` ×2,
`…_pendingBlockContent`, `…_pendingBlock` ×3, `accum_block_pending`,
`accum_content_pending`), because a CONDITIONAL payment is still a site the
flip breaks — its punt fallback survives.  And the error count moved **three
the wrong way**: a bare `Or.inr trivial` costs one error, the `match` that
replaced it costs four.

So the instrument that priced item 186 is worse than blind to item 188 — it
reports the payment as a regression.  That is §9's rule read from the other
side: **a count of sites is blind to a domain, and a count of errors is not
even monotone in it.**  What moved is one producer's arm, and the evidence for
it is the three examples above and the rows beside them, not this table. -/

/-! ## §8  The MAPPING twin, PAID — and the funder that was shadowed (item 189)

§7 left the twin named and unpaid, on the reading that it is a separate
production.  It is: `[185]`'s `s-l+block-node` alternative crosses to
`SBlockNode (nv + 1)` for the mapping exactly as for the sequence, but `[187]
l+block-mapping(n)` is opened at `n + m` with NO `seq-spaces` in front of it —
that function belongs to `[183]` alone.  So the entries start at `nv + 1` and
the side condition is `nv + 1 ≤ k`, **one column right of `slotLandedSeq`'s
`nv ≤ k`**, and the runtime draws the same line: `?⏎  ?⏎: w` nests, `?⏎?⏎: w`
fuses the two `?`s into ONE entry.

The two bounds at the frame's own column, which is where they differ: -/

example : (0 : Nat) ≤ 0 := Nat.le_refl 0
example : ¬ ((0 : Nat) + 1 ≤ 0) := by omega

example {sp sp₂ sp' : SurfPos} (h_ssl : SSLComments sp sp₂)
    (h_entries : SBlockMapEntries 1 sp₂ sp') :
    SBlockIndented 0 .blockOut sp sp' :=
  slotLandedMap (Nat.le_refl 1) h_ssl h_entries

/-- …and at the measured landing, `?⏎  ?⏎: w`'s `nv = 0, k = 2`. -/
example {sp sp₂ sp' : SurfPos} (h_ssl : SSLComments sp sp₂)
    (h_entries : SBlockMapEntries 2 sp₂ sp') :
    SBlockIndented 0 .blockOut sp sp' :=
  slotLandedMap (by omega) h_ssl h_entries

/-! **What had to move for the twin to land, and it was not a production.**
The landed `?` opens a park that carries its OWN `[187]` frame in `h_expl`, so
unlike item 188's dash arm there was already a funder in place — at the WRONG
index.  `?⏎  ?⏎: w` has two frames open at once, the inner `?` at column 2 and
the outer at 0, and the landed `:` is on the outer one; `explFrameValueLine`
read the park's two funders as ONE datum (`h_expl` first, `h_kslot` only as its
`Or.inr` fallback), so the index offered was always the inner frame's and the
consumer's `nv = k` split correctly rejected it — item 185's `_stamp_offcol`.

That the shadowing was a POLICY and not a constraint is machine-checked rather
than argued: swapping `explFrameValueLine`'s two arms (take `h_kslot` first,
`h_expl` as the fallback) builds **green, 0 errors**, so every consumer accepts
either funder.  Item 189 therefore splits them at the one place that knows the
landing's column — `accum_block_on_closeThenBlock`, which now takes `h_vpackUp`
beside `h_vpack` and tries the park's own pack at `k` first and the frame above
it second.

**The composition, with no `∨ True` in the conclusion.**  The landed `?`'s
entry, folded into the outer frame's key slot through `slotLandedMap`, is the
value-line pack `pendingMapValue.h_kslot` carries — `question_open_map`'s
payment re-derived here from its own hypotheses. -/

example {sp_start sp_scan sp_mid sp_ind sp_scan' sp_q : SurfPos} {nv k : Nat}
    (hnk : nv + 1 ≤ k) (h_ssl : SSLComments sp_scan sp_mid)
    (h_ind : SIndent k sp_mid sp_ind) (h_qlit : GLit '?' sp_ind sp_scan')
    (h_qlit0 : GLit '?' sp_q sp_scan)
    (route : ∀ sp_v : SurfPos, SBlockMapEntry nv sp_q sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail nv sp_v sp_e →
      DocStream dF sp_start sp_e) :
    ∀ sp_m : SurfPos, SBlockNode (k + 1) .blockIn sp_scan' sp_m →
    ∀ sp_i sp_c : SurfPos, SIndent nv sp_m sp_i → GLit ':' sp_i sp_c →
    ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
    ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v :=
  fun sp_m h_node sp_i sp_c h_iv h_clit sp_v h_sbi =>
    ResumeFrames.one (route sp_v (SBlockMapEntry.explicit nv sp_q sp_scan sp_m sp_i sp_c sp_v
      h_qlit0
      (slotLandedMap hnk h_ssl
        (SBlockMapEntries.single k sp_mid sp_ind sp_m h_ind
          (SBlockMapEntry.explicitEmpty k sp_ind sp_scan' sp_m h_qlit
            (SBlockIndented.node k .blockOut sp_scan' sp_m
              (Proofs.NodeProduction.SBlockNode_blockIn_to_blockOut h_node)))))
      h_iv h_clit h_sbi))

/-! **The family, at the runtime.**  The `?` route and the implicit-key route
both reach the indented mapping; the two-entry key is the `SCompactMapTail`
shape the park's own resume face carries rather than this field's. -/

#guard pins "?\n  ?\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL : =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :a =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ? a\n  : b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :a =VAL :b -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ? a\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :a =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! **The boundaries, and both are the scanner's.**  At the frame's own column
the two `?`s FUSE rather than nest, so `nv + 1 ≤ k`'s failing side has no input
to serve; a `:` strictly inside the frame is refused outright, which is why
only the `?` opener of `indicator_open_map` can spend the new carrier; and a
frame whose key slot is already filled on the `?` line takes no landed mapping
(the `?` there is read as plain-scalar continuation, not an indicator). -/

#guard pins "?\n?\n: w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL : =VAL :w -MAP -DOC -STR")
-- item 826: the `:` behind the empty `?` opens a mapping on the empty key
#guard pins "?\n  : a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL : =VAL :a -MAP =VAL :w -MAP -DOC -STR")
#guard pins "? k\n  ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k ? a =VAL :w -MAP -DOC -STR")

/-! **And the SITE instrument again, on the field this item pays.**  Delete
`pendingMapValue.h_kslot`'s `∨ True` and build, at `3a0e4a33` and at this
commit:

| | declarations | errors |
|---|---|---|
| before item 189 | **9** | **14** |
| after item 189 | **9** | **17** |

The same nine both times (`question_open_map`, `colon_open_map`,
`colon_open_map_explicit`, `colon_open_map_implicit`, `colon_open_map_props`,
`compact_open_map`, `accum_block_pending`, `accum_content_pending`,
`accum_flow_open_depth0`), and the errors up three — `question_open_map` alone
goes 1 → 3 because a `match` costs more to break than an `Or.inr trivial`.

Item 188 found that on `pendingBlock.h_kslot` and called it a warning; item 189
ran it on a DIFFERENT field and got the same shape, so it is the instrument's
behavior and not that payment's accident.  **A punt count is a count of
producers, not of inputs**, and a producer that pays conditionally is still a
producer the flip breaks. -/

/-! ## §9  The COMPACT twin, and a funder narrowed by its PRODUCTION (item 190)

§8 paid the shape of `_stamp_offcol` where the park's two frames are reached by
a LANDED `?`.  The same two frames are reached by a COMPACT one, and there the
payment of §8 does not arrive — measured first, at the runtime:

| input | events | which frame the landed `:` is on |
|---|---|---|
| `? - a⏎: - w` | `+MAP +SEQ =VAL :a -SEQ +SEQ =VAL :w -SEQ -MAP` | the park's OWN — item 92's `h_kslot`, unchanged |
| `?⏎  ? -⏎: w` | `+MAP +MAP +SEQ =VAL : -SEQ =VAL : -MAP =VAL :w -MAP` | **one frame UP** — `_stamp_offcol` until this item |
| `?⏎  ? - a⏎: w` | `+MAP +MAP +SEQ =VAL :a -SEQ =VAL : -MAP =VAL :w -MAP` | the same, with the entry's content arrived |

**And the funder was there, at the wrong PRODUCTION.**  Item 189 gave the park
the outer frame's line in `pendingMapValue.h_kslot`, whose premise is the
AWAITED NODE: `SBlockNode (n + 1) .blockIn`, which is what `[195]
c-l-block-map-implicit-value` admits and all it admits.  What fills the inner
`?`'s key here is `[186]`'s SLOT — `[185] s-l+block-indented`, whose
`ns-l-compact-sequence` alternative has no `SBlockNode` to name it at all.  So
one field was serving two productions and was typed at their INTERSECTION, and
the `?`-headed payer had to narrow itself (`SBlockIndented.node`) to fit.  That
is not the item-189 shadowing again: nothing preferred the wrong funder here,
the right one could not be STATED.  `h_explUp` is the field split out by
production — `h_expl`'s twin, the entry route composed against the line of the
entry the park stands inside — and it carries its own `?` literal so a consumer
holding a slot fill can build `[188]`'s `explicitEmpty` from it.

The composition, end to end, with no `∨ True` in the conclusion: -/

/-- The inner `?` at `nv` heads `[187]`'s entry; the compact `-` fills its key
    slot at `nv + 1 + m`; the entry closes EMPTY around that fill — `[188]`'s
    `explicitEmpty`, the `e-node` value the inner frame never got — and the
    OUTER entry's value line follows at `nvU`.  This is `pendingBlock.h_kslotUp`
    as the inline arm builds it, with `h_explUp`'s payment inlined. -/
example {nv m nvU : Nat}
    {sp_start sp_q sp_scan sp_sc sp_scan' sp_m sp_e sp_i sp_c sp_v : SurfPos}
    (h_qlit : GLit '?' sp_q sp_scan)
    (up : ∀ sp_w : SurfPos, SBlockMapEntry nv sp_q sp_w →
      ∀ sp_i sp_c : SurfPos, SIndent nvU sp_w sp_i → GLit ':' sp_i sp_c →
      ∀ sp_x : SurfPos, SBlockIndented nvU .blockOut sp_c sp_x →
      SLYamlStream sp_start sp_x)
    (h_ind : SIndent m sp_scan sp_sc)
    (h_dash : GLit '-' sp_sc sp_scan') (h_gnot : GNot SNsChar sp_scan')
    (h_bi : SBlockIndented (nv + 1 + m) .blockIn sp_scan' sp_m)
    (h_tail : SCompactSeqTail (nv + 1 + m) sp_m sp_e)
    (h_iv : SIndent nvU sp_e sp_i) (h_lit : GLit ':' sp_i sp_c)
    (h_sbi : SBlockIndented nvU .blockOut sp_c sp_v) :
    SLYamlStream sp_start sp_v :=
  up sp_e
    (SBlockMapEntry.explicitEmpty nv sp_q sp_scan sp_e h_qlit
      (SBlockIndented.compactSeq nv .blockOut m sp_scan sp_sc sp_e h_ind
        (SCompactSeq.mk (nv + 1 + m) sp_sc sp_scan' sp_m sp_e
          h_dash h_gnot h_bi h_tail)))
    sp_i sp_c h_iv h_lit sp_v h_sbi

/-! **The family, at the runtime.**  Both lanes of the escape's two remaining
`_stamp_offcol` sites — the awaited entry (`accum_block_on_pendingBlock`) and
the entry with content (`accum_block_on_pendingBlockContent`) — and the four
relays that carry the field onto the parks a sibling or a nested collection
opens. -/

#guard pins "?\n  ? -\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL : -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ? - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "? ? -\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL : -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ? - a\n    - b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a =VAL :b -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ? - - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ +SEQ =VAL :a -SEQ -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n  - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! **The boundary, and it is the payment's own shape rather than the
runtime's.**  A second field names ONE frame above the park, so a landing TWO
frames up is still off-column — and the runtime has that input.  Both of the
following are accepted; the first is paid by this item and the second is
~~what `_stamp_offcol` still covers~~ — **§10 pays it**; the sentence stands as
written because naming where a LIST would be needed is what made item 191
cheap. -/

#guard pins "?\n  ?\n    ? -\n  : v\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ =VAL : -SEQ =VAL : -MAP =VAL :v -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ? -\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ =VAL : -SEQ =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! …and at the frame's OWN column the two `?`s fuse rather than nest, so the
single-frame reading is all there is and nothing about it moves: -/

#guard pins "?\n? -\n: w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL : =VAL : +SEQ =VAL : -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "? - a\n: - w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ +SEQ =VAL :w -SEQ -MAP -DOC -STR")

/-! **The SITE instrument, on both new fields and on the one each twins.**
Delete the field's `∨ True` and build, all four readings taken at this commit
so the pairs are comparable:

| field | declarations | errors |
|---|---|---|
| `pendingMapValue.h_kslot` (item 189's) | 9 | 17 |
| `pendingMapValue.h_explUp` (new) | **7** | **9** |
| `pendingBlock.h_kslot` (item 92's) | 7 | 24 |
| `pendingBlock.h_kslotUp` (new) | **6** | **22** |

Each twin's surface is strictly SMALLER than the field it twins, and in the
`pendingBlock` pair the difference is exactly one declaration —
`accum_flow_open_depth0`, the flow-open relay, which reads `h_kslot` and which
item 190 did not thread.  That is the instrument answering a question the site
counts cannot: the new field is not yet everywhere its twin is, and the missing
place is named rather than guessed.

The escape's own wrapper counts do not move — `_stamp_offcol` is still 3 sites
in 3 definitions — for the reason items 188 and 189 both recorded: a payment
against an escape narrows a DOMAIN, and every instrument in this file that
counts SITES is blind to it. -/


/-! ## §10  The chain, and a payment that did not COMPOSE (item 191)

§9 closed with a boundary it named for itself: a field that reaches ONE frame
above the park leaves a landing TWO frames up in the escape.  Measured first,
the family is not a single input but a ladder, and it does not stop:

| input | events | where the landed `:` is |
|---|---|---|
| `?⏎  ? -⏎: w` | `+MAP +MAP +SEQ =VAL : -SEQ =VAL : -MAP =VAL :w -MAP` | ONE frame up — item 190 |
| `?⏎  ?⏎    ? -⏎  : v⏎: w` | `… =VAL : -MAP =VAL :v -MAP =VAL :w -MAP` | one frame up, with a third frame open above it |
| `?⏎  ?⏎    ? -⏎: w` | `… =VAL : -MAP =VAL : -MAP =VAL :w -MAP` | **TWO** frames up |
| `?⏎  ?⏎    ?⏎      ? -⏎: w` | `… =VAL : -MAP =VAL : -MAP =VAL : -MAP =VAL :w -MAP` | **THREE** |
| `?⏎  ?⏎    ?⏎      ?⏎        ? -⏎: w` | one `-MAP` deeper again | **FOUR** |

**And the obstacle was none of the three this series has met.**  Item 188's was
a MISSING carrier, item 189's a SHADOWED one, item 190's a funder that could not
be STATED.  Here the field's own TYPE already admitted any ancestor — item 190
wrote `∃ nv` and never tied `nv` to the nearest frame — so nothing about the
statement was wrong.  What did not happen was the PAYMENT: at a landed `?` the
crossing composed the closed park's own frame and dropped what that park was
already holding above it, so the chain restarted at every level and only ever
had one link.  **A relay that does not compose is its own diagnosis**, and it is
the cheapest of the four: no production, no new premise, one `::`.

The reason it is cheap is worth stating, because it is what a price should have
been read off in advance.  The crossing is `slotLandedMap`, whose side condition
`nv + 1 ≤ k` reads the PARK's index against the LANDING's; it says nothing about
which ancestor's `:` line is owed after the fill.  So one term carries every
ancestor at once and the list needs no per-element bound — `slotChainMap` is
that observation with a name, and it is what the `?` landing now spends. -/

/-- **The chain BUILT, two `?` landings deep, through the pipeline's own
    `slotChainMap`.**  The root frame's line crosses into the park the middle
    `?` opens (a one-element list — item 189's step); that park's slot re-reads
    it through `[188]`'s `explicitEmpty`, which is what `h_vslot`'s eighth
    component carries; and the second landing CONSES its own frame onto it.
    Item 190's payment is this term with the second branch deleted. -/
example {n₀ n₁ n₂ : Nat}
    {sp_start sp_scan₀ sp_mid₁ sp_q₁ sp_scan₁ sp_mid₂ sp_q₂ : SurfPos}
    (hle₁ : n₀ + 1 ≤ n₁) (hle₂ : n₁ + 1 ≤ n₂)
    (hkv₀ : ∀ sp_m : SurfPos, SBlockIndented n₀ .blockOut sp_scan₀ sp_m →
      ExplValueLine dF sp_start n₀ sp_m)
    (h_ssl₁ : SSLComments sp_scan₀ sp_mid₁) (h_ind₁ : SIndent n₁ sp_mid₁ sp_q₁)
    (h_q₁ : GLit '?' sp_q₁ sp_scan₁)
    (hkv₁ : ∀ sp_m : SurfPos, SBlockIndented n₁ .blockOut sp_scan₁ sp_m →
      ExplValueLine dF sp_start n₁ sp_m)
    (h_ssl₂ : SSLComments sp_scan₁ sp_mid₂) (h_ind₂ : SIndent n₂ sp_mid₂ sp_q₂) :
    ∀ nv ∈ [n₁, n₀], ∀ sp_v : SurfPos, SBlockMapEntry n₂ sp_q₂ sp_v →
      ExplValueLine dF sp_start nv sp_v :=
  have chain₁ : ∀ nv ∈ [n₀], ∀ sp_v : SurfPos, SBlockMapEntry n₁ sp_q₁ sp_v →
      ExplValueLine dF sp_start nv sp_v :=
    slotChainMap hle₁ h_ssl₁ h_ind₁ (by
      rintro nvX hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hkv₀
      · exact absurd hmem' (List.not_mem_nil))
  have slot₁ : ∀ nv ∈ [n₀], ∀ sp_m : SurfPos,
      SBlockIndented n₁ .blockOut sp_scan₁ sp_m → ExplValueLine dF sp_start nv sp_m :=
    fun nvX hmem sp_m h_bo =>
      chain₁ nvX hmem sp_m
        (SBlockMapEntry.explicitEmpty n₁ sp_q₁ sp_scan₁ sp_m h_q₁ h_bo)
  slotChainMap hle₂ h_ssl₂ h_ind₂ (by
    rintro nvX hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hkv₁
    · exact slot₁ nvX hmem')

/-- **ONE funder, TWO landings** — which is the whole difference, and which
    `∃ nv` cannot state.  The compact fill is built once; the same chain then
    answers the `:` at the outer frame's column and at the middle one's, and the
    two accepted inputs above differ in nothing else. -/
example {k n₀ n₁ m : Nat}
    {sp_start sp_q sp_scan sp_sc sp_scan' sp_m sp_e : SurfPos}
    {sp_i0 sp_c0 sp_v0 sp_i1 sp_c1 sp_v1 : SurfPos}
    (h_qlit : GLit '?' sp_q sp_scan)
    (up : ∀ nv ∈ [n₁, n₀], ∀ sp_w : SurfPos, SBlockMapEntry k sp_q sp_w →
      ExplValueLine dF sp_start nv sp_w)
    (h_ind : SIndent m sp_scan sp_sc)
    (h_dash : GLit '-' sp_sc sp_scan') (h_gnot : GNot SNsChar sp_scan')
    (h_bi : SBlockIndented (k + 1 + m) .blockIn sp_scan' sp_m)
    (h_tail : SCompactSeqTail (k + 1 + m) sp_m sp_e)
    (h_iv0 : SIndent n₀ sp_e sp_i0) (h_lit0 : GLit ':' sp_i0 sp_c0)
    (h_sbi0 : SBlockIndented n₀ .blockOut sp_c0 sp_v0)
    (h_iv1 : SIndent n₁ sp_e sp_i1) (h_lit1 : GLit ':' sp_i1 sp_c1)
    (h_sbi1 : SBlockIndented n₁ .blockOut sp_c1 sp_v1) :
    DocStream dF sp_start sp_v0 ∧ DocStream dF sp_start sp_v1 := by
  have fill : SBlockMapEntry k sp_q sp_e :=
    SBlockMapEntry.explicitEmpty k sp_q sp_scan sp_e h_qlit
      (SBlockIndented.compactSeq k .blockOut m sp_scan sp_sc sp_e h_ind
        (SCompactSeq.mk (k + 1 + m) sp_sc sp_scan' sp_m sp_e h_dash h_gnot h_bi h_tail))
  exact ⟨(up n₀ (by simp) sp_e fill sp_i0 sp_c0 h_iv0 h_lit0 sp_v0 h_sbi0).close,
         (up n₁ (by simp) sp_e fill sp_i1 sp_c1 h_iv1 h_lit1 sp_v1 h_sbi1).close⟩

/-- …and the single-index shape verifiably does NOT reach the other landing.
    The funder answers at one index and the `:` here stands at another, so the
    application does not even elaborate — `fail_if_success` makes that a fact
    this file checks rather than a sentence the record asserts. -/
example {k n₁ m : Nat}
    {sp_start sp_q sp_scan sp_sc sp_scan' sp_m sp_e sp_i0 sp_c0 sp_v0 : SurfPos}
    (h_qlit : GLit '?' sp_q sp_scan)
    -- underscored because the only use is inside `fail_if_success`, which
    -- discards the term it elaborates
    (_up : ∀ sp_w : SurfPos, SBlockMapEntry k sp_q sp_w →
      ExplValueLine dF sp_start n₁ sp_w)
    (h_ind : SIndent m sp_scan sp_sc)
    (h_dash : GLit '-' sp_sc sp_scan') (h_gnot : GNot SNsChar sp_scan')
    (h_bi : SBlockIndented (k + 1 + m) .blockIn sp_scan' sp_m)
    (h_tail : SCompactSeqTail (k + 1 + m) sp_m sp_e)
    (_h_iv0 : SIndent (n₁ + 1) sp_e sp_i0) (_h_lit0 : GLit ':' sp_i0 sp_c0)
    (_h_sbi0 : SBlockIndented (n₁ + 1) .blockOut sp_c0 sp_v0) : True := by
  have fill : SBlockMapEntry k sp_q sp_e :=
    SBlockMapEntry.explicitEmpty k sp_q sp_scan sp_e h_qlit
      (SBlockIndented.compactSeq k .blockOut m sp_scan sp_sc sp_e h_ind
        (SCompactSeq.mk (k + 1 + m) sp_sc sp_scan' sp_m sp_e h_dash h_gnot h_bi h_tail))
  fail_if_success
    have : SLYamlStream sp_start sp_v0 :=
      _up sp_e fill sp_i0 sp_c0 _h_iv0 _h_lit0 sp_v0 _h_sbi0
  trivial

/-! **The ladder, at the runtime.**  Each rung adds one `?` frame and leaves the
`:` at column 0, so the landing climbs one more frame per row and the family has
no largest member — which is why the payment had to be a list rather than a
second field, and then a third. -/

#guard pins "?\n  ?\n    ? -\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ =VAL : -SEQ =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      ? -\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP +SEQ =VAL : -SEQ =VAL : -MAP =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      ?\n        ? -\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP +MAP +SEQ =VAL : -SEQ =VAL : -MAP =VAL : -MAP =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ? - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ =VAL :a -SEQ =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ? - a\n  : v\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ =VAL :a -SEQ =VAL : -MAP =VAL :v -MAP =VAL :w -MAP -DOC -STR")

/-! …and the intermediate frames need not be empty, which is what says the list
carries a real chain rather than a run of the same frame repeated: -/

#guard pins "?\n  ?\n    ? -\n    x: y\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ =VAL : -SEQ =VAL : =VAL :x =VAL :y -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")


/-! ## §11  The relay that did not compose ACROSS a construct (item 192)

§10 made the park's holding a chain and paid the block lane's landings.  The
step it did not touch is the one where the entry's node is a FLOW collection.
There the chain has to survive a construct boundary: the open
(`accum_flow_open_depth0`) reads what the park holds and hands it across the
brackets on `FlowBaseRoutes.vslot`, the close (`flowVPack_of_close`) hands it to
the park it re-parks as (`pendingContent.h_vpack`), and the landed `:` spends it
at `accum_block_on_closeThenBlock`.  All three carried ONE index, so the relay
delivered the park's own frame and dropped every ancestor.

Measured first, the flow family is the block family with a collection in the
node's place, and it is the same ladder in all three park lanes:

| input | where the landed `:` is | lane |
|---|---|---|
| `? - [1]: b` | the park's OWN frame — item 92 | entry |
| `?⏎  ? - [1]⏎: w` | ONE frame up | entry (`pendingBlock`) |
| `?⏎  ?⏎    ? - [1]⏎: w` | **TWO** frames up | entry |
| `?⏎  ? [1]⏎: w` | one up | value (`pendingMapValue`) |
| `?⏎  ? a: b⏎: w` | one up | content |

**And the finding is a FIFTH kind, after 188 MISSING / 189 SHADOWED / 190
UNSTATABLE / 191 NOT COMPOSED: paying the chain RETIRED a parameter.**  Item 189
gave `accum_block_on_closeThenBlock` an `h_vpackUp` beside `h_vpack` so that a
park nested in two frames could offer the landing two candidates instead of one.
The two parameters had the **same type** — offering a second candidate is
exactly what a list does for arbitrarily many — so the carrier that pays the
chain absorbs the split: `h_vpack` becomes the list, the landing decides `k ∈ ns`
once instead of casing twice, the four fallbacks become two, and item 189's
second parameter is deleted with its ten punts.  The price signal to read first
is therefore not a count but a TYPE EQUALITY between two neighboring carriers:
where one is found, a chain payment is a simplification rather than a growth.

The same reading un-shadows three more sites.  `explFrameValueLine`'s preference
(item 189's finding) is spelled out by hand wherever two funders meet in a
`match` that answers with the first — the flow open's value arm and the three
content producers of `accum_content_on_pendingMapValue_indented` — and each of
those preferences is wrong at an accepted input (`?⏎  ? [1]⏎: w`,
`?⏎  ? a: b⏎: w`, both landing on the OUTER frame).  `frameChainUnion` is the
observation with a name: two optional funders, one chain, neither body written
twice. -/

/-- **The chain CROSSING a flow collection**, in the shape the relay builds it.
    The park is a `-` entry awaiting its node; it holds the value line of the
    frame its collection FILLS and the chain of frames it stands INSIDE; and
    what arrives is a completed flow collection.  The wrap is the SAME term at
    every index — that is why one union carries both readings across the
    brackets, and why the arm that read `h_kslot` alone was dropping a datum
    already in scope rather than one it lacked. -/
example {n n₀ n₁ : Nat} {sp_start sp_scan sp_prep : SurfPos}
    (kslot : ∀ sp_m : SurfPos, SBlockIndented n .blockIn sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e → ExplValueLine dF sp_start n₀ sp_e)
    (up : ∀ nv ∈ [n₁], ∀ sp_m : SurfPos, SBlockIndented n .blockIn sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e → ExplValueLine dF sp_start nv sp_e)
    (h_sep : SSeparate (n + 1) .flowOut sp_scan sp_prep) :
    ∀ nv ∈ [n₀, n₁], ∀ sp_end sp_m : SurfPos,
      SFlowContent (n + 1) .flowOut sp_prep sp_end →
      SSLComments sp_end sp_m → ExplValueLine dF sp_start nv sp_m :=
  frameChainCons (a := n₀)
    (fun sp_end sp_m h_content h_ssl =>
      kslot sp_m
        (SBlockIndented.node n .blockIn sp_scan sp_m
          (SBlockNode.flowInBlock (n + 1) .blockIn sp_scan sp_prep sp_end sp_m
            h_sep (SFlowNode.content _ _ _ _ h_content) h_ssl))
        sp_m (SCompactSeqTail.nil n sp_m))
    (fun nvX hmem sp_end sp_m h_content h_ssl =>
      up nvX hmem sp_m
        (SBlockIndented.node n .blockIn sp_scan sp_m
          (SBlockNode.flowInBlock (n + 1) .blockIn sp_scan sp_prep sp_end sp_m
            h_sep (SFlowNode.content _ _ _ _ h_content) h_ssl))
        sp_m (SCompactSeqTail.nil n sp_m))

/-- **ONE crossing, TWO landings** — the thing a single-index `vslot` cannot do,
    and the whole content of the payment.  The collection is closed once; the
    chain it carried out then answers the `:` at the entry's own frame and at
    the ancestor's, and `?⏎  ? - [1]: b` / `?⏎  ? - [1]⏎: w` differ in nothing
    else. -/
example {n₀ n₁ : Nat} {sp_start sp_m : SurfPos}
    {sp_i0 sp_c0 sp_v0 sp_i1 sp_c1 sp_v1 : SurfPos}
    (carried : ∀ nv ∈ [n₀, n₁], ExplValueLine dF sp_start nv sp_m)
    (h_iv0 : SIndent n₀ sp_m sp_i0) (h_lit0 : GLit ':' sp_i0 sp_c0)
    (h_sbi0 : SBlockIndented n₀ .blockOut sp_c0 sp_v0)
    (h_iv1 : SIndent n₁ sp_m sp_i1) (h_lit1 : GLit ':' sp_i1 sp_c1)
    (h_sbi1 : SBlockIndented n₁ .blockOut sp_c1 sp_v1) :
    DocStream dF sp_start sp_v0 ∧ DocStream dF sp_start sp_v1 :=
  ⟨(carried n₀ (by simp) sp_i0 sp_c0 h_iv0 h_lit0 sp_v0 h_sbi0).close,
   (carried n₁ (by simp) sp_i1 sp_c1 h_iv1 h_lit1 sp_v1 h_sbi1).close⟩

/-- …and the shape the relay carried BEFORE this item verifiably does not reach
    the second landing.  A `vslot` that names one index answers at that index;
    the `:` here stands at another, so the application does not elaborate.
    `fail_if_success` makes the failure a fact this file checks rather than a
    sentence the record asserts. -/
example {n₀ : Nat} {sp_start sp_m sp_i1 sp_c1 sp_v1 : SurfPos}
    -- underscored because the only use is inside `fail_if_success`, which
    -- discards the term it elaborates
    (_carried : ExplValueLine dF sp_start n₀ sp_m)
    (_h_iv1 : SIndent (n₀ + 1) sp_m sp_i1) (_h_lit1 : GLit ':' sp_i1 sp_c1)
    (_h_sbi1 : SBlockIndented (n₀ + 1) .blockOut sp_c1 sp_v1) : True := by
  fail_if_success
    have : SLYamlStream sp_start sp_v1 :=
      _carried sp_i1 sp_c1 _h_iv1 _h_lit1 sp_v1 _h_sbi1
  trivial

/-! **The flow ladder, at the runtime.**  Each rung adds one `?` frame around a
`-` entry whose node is a flow collection, and leaves the `:` at column 0 — so
the landing climbs one more frame per row here exactly as it does in §10's
block family, and the collection in the node's place changes nothing about
where the `:` lands. -/

#guard pins "? - [1]: b\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP +SEQ [] =VAL :1 -SEQ =VAL :b -MAP -SEQ =VAL : -MAP -DOC -STR")
#guard pins "?\n  ? - [1]\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ +SEQ [] =VAL :1 -SEQ -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ? - [1]\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ +SEQ [] =VAL :1 -SEQ -SEQ =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      ? - [1]\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP +SEQ +SEQ [] =VAL :1 -SEQ -SEQ =VAL : -MAP =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! …a flow MAPPING in the node's place reads the same, so the lane is the
collection's, not the bracket's: -/

#guard pins "?\n  ? - {a: b}\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ +MAP {} =VAL :a =VAL :b -MAP -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! …and the other two park lanes carry the same family — the value park
(`pendingMapValue`, the collection IS the `?`'s key) and the content park
(`accum_content_on_pendingMapValue_indented`, the key content already arrived).
Both were answering with the inner frame where the landing is on the outer, so
these are the inputs the un-shadowing above is for: -/

#guard pins "?\n  ? [1]\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ [] =VAL :1 -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ? [1]\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ [] =VAL :1 -SEQ =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ? a: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! …and the entry's collection need not be the last thing on its level, which
is what says the compact tail the crossing spends is real: -/

#guard pins "?\n  ? - [1]\n    - b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ +SEQ [] =VAL :1 -SEQ =VAL :b -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! ## §12  Three punts that are three questions (item 193)

§11 left the chain unthreaded at the three parks item 191's instrument named
beside `accum_block_on_noPending`.  They are one line in the record and one
`(Or.inr trivial)` each in the source, and the sixth diagnosis in this series is
that **they are not one question — their DOMAINS lie on opposite sides of the
crossing that pays the first of them**, and only a column sweep at the runtime
separates them.  The three sites pattern-match alike; nothing in the source
says so.

| park | where the `?` may stand | what the landing needs | verdict |
|---|---|---|---|
| `accum_block_on_pendingBlock` (`-` awaiting its node at `n`) | `k ≥ n + 1`, unbounded (`k ≤ n` is `trailingContent`, `k = 0` dedents out) | the `?`'s mapping IS the awaited node | **PAID** — `entryChainMap` |
| `accum_block_on_pendingBlockContent` (entry content complete at `n`) | a DEDENT only: `k = 0`, or an enclosing mapping's own column | the enclosing mapping's still-open TAIL — the `?` is a SIBLING, not this entry's node | STARVED, and the carrier named |
| `accum_block_on_noPending` (the stream's seed) | anywhere; there is no frame above it at all | nothing — `h_nodoc` says the region behind it is `[202]`'s prefixes | EMPTY by the park's own field |

The middle row is the finding.  With the `-` at column 2, a `?` at column 1 or 2
is refused outright, and every column to the RIGHT of completed entry content is
either folded into the multi-line plain scalar (`a`, `&p a`, `!!str a` — the
scanner never dispatches an indicator at all) or refused by §9.2 as bare
document content (`"a"`, `'a'`, `[1]`, `{x: y}`).  So `entryChainMap`'s side
condition `n + 1 ≤ k`, which is exactly where the runtime draws the line at the
park next door, is FALSE at every input this park can reach.  A punt whose twin
has just been paid is not thereby nearly paid.

**The instruments, and a correction to our own record.**  A constructor FIELD's
flip and the LEMMA PARAMETER that carries it are two different surfaces, and
five items of flat readings were taken on the first.  `pendingBlock.h_kslotUp`'s
field flip reads 7 declarations / 23 errors here and 7 / 23 at the parent commit
— flat, a sixth time, because a field's flip counts PRODUCERS.  The parameter of
the same name on `accum_block_on_pendingBlock` reads 4 → **5** errors IN THAT
LEMMA (5 → 6 over the two declarations it reaches) across this
item, and that is the payment: a new consumer inside the lemma.  Separately, the
ledger's `6 / 22` for the field (item 191's table) went stale at item 192, which
made `accum_flow_open_depth0` a consumer of it (0 → 3 mentions of the binder)
and re-ran the two flow fields instead of this pair.  7 / 23 is the number. -/

/-- **The chain crossing an AWAITED SEQUENCE ENTRY**, in the shape the payment
    builds it.  The park is a `-` whose `s-l+block-indented(n, block-in)` node
    has not arrived; it holds the value line of the frame its collection FILLS
    and the chain of frames that collection stands INSIDE; and what arrives is
    the `[187]` mapping the landed `?` opens.  One `entryChainMap` carries both
    readings, for the reason `slotChainMap` carries its own: the side condition
    weighs the PARK's index against the LANDING's and is silent about which
    ancestor's `:` follows. -/
example {n k n₀ n₁ : Nat} {sp_start sp_scan sp_mid sp_ind : SurfPos}
    (hnk : n + 1 ≤ k)
    (h_ssl : SSLComments sp_scan sp_mid) (h_ind : SIndent k sp_mid sp_ind)
    (kslot : ∀ sp_m : SurfPos, SBlockIndented n .blockIn sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e → ExplValueLine dF sp_start n₀ sp_e)
    (up : ∀ nv ∈ [n₁], ∀ sp_m : SurfPos, SBlockIndented n .blockIn sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e → ExplValueLine dF sp_start nv sp_e) :
    ∀ nv ∈ [n₀, n₁], ∀ sp_v : SurfPos, SBlockMapEntry k sp_ind sp_v →
      ExplValueLine dF sp_start nv sp_v :=
  entryChainMap hnk h_ssl h_ind (frameChainCons (a := n₀) kslot up)

/-- **ONE crossing, TWO landings**, through the pipeline's own term — the whole
    content of the payment, and the thing the `∃ nv` this field replaced cannot
    do.  `?⏎  ?⏎    -⏎      ? a⏎: w` lands two frames up and
    `?⏎  ?⏎    -⏎      ? a⏎  : v` lands one; the two inputs differ in nothing but
    where the `:` stands, and the entry is crossed once for both. -/
example {n k n₀ n₁ : Nat} {sp_start sp_scan sp_mid sp_ind sp_v : SurfPos}
    {sp_i0 sp_c0 sp_w0 sp_i1 sp_c1 sp_w1 : SurfPos}
    (hnk : n + 1 ≤ k)
    (h_ssl : SSLComments sp_scan sp_mid) (h_ind : SIndent k sp_mid sp_ind)
    (chain : ∀ nv ∈ [n₀, n₁], ∀ sp_m : SurfPos, SBlockIndented n .blockIn sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e → ExplValueLine dF sp_start nv sp_e)
    (h_entry : SBlockMapEntry k sp_ind sp_v)
    (h_iv0 : SIndent n₀ sp_v sp_i0) (h_lit0 : GLit ':' sp_i0 sp_c0)
    (h_sbi0 : SBlockIndented n₀ .blockOut sp_c0 sp_w0)
    (h_iv1 : SIndent n₁ sp_v sp_i1) (h_lit1 : GLit ':' sp_i1 sp_c1)
    (h_sbi1 : SBlockIndented n₁ .blockOut sp_c1 sp_w1) :
    DocStream dF sp_start sp_w0 ∧ DocStream dF sp_start sp_w1 :=
  let carried := entryChainMap hnk h_ssl h_ind chain
  ⟨(carried n₀ (by simp) sp_v h_entry sp_i0 sp_c0 h_iv0 h_lit0 sp_w0 h_sbi0).close,
   (carried n₁ (by simp) sp_v h_entry sp_i1 sp_c1 h_iv1 h_lit1 sp_w1 h_sbi1).close⟩

/-- …and item 191's crossing verifiably does NOT serve this park, which is why
    the item needed one of its own.  `slotChainMap` fills a `[185]` KEY slot —
    `SBlockIndented nv .blockOut` with nothing owed behind it — where an awaited
    ENTRY is `.blockIn` with the collection's remaining tail still to close.
    `fail_if_success` makes that a fact this file checks rather than a sentence
    the record asserts. -/
example {n k n₀ : Nat} {sp_start sp_scan sp_mid sp_ind : SurfPos}
    -- underscored because the only use is inside `fail_if_success`, which
    -- discards the term it elaborates
    (_hnk : n + 1 ≤ k)
    (_h_ssl : SSLComments sp_scan sp_mid) (_h_ind : SIndent k sp_mid sp_ind)
    (_chain : ∀ nv ∈ [n₀], ∀ sp_m : SurfPos, SBlockIndented n .blockIn sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e → ExplValueLine dF sp_start nv sp_e) :
    True := by
  -- the POSITIVE control, so the refusal below is about the crossing and not
  -- about the goal being unreachable from these hypotheses at all
  have _ok : ∀ nv ∈ [n₀], ∀ sp_v : SurfPos, SBlockMapEntry k sp_ind sp_v →
      ExplValueLine dF sp_start nv sp_v :=
    entryChainMap _hnk _h_ssl _h_ind _chain
  fail_if_success
    have : ∀ nv ∈ [n₀], ∀ sp_v : SurfPos, SBlockMapEntry k sp_ind sp_v →
        ExplValueLine dF sp_start nv sp_v :=
      slotChainMap _hnk _h_ssl _h_ind _chain
  trivial

/-! **The paid ladder, at the runtime.**  Each rung adds one `?` frame around
the `-` whose node the landed `?` supplies, and leaves the `:` at column 0 — so
the landing climbs one more frame per row, exactly as in §10 and §11. -/

#guard pins "?\n  -\n    ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :a =VAL : -MAP -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    -\n      ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ +MAP =VAL :a =VAL : -MAP -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      -\n        ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ +MAP =VAL :a =VAL : -MAP -SEQ =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! …and the `:` may land on any frame in the chain, which is what says the
list is not a longer way of writing one index: -/

#guard pins "?\n  ?\n    -\n      ? a\n  : v\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ +MAP =VAL :a =VAL : -MAP -SEQ =VAL :v -MAP =VAL : -MAP -DOC -STR")
#guard pins "?\n  -\n    ? a\n    : v\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :a =VAL :v -MAP -SEQ =VAL : -MAP -DOC -STR")

/-! **`entryChainMap`'s side condition IS the runtime's own line.**  The `-` is
at column 2, so `n + 1 ≤ k` admits column 3 and rightward and nothing else —
and the scanner refuses columns 1 and 2 rather than reading them some other
way: -/

#guard pins "?\n  -\n   ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :a =VAL : -MAP -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  -\n  ? a\n: w\n" == ("scan-refused L4YAML.ScanError.trailingContent 2 2", "ERR L4YAML.ScanError.trailingContent 2 2")
#guard pins "?\n  -\n ? a\n: w\n" == ("scan-refused L4YAML.ScanError.trailingContent 2 1", "ERR L4YAML.ScanError.trailingContent 2 1")

/-! …the COMPACT twins read the same at the runtime, and they are a different
SITE: `indicator_open_map` takes a landing at a line start, so a `?` on the
dash's own line arrives on this lemma's inline arm instead.  Pinned here so the
next item measures the arm rather than assuming the family: -/

#guard pins "?\n  - ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :a =VAL : -MAP -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    - ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ +MAP =VAL :a =VAL : -MAP -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      - ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ +MAP =VAL :a =VAL : -MAP -SEQ =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! **The middle row of the table, measured.**  Off a park whose entry content
has arrived, the only `?` the scanner dispatches is a DEDENT — to an enclosing
mapping's own column, where the `?` is that mapping's next entry and not this
entry's node: -/

#guard pins "?\n  ?\n    - a\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    - a\n    ? b\n  : v\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 4", "ERR L4YAML.ScanError.trailingContent 3 4")
#guard pins "?\n  ?\n    - a\n   ? b\n: w\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 3", "ERR L4YAML.ScanError.trailingContent 3 3")

/-! …and to the RIGHT of the content there is no `?` indicator at all — a plain
head folds it into the scalar, a non-plain one refuses.  Both readings say the
same thing: `n + 1 ≤ k` has no instance at this park: -/

#guard pins "?\n  - a\n    ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a ? b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  - &p a\n    ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL &p :a ? b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  - \"a\"\n    ? b\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 2 4", "ERR L4YAML.ScanError.invalidBareDocument 2 4")
#guard pins "?\n  - [1]\n    ? b\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 2 4", "ERR L4YAML.ScanError.invalidBareDocument 2 4")

/-! …and the third row: a virgin block-context park is the seed, so the `?` it
opens heads the stream's first document and stands inside nothing: -/

#guard pins "? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a =VAL :w -MAP -DOC -STR")
#guard pins "---\n? a\n: w\n" == ("scan-accepted", "+STR +DOC --- +MAP =VAL :a =VAL :w -MAP -DOC -STR")

/-! ## §13  The carrier that was already a parameter (item 194)

§12's middle row ended by naming what the starved lane wants: *the enclosing
mapping's still-open tail — the MAPPING lane's carrier, not this park's frames.*
At the very same call, twenty items earlier, item 173 had already added that
parameter — `indicator_open_map.h_res_land`, the opener's resume arm — and
punted it with the words *no mapping-lane field carries it here*.  The park has
carried one since item 99 (`pendingBlockContent.h_closeF`, the resume stack read
at the entry level, which at the EMPTY tail is the landing-level face by item
110's own spend).  What stood between the two for twenty items was
`accum_block_on_pendingBlockContent`'s parameter list.

**The seventh diagnosis in this series: THE CARRIER WAS ALREADY A PARAMETER.**
After 188 MISSING, 189 SHADOWED, 190 UNSTATABLE, 191 NOT-COMPOSED, 192
RETIRED-A-PARAMETER and 193 THE-TWIN-THAT-IS-NOT-A-TWIN.  A punt's comment names
what is MISSING; it does not survey what EXISTS, and neither sentence was wrong
when written — item 173's arm and item 99's field simply never appeared in one
signature.  Before pricing a carrier, read the consumer's own binder list and
the park's own fields; the price here was one parameter and one
`ResumeFrames.resumeAt`, not a production.

| the two asks §12 handed forward | measured at the runtime | verdict |
|---|---|---|
| the DEDENT lane wants the enclosing mapping's tail | `k:⏎  j:⏎    - a⏎? b` and `…⏎  ? b` both accepted — TWO landings off one park, and columns 3 and 4 are `trailingContent` | **PAID** from `h_closeF` via `resumeAt`, for the landings the stack's bottom admits |
| `indicator_open_map`'s duplicated pair wants `pendingMapValue.h_kslot` widened | `?⏎  ?⏎    ?⏎: w` takes the `:` at 0, 2 AND 4; a fourth frame adds a fourth | NOT this item — the domain is an unbounded chain, so the widening is warranted and priced by its own census |

**The residue is a BOTTOM, not a missing field.**  `h_res_land`'s type bottoms
its stack at `SLYamlStream sp_start`, which says the stream is COMPLETE once the
levels close.  That is true of a dedent to the outermost mapping — `?⏎  ?⏎
- a⏎? b⏎: w` gives the root a second entry — and false of one landing inside a
still-open `?` frame, where `?⏎  ?⏎    - a⏎  ? b⏎: w` leaves the root's `: w`
owed underneath and wants `ResumeFrames (ExplValueLine …)` instead.  The same
bottom blocks the field upstream, so one fact accounts for both punts.  No
wrapper count moved: this is item 173's arm, not a `_stamp_*` site. -/

/-- **The dedent's crossing, in the shape the payment builds it.**  The park's
    resume stack read at the EMPTY sequence tail is the landing-level face; the
    landing's own width is a member of it by the scanner's own unwind (a width
    matching no open level is `trailingContent`, refused before any dispatch
    runs); and `resumeAt` pops the levels the dedent ended, handing back exactly
    the opener's resume arm — widths bounded by the landing, continuation from
    the landing's own mapping tail. -/
-- 2026-11-10 (item 473, option (A)): the level constructors' bound and the park faces read `≤` (the root frame
-- stands under a column-0 opener's own level), `ResumeWidths` names the survivors positionally and `ResumeWidths.lt`
-- is `ResumeWidths.le`; the rows below restate the faces they mirror — a shape move, no obligation changed.
example {n k : Nat} {sp_start sp_scan sp_mid : SurfPos} {ks : List FrameLevel}
    (h_ssl : SSLComments sp_scan sp_mid)
    (closeF : ∀ sp_m : SurfPos, SSLComments sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e →
      ResumeFrames (DocStream dF sp_start) ks sp_e)
    (hmem : FrameLevel.map k ∈ ks) :
    ∃ ks' : List FrameLevel, (∀ fr ∈ ks', fr.width ≤ k) ∧
      ∀ sp_end : SurfPos, SCompactMapTail k sp_mid sp_end →
        ResumeFrames (DocStream dF sp_start) ks' sp_end :=
  let ⟨ks', hw, cont⟩ :=
    (closeF sp_mid h_ssl sp_mid (SCompactSeqTail.nil n sp_mid)).resumeAt hmem
  ⟨ks', hw.le, cont⟩

/-- **ONE stack, TWO landings** — `k:⏎  j:⏎    - a⏎? b` pops two levels and
    `k:⏎  j:⏎    - a⏎  ? b` pops one, off the same park and the same field.  A
    carrier naming a single level answers one of them and chooses wrong at the
    other, which is why the park's frames were a LIST from item 99 onward and
    why the arm decides membership at the landing's own column. -/
example {n : Nat} {sp_start sp_scan sp_mid : SurfPos}
    (h_ssl : SSLComments sp_scan sp_mid)
    (closeF : ∀ sp_m : SurfPos, SSLComments sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map 2, FrameLevel.map 0] sp_e) :
    (∃ ks' : List FrameLevel, (∀ fr ∈ ks', fr.width ≤ 2) ∧
        ∀ sp_end : SurfPos, SCompactMapTail 2 sp_mid sp_end →
          ResumeFrames (DocStream dF sp_start) ks' sp_end) ∧
    (∃ ks' : List FrameLevel, (∀ fr ∈ ks', fr.width ≤ 0) ∧
        ∀ sp_end : SurfPos, SCompactMapTail 0 sp_mid sp_end →
          ResumeFrames (DocStream dF sp_start) ks' sp_end) :=
  let stack := closeF sp_mid h_ssl sp_mid (SCompactSeqTail.nil n sp_mid)
  ⟨let ⟨ks', hw, cont⟩ := stack.resumeAt (by simp); ⟨ks', hw.le, cont⟩,
   let ⟨ks', hw, cont⟩ := stack.resumeAt (by simp); ⟨ks', hw.le, cont⟩⟩

/-- …and the residue is the BOTTOM.  Both controls are positive: `resumeAt`
    pops a value-line-bottomed stack exactly as it pops a stream-bottomed one,
    so the refusal below is not about the crossing.  What the arm cannot do is
    hand the result to `h_res_land`, whose type fixes the bottom at the finished
    stream — and committing the `?` entry to its `e-node` value is precisely
    what a landing inside a still-open frame must not do (`ResumeFrames`' own
    docstring, item 108). -/
example {n k nv : Nat} {sp_start sp_scan sp_mid : SurfPos} {ks : List FrameLevel}
    -- underscored because the second control's only use is inside
    -- `fail_if_success`, which discards the term it elaborates
    (_h_ssl : SSLComments sp_scan sp_mid)
    (_closeS : ∀ sp_m : SurfPos, SSLComments sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e →
      ResumeFrames (DocStream dF sp_start) ks sp_e)
    (_closeV : ∀ sp_m : SurfPos, SSLComments sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_e)
    (_hmem : FrameLevel.map k ∈ ks) :
    True := by
  -- control A: the stream-bottomed stack fills the arm
  have _okS : ∃ ks' : List FrameLevel, (∀ fr ∈ ks', fr.width ≤ k) ∧
      ∀ sp_end : SurfPos, SCompactMapTail k sp_mid sp_end →
        ResumeFrames (DocStream dF sp_start) ks' sp_end :=
    let ⟨ks', hw, cont⟩ :=
      (_closeS sp_mid _h_ssl sp_mid (SCompactSeqTail.nil n sp_mid)).resumeAt _hmem
    ⟨ks', hw.le, cont⟩
  -- control B: the value-line-bottomed stack pops just as well, at its own bottom
  have _okV : ∃ ks' : List FrameLevel, (∀ fr ∈ ks', fr.width ≤ k) ∧
      ∀ sp_end : SurfPos, SCompactMapTail k sp_mid sp_end →
        ResumeFrames (ExplValueLine dF sp_start nv) ks' sp_end :=
    let ⟨ks', hw, cont⟩ :=
      (_closeV sp_mid _h_ssl sp_mid (SCompactSeqTail.nil n sp_mid)).resumeAt _hmem
    ⟨ks', hw.le, cont⟩
  -- 2026-11-10 (item 473): the probe asks the widened bound (`≤ k`, `hw.le`) so that the only
  -- thing that can fail is the bottom mismatch (a value-line stack handed to the stream arm).
  fail_if_success
    have : ∃ ks' : List FrameLevel, (∀ fr ∈ ks', fr.width ≤ k) ∧
        ∀ sp_end : SurfPos, SCompactMapTail k sp_mid sp_end →
          ResumeFrames (DocStream dF sp_start) ks' sp_end :=
      let ⟨ks', hw, cont⟩ :=
        (_closeV sp_mid _h_ssl sp_mid (SCompactSeqTail.nil n sp_mid)).resumeAt _hmem
      ⟨ks', hw.le, cont⟩
  trivial

/-! **The paid family, at the runtime.**  One open mapping level below the
sequence, then two — and with two, the `?` lands on either of them.  This is the
`∃ ks` the arm reads and the reason it reads a list: -/

#guard pins "k:\n  - a\n? b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +SEQ =VAL :a -SEQ =VAL :b =VAL : -MAP -DOC -STR")
#guard pins "k:\n  j:\n    - a\n? b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP =VAL :j +SEQ =VAL :a -SEQ -MAP =VAL :b =VAL : -MAP -DOC -STR")
#guard pins "k:\n  j:\n    - a\n  ? b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP =VAL :j +SEQ =VAL :a -SEQ =VAL :b =VAL : -MAP -MAP -DOC -STR")

/-! …the `:` half of the same arm takes the same two widths (`[189]`'s empty-key
entry where the `?` opens `[188]`'s explicit one), and item 173's own recorded
input is the one-level case: -/

#guard pins "k:\n  - a\n: b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +SEQ =VAL :a -SEQ =VAL : =VAL :b -MAP -DOC -STR")
#guard pins "k:\n  j:\n    - a\n  : b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP =VAL :j +SEQ =VAL :a -SEQ =VAL : =VAL :b -MAP -MAP -DOC -STR")
#guard pins "a:\n- x\n: 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a +SEQ =VAL :x -SEQ =VAL : =VAL :2 -MAP -DOC -STR")

/-! …and the `by_cases` on membership defers exactly the columns the scanner
refuses before any dispatch runs, which is what makes the non-member branch a
deferral of nothing: -/

#guard pins "k:\n  j:\n    - a\n   ? b\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 3", "ERR L4YAML.ScanError.trailingContent 3 3")
#guard pins "k:\n  j:\n    - a\n    ? b\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 4", "ERR L4YAML.ScanError.trailingContent 3 4")

/-! **The bottom, as a pair.**  The same three lines under `?` frames: a landing
at the OUTERMOST mapping gives the root a second entry and ends the stream —
served — while §12's row at column 2 leaves the root's `: w` owed and wants the
value-line bottom this parameter cannot take: -/

#guard pins "?\n  ?\n    - a\n? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a -SEQ =VAL : -MAP =VAL : =VAL :b =VAL :w -MAP -DOC -STR")

/-! **The second ask, measured and handed forward.**  `pendingMapValue.h_kslot`
is one `∃ nv`; the park's `?` stands inside an unbounded list of frames and the
`:` may land on any of them.  Three landings at three levels, four at four —
pinned here so the next item prices a widening it has measured rather than one
the record asserts: -/

#guard pins "?\n  ?\n    ?\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL : =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n  : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL : =VAL : -MAP =VAL :w -MAP =VAL : -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n    : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL : =VAL :w -MAP =VAL : -MAP =VAL : -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      ?\n      : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL : =VAL :w -MAP =VAL : -MAP =VAL : -MAP =VAL : -MAP -DOC -STR")

/-! ## §14  The carrier was already a FIELD — and two instruments that disagree
       (item 195)

§13 handed this item one sentence: *widen `pendingMapValue.h_kslot` from one
`∃ nv` to a chain, which retires `indicator_open_map`'s duplicated pair
(`h_kslot_up` and `h_explUp_chain` have literally the same type)*.  Re-running
the measurement that sentence rests on — §9's own rule, applied to our own plan
— corrects it twice and then makes it unnecessary.

**The pair does not have the same type.**  `question_open_map.h_kslot_up` is
`∃ nv : Nat, BODY nv`; `h_explUp_chain` is `∃ ns : List Nat, ∀ nv ∈ ns, BODY nv`,
the *same BODY* under a different index quantifier.  The relation between them is
not equality but CONTAINMENT, and it holds at every one of the four call sites:
`accum_block_on_closeThenBlock` and `accum_block_on_pendingBlock` pay
`⟨nv, …⟩` to the first and `nv :: nsU` to the second, and `accum_block_on_noPending`
and `accum_block_on_pendingBlockContent` punt both.  A type equality between
neighboring carriers is item 192's price signal; a CONTAINMENT is a different
signal, and it says the narrow carrier is redundant rather than that the wide one
is cheap.

**Two instruments, two different questions, and the flip is not the widening's
price.**  A FLIP deletes a field's `∨ True` and counts who can no longer punt;
a WIDENING leaves the escape in place, so `Or.inr trivial` still typechecks and
only the sites whose TERM changes type move.  Measured on this very field:

| instrument | declarations | errors | the difference |
|---|---|---|---|
| flip `pendingMapValue.h_kslot` | **9** | 16 | + `colon_open_map`, `colon_open_map_explicit`, `compact_open_map` |
| widen it, wave 1 | **6** | 22 | those three are PUNTERS and survive a widening |
| widen it, wave 2 | **6** | 34 | the relay `accum_content_pending` is fixed and `accum_content_on_pendingMapValue_indented` takes its place |

Wave 2 is not the end: that lemma feeds `explFrameValueLine` into
`entryKeyPack_of_dispatch.h_nodeV`, `h_compact`'s third conjunct and `h_ivl`'s
face — all three the same `∃ nv` body — so the widening is a RE-INDEX of a
signature, not a field's producer census.  **A widen census reports ONE WAVE; a
relay boundary hides the next**, and the count must be iterated to a fixpoint
before it is a price.

**And the block lane does not need it.**  What the widening was *for* is that a
landed `:` should reach every ancestor the park holds.  The park already holds
them: `h_explUp` has carried the whole chain since item 191, and the flow lane
has unioned all three funders since item 192.  `accum_block_pending`'s explicit
`pendingMapValue` branch unioned TWO — its own frame (`h_expl51`) and item 93's
nearest ancestor (`h_kslot93`) — and read the third only on the SLOT lane.  So
the seventh diagnosis again, one field over: **a punt's comment names what is
missing, it does not survey what exists** — item 194's lesson, and the carrier
this time was a field rather than a parameter. -/

/-- **The third funder, in the shape the payment builds it.**  `h_explUp` is
    premised on `[188]`'s ENTRY rather than on the awaited node, and the landing
    supplies the entry: this `?`'s own entry closed EMPTY around a key that never
    arrived — `SBlockIndented.empty` on the landing's comments, `explicitEmpty`'s
    `e-node` value — after which the ancestor's `s-indent(nv) ':'` line follows.
    That is the flow lane's item-192 payment with `.empty` where it fills the key
    with a collection. -/
example {nmv : Nat} {sp_start sp_scan sp_q : SurfPos} {nsU : List Nat}
    (h_qlit : GLit '?' sp_q sp_scan)
    (up : ∀ nv ∈ nsU, ∀ sp_v : SurfPos, SBlockMapEntry nmv sp_q sp_v →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_v sp_i → GLit ':' sp_i sp_c →
      ∀ sp_w : SurfPos, SBlockIndented nv .blockOut sp_c sp_w →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_w) :
    ∀ nv ∈ nsU, ∀ sp_m sp_i sp_c : SurfPos,
      SSLComments sp_scan sp_m → SIndent nv sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v :=
  fun nvU hmem sp_m sp_i sp_c h_ssl h_ind h_lit sp_v h_sbi =>
    up nvU hmem sp_m
      (SBlockMapEntry.explicitEmpty nmv sp_q sp_scan sp_m h_qlit
        (SBlockIndented.empty nmv .blockOut sp_scan sp_m h_ssl))
      sp_i sp_c h_ind h_lit sp_v h_sbi

/-- **Two ancestors off ONE chain**, which is what the two singletons could not
    do between them: the same term answers at every member, and the landing picks
    by its own column. -/
example {nmv : Nat} {sp_start sp_scan sp_q : SurfPos}
    (h_qlit : GLit '?' sp_q sp_scan)
    (up : ∀ nv ∈ [2, 0], ∀ sp_v : SurfPos, SBlockMapEntry nmv sp_q sp_v →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_v sp_i → GLit ':' sp_i sp_c →
      ∀ sp_w : SurfPos, SBlockIndented nv .blockOut sp_c sp_w →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_w) :
    (∀ sp_m sp_i sp_c : SurfPos,
      SSLComments sp_scan sp_m → SIndent 2 sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented 2 .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map 2] sp_v) ∧
    (∀ sp_m sp_i sp_c : SurfPos,
      SSLComments sp_scan sp_m → SIndent 0 sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented 0 .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map 0] sp_v) :=
  ⟨fun sp_m sp_i sp_c h_ssl h_ind h_lit sp_v h_sbi =>
     up 2 (by simp) sp_m
       (SBlockMapEntry.explicitEmpty nmv sp_q sp_scan sp_m h_qlit
         (SBlockIndented.empty nmv .blockOut sp_scan sp_m h_ssl))
       sp_i sp_c h_ind h_lit sp_v h_sbi,
   fun sp_m sp_i sp_c h_ssl h_ind h_lit sp_v h_sbi =>
     up 0 (by simp) sp_m
       (SBlockMapEntry.explicitEmpty nmv sp_q sp_scan sp_m h_qlit
         (SBlockIndented.empty nmv .blockOut sp_scan sp_m h_ssl))
       sp_i sp_c h_ind h_lit sp_v h_sbi⟩

/-- **The two funders that were already there cannot answer at a third index**,
    stated at the ladder's own widths so the refusal names an accepted landing
    rather than a variable.  The park is the innermost of four frames: its own
    entry stands at 6, item 93's field names 4, and `?⏎  ?⏎    ?⏎      ?⏎  : w`
    puts the `:` at 2.  Both controls build; the third does not, and not for want
    of a composition — the index is fixed in each carrier's TYPE, which is the
    same fact `#guard !((2 : Nat) ∈ ([6] ++ [4]))` states about the list they
    hand over. -/
example {sp_start sp_scan sp_q : SurfPos}
    -- underscored: the controls' only further use is inside `fail_if_success`,
    -- which discards the term it elaborates
    (_h_qlit : GLit '?' sp_q sp_scan)
    (_route : ∀ sp_v : SurfPos, SBlockMapEntry 6 sp_q sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail 6 sp_v sp_e →
      DocStream dF sp_start sp_e)
    (_kslot : ∀ sp_m : SurfPos, SBlockNode 7 .blockIn sp_scan sp_m →
      ∀ sp_i sp_c : SurfPos, SIndent 4 sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented 4 .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map 4] sp_v) :
    True := by
  -- control A: the park's OWN frame answers at 6
  have _okOwn : ∀ sp_m sp_i sp_c : SurfPos,
      SSLComments sp_scan sp_m → SIndent 6 sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented 6 .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map 6] sp_v :=
    fun sp_m sp_i sp_c h_ssl h_ind h_lit sp_v h_sbi =>
      ResumeFrames.one (_route sp_v (SBlockMapEntry.explicit 6 sp_q sp_scan sp_m sp_i sp_c sp_v _h_qlit
        (SBlockIndented.empty 6 .blockOut sp_scan sp_m h_ssl) h_ind h_lit h_sbi))
  -- control B: item 93's field answers at the ONE ancestor it names, 4
  have _okUp : ∀ sp_m sp_i sp_c : SurfPos,
      SSLComments sp_scan sp_m → SIndent 4 sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented 4 .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map 4] sp_v :=
    fun sp_m sp_i sp_c h_ssl h_ind h_lit sp_v h_sbi =>
      _kslot sp_m (SBlockNode.emptyNode 7 .blockIn sp_scan sp_m h_ssl)
        sp_i sp_c h_ind h_lit sp_v h_sbi
  -- and neither reaches 2, the landing one frame further out
  fail_if_success
    have : ∀ sp_m sp_i sp_c : SurfPos,
        SSLComments sp_scan sp_m → SIndent 2 sp_m sp_i → GLit ':' sp_i sp_c →
        ∀ sp_v : SurfPos, SBlockIndented 2 .blockOut sp_c sp_v →
        ResumeFrames (DocStream dF sp_start) [FrameLevel.map 2] sp_v :=
      fun sp_m sp_i sp_c h_ssl h_ind h_lit sp_v h_sbi =>
        _kslot sp_m (SBlockNode.emptyNode 7 .blockIn sp_scan sp_m h_ssl)
          sp_i sp_c h_ind h_lit sp_v h_sbi
  fail_if_success
    have : ∀ sp_m sp_i sp_c : SurfPos,
        SSLComments sp_scan sp_m → SIndent 2 sp_m sp_i → GLit ':' sp_i sp_c →
        ∀ sp_v : SurfPos, SBlockIndented 2 .blockOut sp_c sp_v →
        ResumeFrames (DocStream dF sp_start) [FrameLevel.map 2] sp_v :=
      fun sp_m sp_i sp_c h_ssl h_ind h_lit sp_v h_sbi =>
        _route sp_v (SBlockMapEntry.explicit 6 sp_q sp_scan sp_m sp_i sp_c sp_v _h_qlit
          (SBlockIndented.empty 6 .blockOut sp_scan sp_m h_ssl) h_ind h_lit h_sbi)
  trivial

/-! **What the escape's premise reads is MEMBERSHIP**, so the payment's effect is
arithmetic on the list it hands over — `block_dispatch_deferred_stamp_offcol`
takes `k ∉ ns` since item 192.  At the innermost park of the four-level ladder
the park's own frame is 6, item 93's nearest ancestor is 4, and the chain above
it is `[4, 2, 0]`; the landings the runtime accepts are 0, 2, 4 and 6: -/

#guard !((0 : Nat) ∈ ([6] ++ [4] : List Nat))
#guard !((2 : Nat) ∈ ([6] ++ [4] : List Nat))
#guard (0 : Nat) ∈ ([6] ++ [4] ++ [4, 2, 0] : List Nat)
#guard (2 : Nat) ∈ ([6] ++ [4] ++ [4, 2, 0] : List Nat)
#guard (4 : Nat) ∈ ([6] ++ [4] ++ [4, 2, 0] : List Nat)
#guard (6 : Nat) ∈ ([6] ++ [4] ++ [4, 2, 0] : List Nat)

/-! …and those four landings are exactly the accepted ones.  The ladder of bare
`?` parks is this arm's own family — a `?` with nothing after it parks
`pendingMapValue`, where a `? a` parks the content instead: -/

#guard pins "?\n  ?\n    ?\n      ?\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL : =VAL : -MAP =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      ?\n  : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL : =VAL : -MAP =VAL : -MAP =VAL :w -MAP =VAL : -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      ?\n    : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL : =VAL : -MAP =VAL :w -MAP =VAL : -MAP =VAL : -MAP -DOC -STR")

/-! …the columns between them are refused before any dispatch runs, which is what
makes the membership branch a deferral of nothing, and the column past the
deepest frame is refused by §8.2.2's own check: -/

#guard pins "?\n  ?\n    ?\n      ?\n   : w\n" == ("scan-refused L4YAML.ScanError.trailingContent 4 3", "ERR L4YAML.ScanError.trailingContent 4 3")
-- item 826: accepted, a fifth mapping on the empty key
#guard pins "?\n  ?\n    ?\n      ?\n        : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP +MAP =VAL : =VAL :w -MAP =VAL : -MAP =VAL : -MAP =VAL : -MAP =VAL : -MAP -DOC -STR")

/-! …and the two-level base case, where the two-way union was already complete —
the park's own frame and the single ancestor are the whole chain, which is why
this family was paid at item 189 and the deeper ones were not: -/

#guard pins "?\n  ?\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL : =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n  : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL : =VAL :w -MAP =VAL : -MAP -DOC -STR")

/-! **The widening's own domain is NOT empty**, and this item does not claim it
is: the AWAITED-NODE lane — a `?` whose key arrives and whose landing is further
up — is the content park's, and `h_kslot`'s premise is that node.  Pinned here
so the re-index, when it is priced, is priced against a measured family: -/

#guard pins "?\n  ?\n    ? a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ? a\n  : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL : -MAP =VAL :w -MAP =VAL : -MAP -DOC -STR")
#guard pins "?\n  ?\n    ? a\n    : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :w -MAP =VAL : -MAP =VAL : -MAP -DOC -STR")
#guard pins "?\n  ?\n    ? a\n   : w\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 3", "ERR L4YAML.ScanError.trailingContent 3 3")
#guard pins "?\n  ?\n    ?\n      a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      a\n  : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL : -MAP =VAL :w -MAP =VAL : -MAP -DOC -STR")

/-! ## §15  The shadow that was a POLICY, and a carrier whose census is a LOOP
       (item 196)

§14 handed this item one line: *the `h_kslot` re-index, 6 declarations per wave
with a third wave into `entryKeyPack_of_dispatch.h_nodeV`, `h_compact`'s third
conjunct and `h_ivl`'s face; the payment that ends it is `h_kslot_up`'s
retirement*.  The payment survived measurement.  The price did not, and neither
did the reason the widening was needed.

**The widening was never what a landing wanted — the SHADOW was.**
`explFrameValueLine` takes both funders (the park's own `[187]` entry in
`h_expl`, the frames it stands inside in `h_kslot`) and answers with ONE, and
its own docstring has said since item 189 that this "shadows the second" and is
"one shape of `block_dispatch_deferred_stamp_offcol`".  `h_expl` is paid at
every `?`-opened park, so the `Or.inr` arm is dead there and `h_kslot` was
DISCARDED before it could reach any consumer: widening a field whose one reader
throws it away buys nothing.  The docstring also recorded a measurement — that
swapping the two arms builds green — and item 196 re-ran it rather than
spending on it: still green, at `c23541c3`, which is what a policy looks like
from inside.  So the payment is `frameChainUnion` at that lemma — item 192's
combinator, whose own docstring names this site — and what the re-index buys is
the ability to state the union's result.

**The census was circling a LOOP, which is why every wave read six.**

```
  pendingMapValue.h_kslot ──→ accum_content_pending ──→ …_indented.h_kslot
            ↑                                                   │
            │                                          explFrameValueLine
  colon_open_map_implicit                                        │
  colon_open_map_props ←── ImplicitKeyPack ←── entryKeyPack_of_dispatch.h_nodeV
```

Items 193–195 read this as a chain of waves and priced the next one; it has no
next one, it has a CYCLE, and the six declarations a wave reported were six arcs
of it seen from a different starting point.  **A wave census cannot see a loop:
it reports a frontier, and a frontier on a cycle is always the same size.**  The
fixpoint is the loop closed, and closing it is one edit or none — there is no
partial re-index, because the narrow and the wide shape cannot both feed the
same conjunct.

**A re-index's target list is a hypothesis too.**  Nine binders, chosen by
following the loop, measured 13 declarations / 56 errors.  Adding the two
block-lane parameters that LOOK like they belong (`accum_block_on_pendingBlock`,
`accum_block_on_pendingBlockContent`) measured 15 / more — and the reduced run
proves they were never forced: they read `pendingBlock.h_kslot`, a different
premise on the SEQUENCE lane, and a target list that includes them manufactures
surface. In the other direction the nine were not enough either: `PropsKeyPack`'s
conjunct, `pendingProps.h_kslot`, the flow frame's `key` pair, `h_compact_pair`
and two local `h_split` restatements only announced themselves when the build
reached them.  **The fixpoint is found by building, not by censusing** — a
census measures the wave it is standing in, even when nine binders move at once.

**And a lane that never asked for the chain is dragged in anyway.**
`accum_content_on_pendingBlock_indented` has no `?` frame of its own and wants
nothing from this item; it funds `ImplicitKeyPack`'s conjunct from the sequence
lane's still-narrow field, so it pays a one-element chain at nine sites.  A
shared carrier's re-index is not scoped by the lane that needs it. -/

/-- **The payment that retires `h_kslot_up`**, at its type.  Item 189 funded the
    park's nearest-ancestor field from a narrow parameter standing beside the
    chain on the same entry route; the composition that turns an entry route into
    the awaited-node reading — close this `?`'s entry around the completed KEY
    node, then take the ancestor's `s-indent(nv) ':'` line — narrows a LIST
    exactly as it narrowed one index, so the chain funds both fields and the
    narrow parameter has no caller left. -/
example {k : Nat} {sp_start sp_scan sp_ind : SurfPos} {nsU : List Nat}
    (h_lit : GLit '?' sp_ind sp_scan)
    (up : ∀ nv ∈ nsU, ∀ sp_v : SurfPos, SBlockMapEntry k sp_ind sp_v →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_v sp_i → GLit ':' sp_i sp_c →
      ∀ sp_w : SurfPos, SBlockIndented nv .blockOut sp_c sp_w →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_w) :
    ∀ nv ∈ nsU, ∀ sp_m : SurfPos, SBlockNode (k + 1) .blockIn sp_scan sp_m →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v :=
  fun nv hmem sp_m h_node sp_i sp_c h_iv h_clit sp_v h_sbi =>
    up nv hmem sp_m
      (SBlockMapEntry.explicitEmpty k sp_ind sp_scan sp_m h_lit
        (SBlockIndented.node k .blockOut sp_scan sp_m
          (L4YAML.Proofs.NodeProduction.SBlockNode_blockIn_to_blockOut h_node)))
      sp_i sp_c h_iv h_clit sp_v h_sbi

/-- **The shadow, gone.**  Both funders paid, and the result answers at the
    park's own index AND at an ancestor — which is exactly what the single
    answer could not do.  `frameChainUnion`'s `ns₁ ++ ns₂` is what carries it,
    so the two indices are two members of one list. -/
example {sp_start sp_scan sp_q : SurfPos}
    (h_qlit : GLit '?' sp_q sp_scan)
    (route : ∀ sp_v : SurfPos, SBlockMapEntry 4 sp_q sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail 4 sp_v sp_e →
      DocStream dF sp_start sp_e)
    (kslot : ∀ nv ∈ [2, 0], ∀ sp_m : SurfPos, SBlockNode 5 .blockIn sp_scan sp_m →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v) :
    ∃ ns : List Nat, (4 ∈ ns ∧ 2 ∈ ns ∧ 0 ∈ ns) ∧
      ∀ nv ∈ ns, ∀ sp_m : SurfPos, SBlockNode 5 .blockIn sp_scan sp_m →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v := by
  refine ⟨[4] ++ [2, 0], ⟨by simp, by simp, by simp⟩, ?_⟩
  rintro nv hmem
  rcases List.mem_append.mp hmem with h | h
  · rcases List.mem_cons.mp h with rfl | h'
    · exact fun sp_m h_node sp_i sp_c h_iv h_lit sp_v h_sbi =>
        ResumeFrames.one (route sp_v (SBlockMapEntry.explicit 4 sp_q sp_scan sp_m sp_i sp_c sp_v h_qlit
          (SBlockIndented.node 4 .blockOut sp_scan sp_m
            (L4YAML.Proofs.NodeProduction.SBlockNode_blockIn_to_blockOut h_node))
          h_iv h_lit h_sbi))
    · exact absurd h' (List.not_mem_nil)
  · exact kslot nv h

/-- **What the single answer could do, and where it stopped**, stated at the
    ladder's own widths so the refusal names an accepted landing rather than a
    variable.  The park is the innermost of three `?` frames, so its own entry
    stands at 4 and the accepted landings are 4, 2 and 0.  The control builds at
    4 and nowhere else: the index is fixed in the carrier's TYPE, which is the
    same fact `#guard !((2 : Nat) ∈ ([4] : List Nat))` states about the list
    `explFrameValueLine` used to hand over. -/
example {sp_start sp_scan sp_q : SurfPos}
    -- underscored: their only further use is inside `fail_if_success`, which
    -- discards the term it elaborates
    (_h_qlit : GLit '?' sp_q sp_scan)
    (_route : ∀ sp_v : SurfPos, SBlockMapEntry 4 sp_q sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail 4 sp_v sp_e →
      DocStream dF sp_start sp_e) :
    True := by
  -- control: the park's own frame answers at 4
  have _okOwn : ∀ sp_m : SurfPos, SBlockNode 5 .blockIn sp_scan sp_m →
      ∀ sp_i sp_c : SurfPos, SIndent 4 sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented 4 .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map 4] sp_v :=
    fun sp_m h_node sp_i sp_c h_iv h_lit sp_v h_sbi =>
      ResumeFrames.one (_route sp_v (SBlockMapEntry.explicit 4 sp_q sp_scan sp_m sp_i sp_c sp_v _h_qlit
        (SBlockIndented.node 4 .blockOut sp_scan sp_m
          (L4YAML.Proofs.NodeProduction.SBlockNode_blockIn_to_blockOut h_node))
        h_iv h_lit h_sbi))
  -- …and not at 2, the landing one frame further out
  fail_if_success
    have : ∀ sp_m : SurfPos, SBlockNode 5 .blockIn sp_scan sp_m →
        ∀ sp_i sp_c : SurfPos, SIndent 2 sp_m sp_i → GLit ':' sp_i sp_c →
        ∀ sp_v : SurfPos, SBlockIndented 2 .blockOut sp_c sp_v →
        ResumeFrames (DocStream dF sp_start) [FrameLevel.map 2] sp_v :=
      fun sp_m h_node sp_i sp_c h_iv h_lit sp_v h_sbi =>
        _route sp_v (SBlockMapEntry.explicit 4 sp_q sp_scan sp_m sp_i sp_c sp_v _h_qlit
          (SBlockIndented.node 4 .blockOut sp_scan sp_m
            (L4YAML.Proofs.NodeProduction.SBlockNode_blockIn_to_blockOut h_node))
          h_iv h_lit h_sbi)
  -- …nor at 0
  fail_if_success
    have : ∀ sp_m : SurfPos, SBlockNode 5 .blockIn sp_scan sp_m →
        ∀ sp_i sp_c : SurfPos, SIndent 0 sp_m sp_i → GLit ':' sp_i sp_c →
        ∀ sp_v : SurfPos, SBlockIndented 0 .blockOut sp_c sp_v →
        ResumeFrames (DocStream dF sp_start) [FrameLevel.map 0] sp_v :=
      fun sp_m h_node sp_i sp_c h_iv h_lit sp_v h_sbi =>
        _route sp_v (SBlockMapEntry.explicit 4 sp_q sp_scan sp_m sp_i sp_c sp_v _h_qlit
          (SBlockIndented.node 4 .blockOut sp_scan sp_m
            (L4YAML.Proofs.NodeProduction.SBlockNode_blockIn_to_blockOut h_node))
          h_iv h_lit h_sbi)
  trivial

/-! **The escape's premise is MEMBERSHIP** (`k ∉ ns` since item 192), so the
payment's effect is arithmetic on the list handed over.  At the innermost park
of the three-level ladder the shadow handed `[4]` — the park's own frame alone —
and the union hands `[4] ++ [2, 0]`, the accepted landings being 4, 2 and 0: -/

#guard !((0 : Nat) ∈ ([4] : List Nat))
#guard !((2 : Nat) ∈ ([4] : List Nat))
#guard (4 : Nat) ∈ ([4] : List Nat)
#guard (0 : Nat) ∈ ([4] ++ [2, 0] : List Nat)
#guard (2 : Nat) ∈ ([4] ++ [2, 0] : List Nat)
#guard (4 : Nat) ∈ ([4] ++ [2, 0] : List Nat)

/-! **The shadow's own family, at the runtime.**  It is NOT §14's bare-`?`
ladder: a key ARRIVES here (`a: b` inside the innermost `?`'s key slot), which
is what puts the landing on `entryKeyPack_of_dispatch`'s landed branch and makes
`h_nodeV` — `explFrameValueLine`'s result — the datum the `:` reads.  One frame
is complete without any chain, because the park's own entry is the only
ancestor: -/

#guard pins "?\n  a: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :a =VAL :b -MAP =VAL :w -MAP -DOC -STR")

/-! **At TWO frames the shadow starts costing**, one rung shallower than §14's
chain did — the union of the two funders already in scope covers both landings,
and answering with one of them missed the outer: -/

#guard pins "?\n  ?\n    a: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    a: b\n  : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL :w -MAP =VAL : -MAP -DOC -STR")

/-! …and at three and four the union of two is no longer enough either, which is
why the field had to become a chain and not merely a pair: -/

#guard pins "?\n  ?\n    ?\n      a: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      a: b\n  : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : -MAP =VAL :w -MAP =VAL : -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      a: b\n    : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL :w -MAP =VAL : -MAP =VAL : -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      ?\n        a: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : -MAP =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      ?\n        a: b\n      : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL :w -MAP =VAL : -MAP =VAL : -MAP =VAL : -MAP -DOC -STR")

/-! **The KEY's own column is a different reading**, and this is the
discriminator the ladder hides: at `2k` the `:` is a SIBLING entry inside the
mapping the key opened (`=VAL : =VAL :w` within the inner `+MAP`), not any
frame's value line — so the value-line landings are the `?` columns 0, 2, …,
2(k-1) and nothing else.  A payment counted against `2k` would be counted
against an input this branch never sees: -/

#guard pins "?\n  ?\n    a: b\n    : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :b =VAL : =VAL :w -MAP =VAL : -MAP =VAL : -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      a: b\n      : w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL :a =VAL :b =VAL : =VAL :w -MAP =VAL : -MAP =VAL : -MAP =VAL : -MAP -DOC -STR")

/-! …and every column between the frames is refused before any dispatch runs,
which is what makes the membership branch a deferral of nothing.  Note the two
different refusals: inside the ladder it is `trailingContent`, but past the
deepest frame at one level it is `invalidBareDocument` — §9.2's check, not
§8.2.2's, because there is no open frame left for the `:` to be misindented
against: -/

#guard pins "?\n  ?\n    a: b\n : w\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 1", "ERR L4YAML.ScanError.trailingContent 3 1")
#guard pins "?\n  ?\n    a: b\n   : w\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 3", "ERR L4YAML.ScanError.trailingContent 3 3")
#guard pins "?\n  ?\n    a: b\n     : w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 3 5", "ERR L4YAML.ScanError.invalidBareDocument 3 5")
#guard pins "?\n  a: b\n   : w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 2 3", "ERR L4YAML.ScanError.invalidBareDocument 2 3")

/-! **The props twin travels the same loop**, which is why `pendingProps.h_kslot`
had to widen with the rest — a decorated key inside nested `?` frames lands the
same way: -/

#guard pins "?\n  ?\n    &p a: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL &p :a =VAL :b -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! ## §16  The twin existed at the NEIGHBORING CASCADE (item 197)

Item 194's §13 closed by naming its residue precisely: *`h_res_land`'s type
bottoms its stack at `SLYamlStream sp_start`… a landing inside a still-open `?`
frame wants `ResumeFrames (ExplValueLine …)` instead.  The residue is a BOTTOM,
not a missing field.*  Item 196 put it first on the remaining list.  Re-running
the measurement that sentence rests on — §9's rule, applied to our own plan —
leaves the diagnosis standing and splits the residue in two.

**The eighth diagnosis: THE SAME PARK, THE SAME QUESTION, TWO LANDING CASCADES,
AND ONLY ONE OF THEM TOOK BOTH BOTTOMS.**  After 188 MISSING, 189 SHADOWED, 190
UNSTATABLE, 191 NOT-COMPOSED, 192 RETIRED-A-PARAMETER, 193
THE-TWIN-THAT-IS-NOT-A-TWIN, 194 ALREADY-A-PARAMETER and 195 ALREADY-A-FIELD.
`pendingContent` carries BOTH resume faces — `h_framesS` at the stream and
`h_framesV` at the frame's value line (item 108) — and the CONTENT dispatch's key
pack has taken both ever since: `entryKeyPack_of_dispatch` binds
`h_dframes`/`h_dframesV` as a PAIR and pops them with the very same
`ResumeFrames.resumeAt`, which is what lets its dedent branch hand the pack a
real value-line twin.  Sixty-five items later the BLOCK dispatch's `:`/`?`
landing got `h_res_land` — **one** bottom, paid from `h_framesS` alone — and
`accum_block_on_closeThenBlock` has carried a one-sided `h_mapF` since.  The
field the residue wanted was on the park, was paid, and was already being spent
one cascade over.

**The ASYMMETRY is the finding, and no instrument in this file can see it.**
The FLIP counts a field's sites, and `h_framesV` has sites.
`FlipConsumerSurface` counts the escape's applications, and this moves none.
What names it is a COMPARISON of two parameter lists that answer the same
question about the same park — and nothing derives one from the other, so the
check has to be made deliberately.  Item 193's punt pointed straight at it
(*the MAPPING lane's carrier, not this park's frames*) and read as naming a
field that does not exist, because the lane it is written on is the SEQUENCE
lane, where it does not.

| the ask item 194 handed forward | measured here | verdict |
|---|---|---|
| the dedent into a still-open frame wants the value-line bottom | `?⏎  ?⏎    a: b⏎  ? c⏎: w` and `?⏎  ?⏎    - a⏎  ? b⏎: w` both accepted, both leaving the root's `: w` owed | **the bottom is right** |
| one residue | TWO — the MAPPING lane has the carrier (`pendingContent.h_framesV`, `pendingMapValue.h_framesV`), the SEQUENCE lane has none | **PAID on the mapping lane**; the sequence lane is a constructor field and its own item |
| only the `?` opener can spend a value-line carrier (item 196's note) | that note is about the NESTED reading, whose side condition is `nv + 1 ≤ k`.  The DEDENT reading admits the `:` too: `?⏎  ?⏎    a: b⏎  : c⏎  : d⏎: w` spends the frame's own line at the first `:` and opens a SIBLING entry at the second | **both openers take the arm** |

**And item 93's punt at `colon_open_map` read the field's question backwards.**
It said *a `[189]` empty-key entry's value is `s-l+block-node` — no compact
mapping heads an explicit key from this park*, which is a fact about frames this
park's entry would HEAD.  `h_kslot` asks only for a `:` line still owed once the
awaited value completes, and a frame the park stands INSIDE owes exactly that.
Same shape as item 194's correction, on a different field: a punt names what is
missing and does not survey what the field means. -/

/-- **The landing hop, at the value-line bottom** — item 173's term verbatim,
    at the other instance of `ResumeFrames`' own parameter.  `resumeAt` was
    written bottom-polymorphic at item 108 and has been available at this
    instance ever since; what was missing was a parameter to hand the result
    to. -/
example {k nv : Nat} {sp_start sp_scan sp_land : SurfPos} {ks : List FrameLevel}
    (framesV : ∀ sp_mid : SurfPos, SSLComments sp_scan sp_mid →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_mid)
    (h_ssl : SSLComments sp_scan sp_land) (hmem : FrameLevel.map k ∈ ks) :
    ∃ ks' : List FrameLevel, (∀ fr ∈ ks', fr.width ≤ k) ∧
      ∀ sp_end : SurfPos, SCompactMapTail k sp_land sp_end →
        ResumeFrames (ExplValueLine dF sp_start nv) ks' sp_end :=
  let ⟨ks', hw, cont⟩ := (framesV sp_land h_ssl).resumeAt hmem
  ⟨ks', hw.le, cont⟩

/-- **…and the spend**: the landed entry conses onto the resumed level, the
    levels below close, and what is reached is the frame's unpaid value line —
    which is `h_explUp_chain`'s body at one member, and so `pendingMapValue`'s
    `h_kslot` at one member.  `resumeFrameRoute` is item 109's route with the
    bottom taken as a parameter, exactly as `resumeMapRouteF` already was. -/
example {k nv : Nat} {sp_start sp_land sp_key : SurfPos} {ks : List FrameLevel}
    (h_ind : SIndent k sp_land sp_key)
    (cont : ∀ sp_end : SurfPos, SCompactMapTail k sp_land sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end) :
    ∀ sp_v : SurfPos, SBlockMapEntry k sp_key sp_v →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_v sp_i → GLit ':' sp_i sp_c →
      ∀ sp_w : SurfPos, SBlockIndented nv .blockOut sp_c sp_w →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_w :=
  resumeFrameRoute h_ind cont

/-- **The `:` half at its own entry**, which item 93 punted: the empty-key entry
    `[189]` opens completes with the awaited value, and the value line owed
    underneath is the frame the resumed level stands in. -/
example {k nv : Nat} {sp_start sp_land sp_ind sp_scan' : SurfPos} {ks : List FrameLevel}
    (h_ind : SIndent k sp_land sp_ind) (h_lit : GLit ':' sp_ind sp_scan')
    (cont : ∀ sp_end : SurfPos, SCompactMapTail k sp_land sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end) :
    ∀ sp_m : SurfPos, SBlockNode (k + 1) .blockIn sp_scan' sp_m →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_m sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v :=
  fun sp_m h_node =>
    resumeFrameRoute h_ind cont sp_m
      (SBlockMapEntry.emptyKeyNode k sp_ind sp_scan' sp_m h_lit
        (L4YAML.Proofs.NodeProduction.SBlockNode_blockIn_to_blockOut h_node))

/-- **The bottom is what decides, and the controls are both positive.**  The two
    stacks differ in nothing but `ResumeFrames`' parameter, and both pop and
    both route; what the STREAM-bottomed one cannot do is answer with a value
    line, because closing it commits the `?` entry to its `e-node` value
    (`ResumeFrames`' own docstring, item 108).  That is the whole content of
    item 194's "the residue is a BOTTOM", stated so this file checks it. -/
example {k nv : Nat} {sp_start sp_land sp_key : SurfPos} {ks : List FrameLevel}
    -- underscored because the second control's only use is inside
    -- `fail_if_success`, which discards the term it elaborates
    (_h_ind : SIndent k sp_land sp_key)
    (_contS : ∀ sp_end : SurfPos, SCompactMapTail k sp_land sp_end →
      ResumeFrames (DocStream dF sp_start) ks sp_end)
    (_contV : ∀ sp_end : SurfPos, SCompactMapTail k sp_land sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end) :
    True := by
  -- control A: the stream-bottomed stack routes the entry, which is item 173
  have _okS : ∀ sp_v : SurfPos, SBlockMapEntry k sp_key sp_v →
      DocStream dF sp_start sp_v :=
    resumeFrameRoute _h_ind _contS
  -- control B: the value-line-bottomed stack routes it just as well, to its
  -- own bottom — so the refusal below is not about the route
  have _okV : ∀ sp_v : SurfPos, SBlockMapEntry k sp_key sp_v →
      ExplValueLine dF sp_start nv sp_v :=
    resumeFrameRoute _h_ind _contV
  fail_if_success
    have : ∀ sp_v : SurfPos, SBlockMapEntry k sp_key sp_v →
        ExplValueLine dF sp_start nv sp_v :=
      resumeFrameRoute _h_ind _contS
  trivial

/-- **The union answers at BOTH readings, and neither alone answers at both.**
    `question_open_map` composes the nested chain a caller filled in
    (`h_explUp_chain`) with the dedent reading this item adds, and the landed
    `:` decides by membership — so a park reached by either route carries what
    the other would have carried.  Stated at the three-frame ladder: the nested
    caller hands `[4]`, the dedent arm hands `0`, and the union answers at
    both. -/
example {k : Nat} {sp_start sp_land sp_ind : SurfPos} {ks : List FrameLevel}
    (h_ind : SIndent k sp_land sp_ind)
    (nested : ∀ nv ∈ [4], ∀ sp_v : SurfPos, SBlockMapEntry k sp_ind sp_v →
      ExplValueLine dF sp_start nv sp_v)
    (cont : ∀ sp_end : SurfPos, SCompactMapTail k sp_land sp_end →
      ResumeFrames (ExplValueLine dF sp_start 0) ks sp_end) :
    (∃ ns : List Nat, ∀ nv ∈ ns, ∀ sp_v : SurfPos, SBlockMapEntry k sp_ind sp_v →
      ExplValueLine dF sp_start nv sp_v) ∨ True :=
  frameChainUnion (Or.inl ⟨[4], nested⟩)
    (Or.inl ⟨[0], frameChainOneTest (a := 0) (resumeFrameRoute h_ind cont)⟩)

/-- …and the membership that makes the union load-bearing: the nested chain
    alone cannot answer at the dedent's index, and the dedent chain alone cannot
    answer at the nested one.  `#guard`s below state the same arithmetic the
    `by simp` membership proofs discharge inside the openers. -/
example {k : Nat} {sp_start sp_ind : SurfPos}
    (chain : ∀ nv ∈ ([4] ++ [0] : List Nat), ∀ sp_v : SurfPos,
      SBlockMapEntry k sp_ind sp_v → ExplValueLine dF sp_start nv sp_v) :
    (∀ sp_v : SurfPos, SBlockMapEntry k sp_ind sp_v → ExplValueLine dF sp_start 4 sp_v) ∧
    (∀ sp_v : SurfPos, SBlockMapEntry k sp_ind sp_v → ExplValueLine dF sp_start 0 sp_v) :=
  ⟨chain 4 (by simp), chain 0 (by simp)⟩

#guard !((0 : Nat) ∈ ([4] : List Nat))
#guard !((4 : Nat) ∈ ([0] : List Nat))
#guard (0 : Nat) ∈ ([4] ++ [0] : List Nat)
#guard (4 : Nat) ∈ ([4] ++ [0] : List Nat)

/-! **The PAID family, at the runtime.**  A mapping-lane park whose content has
arrived, dedenting to a still-open level that stands inside an outer `?` frame.
The landing's entry joins that level (`=VAL :c` inside the inner `+MAP`) and the
root's `: w` is spent AFTER the level closes — which is the reading
`ResumeFrames (ExplValueLine …)` states and the stream bottom cannot: -/

#guard pins "?\n  ?\n    a: b\n  ? c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : =VAL :c =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      a: b\n  ? c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : -MAP =VAL : =VAL :c =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      a: b\n    ? c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : =VAL :c =VAL : -MAP =VAL : -MAP =VAL :w -MAP -DOC -STR")
-- …and a level that is a plain `k:` rather than a `?` chains onto the same
-- bottom, so the arm is not a `?`-ladder reading.
#guard pins "?\n  k:\n    a: b\n  ? c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k +MAP =VAL :a =VAL :b -MAP =VAL :c =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! **The `:` half has its own inputs**, which is why both openers take the arm.
The FIRST `:` at the frame's column is the frame's own value line — item 51's
`colon_open_map_explicit`, not this arm — and the SECOND is a sibling entry in
the level the frame keyed, with the root's line still owed underneath: -/

#guard pins "?\n  ?\n    a: b\n  : c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL :c -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    a: b\n  : c\n  : d\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL :c =VAL : =VAL :d -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    a: b\n  ? c\n  : d\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : =VAL :c =VAL :d -MAP =VAL :w -MAP -DOC -STR")

/-! **The SERVED row, unchanged** — a landing at the outermost mapping gives the
root a second entry and ends the stream, which is the bottom item 173 already
pays.  The two rows differ in the landing's column alone: -/

#guard pins "?\n  ?\n    a: b\n? c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :b -MAP =VAL : -MAP =VAL : =VAL :c =VAL :w -MAP -DOC -STR")

/-! …and the columns between the levels are refused before any dispatch runs, so
the membership branch defers nothing: -/

#guard pins "?\n  ?\n    a: b\n   ? c\n: w\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 3", "ERR L4YAML.ScanError.trailingContent 3 3")
#guard pins "?\n  ?\n    a: b\n ? c\n: w\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 1", "ERR L4YAML.ScanError.trailingContent 3 1")

/-! **The half this item does NOT pay**, pinned so the next one measures it
rather than rediscovering it.  The same shape off a SEQUENCE-lane park:
`pendingBlockContent` carries `h_closeF` (stream-bottomed, item 99) and
`h_kslotUp` (value-line-bottomed with NO level on top — the `ks = []` reading,
item 191), and what this landing needs is the value-line bottom with the levels
between.  That is a constructor field on `pendingBlock` and
`pendingBlockContent`, priced by its own census: -/

#guard pins "?\n  ?\n    - a\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! ## §17  The lane that carried one bottom (item 198)

Item 197 found the CONTENT dispatch's key pack taking both bottoms since item
108 while the BLOCK dispatch's landing took one, and named the sequence lane's
half of the residue as the next item.  Measured, that half is a LANE, and the
asymmetry is a census rather than a pair:

| face | stream bottom | value-line bottom |
|---|---|---|
| `pendingContent` | `h_framesS` (99) | `h_framesV` (108) |
| `pendingMapValue`, dedent face | `h_frames` (99) | `h_framesV` (108) |
| `pendingMapValue`, close face | `h_closeF` (99) | `h_closeFV` (108) |
| `pendingProps`, node face | `h_closeF` (153) | `h_closeFV` (153) |
| `pendingProps`, ENTRY face | `h_closeFE` (155) | — |
| `pendingBlock` | `h_closeF` (99/155) | — **until item 198** |
| `pendingBlockContent` | `h_closeF` (99/155) | — **until item 198** |
| relay `h_valF` (155) | ✓ | — **until item 198** |
| relay `h_mapF` (173) | ✓ | `h_mapFV` (197) |

Every MAPPING-lane face carries both.  Every SEQUENCE-lane face carried one.
And the door the mapping lane's stack crosses INTO the sequence lane — item
155's `h_valF`, the closed value park's awaited node read as frames — is
stream-bottomed, while both of its payers hold `pendingMapValue.h_closeFV`
in the same pattern, bound to `_`.  Unlike item 197's finding this one an
instrument CAN re-derive: it is a census over the park constructors, and the
one row still reading `—` is named in it.

**§17.1 — the hop.**  The park's collection closes on the landing's comments
with a `nil` tail, and `resumeAt` — indifferent to the bottom since item 108 —
pops the levels the dedent ended: -/

example {sp_start sp_scan sp_land : SurfPos} {n k nv : Nat} {ks : List FrameLevel}
    (closeFV : ∀ sp_mid : SurfPos, SSLComments sp_scan sp_mid →
      ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end)
    (h_ssl : SSLComments sp_scan sp_land) (hmem : FrameLevel.map k ∈ ks) :
    ∃ ks' : List FrameLevel, (∀ fr ∈ ks', fr.width ≤ k) ∧
      ∀ sp_end : SurfPos, SCompactMapTail k sp_land sp_end →
        ResumeFrames (ExplValueLine dF sp_start nv) ks' sp_end := by
  obtain ⟨ks', h_w, cont⟩ :=
    (closeFV sp_land h_ssl sp_land (SCompactSeqTail.nil n sp_land)).resumeAt hmem
  exact ⟨ks', h_w.le, cont⟩

/-! **§17.2 — the spend**, which is item 197's route read at this bottom.  The
opener's entry lands in the level, and what is still owed underneath is the
enclosing frame's `s-indent(nv) ':'` line rather than the finished stream: -/

example {sp_start sp_land sp_key : SurfPos} {k nv : Nat} {ks : List FrameLevel}
    (h_ind : SIndent k sp_land sp_key)
    (cont : ∀ sp_end : SurfPos, SCompactMapTail k sp_land sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end) :
    ∀ sp_v : SurfPos, SBlockMapEntry k sp_key sp_v → ExplValueLine dF sp_start nv sp_v :=
  resumeFrameRoute h_ind cont

/-! **§17.3 — the residue is the BOTTOM**, positive controls first: each stack
answers its own, and the stream-bottomed one cannot answer the frame's line.
This is item 194's finding, re-checked on the lane that lacked the field. -/

example {sp_start sp_land : SurfPos} {ks : List FrameLevel}
    (hS : ResumeFrames (DocStream dF sp_start) ks sp_land) :
    DocStream dF sp_start sp_land := hS.close

example {sp_start sp_land : SurfPos} {nv : Nat} {ks : List FrameLevel}
    (hV : ResumeFrames (ExplValueLine dF sp_start nv) ks sp_land) :
    ExplValueLine dF sp_start nv sp_land := hV.close

example {sp_start sp_land : SurfPos} {_nv : Nat} {ks : List FrameLevel}
    (_hS : ResumeFrames (DocStream dF sp_start) ks sp_land) : True := by
  fail_if_success
    have : ExplValueLine dF sp_start _nv sp_land := _hS.close
  trivial

/-! **§17.4 — and `h_kslotUp` is not this field under another name.**  That
field (items 190/191) answers a LIST of ancestor frames DIRECTLY, which is
exactly the `ks = []` reading — it converts both ways — and a LEVEL is not
reachable from it.  Neither field subsumes the other: one generalizes over
ancestors, the other over the levels below them. -/

example {sp_start sp_land : SurfPos} {nv : Nat} (h : ExplValueLine dF sp_start nv sp_land) :
    ResumeFrames (ExplValueLine dF sp_start nv) [] sp_land :=
  ResumeFrames.bottom sp_land h

example {sp_start sp_land : SurfPos} {nv : Nat}
    (h : ResumeFrames (ExplValueLine dF sp_start nv) [] sp_land) :
    ExplValueLine dF sp_start nv sp_land := h.close

example {sp_start sp_land : SurfPos} {_k nv : Nat} {_ks : List FrameLevel}
    (_h : ExplValueLine dF sp_start nv sp_land) : True := by
  fail_if_success
    have : ResumeFrames (ExplValueLine dF sp_start nv) (_k :: _ks) sp_land :=
      ResumeFrames.bottom sp_land _h
  trivial

/-! **§17.5 — the crossing itself**, `h_valFV` → the new `pendingBlock` field.
The landed `-` opens the collection that FILLS the closed park's awaited node,
and the value-line face's widths already run to the park's own level inclusive
(item 150's stagger) — so unlike `h_closeF`'s crossing, which conses `nv ::`,
this one moves the list unchanged: -/

example {sp_start sp_scan sp_land sp_key sp_scan' : SurfPos} {n k nv : Nat} {ks : List FrameLevel}
    (closeFV : ∀ sp_mid : SurfPos, SBlockNode (n + 1) .blockIn sp_scan sp_mid →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_mid)
    (hnk : n < k) (h_ssl : SSLComments sp_scan sp_land)
    (h_ind : SIndent k sp_land sp_key) (h_dash : GLit '-' sp_key sp_scan')
    (h_gnot : GNot SNsChar sp_scan') :
    ∀ sp_mid : SurfPos, SBlockIndented k .blockIn sp_scan' sp_mid →
      ∀ sp_end : SurfPos, SCompactSeqTail k sp_mid sp_end →
        ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end :=
  fun _ h_indented sp_end h_tail =>
    closeFV sp_end (nestedBlockSeq hnk h_ssl
      (L4YAML.Proofs.NodeProduction.SBlockSeqEntries_of_compactTail
        h_ind h_dash h_gnot h_indented h_tail))

/-! **The domain, measured before the field was priced.**  The landing is a
SIBLING inside the mapping the collection stands in, at both indicators and on
both parks — the entry-content park (`- a`) and the empty-entry park (`-`): -/

#guard pins "?\n  ?\n    - a\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    - a\n  : c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a -SEQ =VAL :c -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    -\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL : -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    -\n  : c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL : -SEQ =VAL :c -MAP =VAL :w -MAP -DOC -STR")

/-! …the DEDENT straight to the outermost frame, where the landing's own line
is the frame's value line and the stack is the `ks = []` reading: -/

#guard pins "?\n  ?\n    - a\n? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a -SEQ =VAL : -MAP =VAL : =VAL :b =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL :a -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  -\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL : -SEQ =VAL :w -MAP -DOC -STR")

/-! …and the DEPTH, which is why the stack is a list and not an index — one
landing pops two levels, the other one: -/

#guard pins "?\n  ?\n    ?\n      - a\n? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ =VAL :a -SEQ =VAL : -MAP =VAL : -MAP =VAL : =VAL :b =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    ?\n      - a\n    ? b\n  : v\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP +SEQ =VAL :a -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :v -MAP =VAL :w -MAP -DOC -STR")

/-! The CONTROLS: the same shape with no open frame at all is refused before any
dispatch runs, so the arm's membership branch defers nothing the runtime can
reach — and the one accepted control is the mapping-VALUE lane, whose bottom is
the finished stream and which item 99 has served all along: -/

#guard pins "- a\nb: 2\n" == ("scan-refused L4YAML.ScanError.trailingContent 1 0", "ERR L4YAML.ScanError.trailingContent 1 0")
#guard pins "- a\n? b\n: w\n" == ("scan-refused L4YAML.ScanError.trailingContent 1 0", "ERR L4YAML.ScanError.trailingContent 1 0")
#guard pins "k:\n  - a\nb: 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +SEQ =VAL :a -SEQ =VAL :b =VAL :2 -MAP -DOC -STR")

/-! **The row this item does NOT pay**, pinned so the next one measures it
rather than rediscovering it: the props lane's ENTRY face (`h_closeFE`) is the
last one-sided row in the census above, so the three entry-content producers
that relay it punt the new field. -/

/-! ## §18  The row that closed the census (item 199)

Item 198's census left exactly one face carrying a stream bottom with nothing
beside it — `pendingProps.h_closeFE`, the props park's ENTRY face (the awaited
node, then the enclosing collection's tail at `ne`, then the still-open mapping
levels).  Its NODE face has had its pair since item 153.  With
`h_closeFEV` the census reads:

| park | stream | value-line |
|---|---|---|
| `pendingContent` | 1 | 1 |
| `pendingProps` | 2 | 2 |
| `pendingBlockContent` | 1 | 1 |
| `pendingBlock` | 1 | 1 |
| `pendingMapValue` | 2 | 2 |
| **TOTAL** | **7** | **7** |

**The item cost one constructor field and no relay.**  `h_closeFE`'s single
producer is `accum_content_on_pendingBlock_indented`, which pays it from
`pendingBlock.h_closeF`; item 198 gave that same lemma `h_closeFV_old`, so the
twin is paid from a parameter already in scope.  Two of the field's six
producers are verbatim RELAYS, and a flip cannot see them: deleting the
`∨ True` errors where the disjunction is built or destructed, not where the
field is passed through, so the flip reads 5 sites of 6.

**§18.1 — the specialization is the field's own side condition.**  The park
carries `n = ne + 1`; the landing names `k` with `n = k + 1`; the field carries
no cover, so `ne = k` is the whole step: -/

example {sp_start sp_node : SurfPos} {n ne k nv : Nat} {ks : List FrameLevel}
    (hne : n = ne + 1) (hk : n = k + 1)
    (r : ∀ sp_m : SurfPos, SBlockNode n .blockIn sp_node sp_m →
      ∀ sp_end : SurfPos, SCompactSeqTail ne sp_m sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end) :
    ∀ sp_m : SurfPos, SBlockNode (k + 1) .blockIn sp_node sp_m →
      ∀ sp_end : SurfPos, SCompactSeqTail k sp_m sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end := by
  obtain rfl : ne = k := by omega
  subst hk
  exact r

/-! …and without the equation there is nothing to specialize: -/

example {sp_start sp_node : SurfPos} {n ne _k nv : Nat} {ks : List FrameLevel}
    (_r : ∀ sp_m : SurfPos, SBlockNode n .blockIn sp_node sp_m →
      ∀ sp_end : SurfPos, SCompactSeqTail ne sp_m sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end) : True := by
  fail_if_success
    have : ∀ sp_m : SurfPos, SBlockNode (_k + 1) .blockIn sp_node sp_m →
        ∀ sp_end : SurfPos, SCompactSeqTail _k sp_m sp_end →
        ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end := _r
  trivial

/-! **§18.2 — the fold**, which is the stream face's verbatim: the props run's
node goes into the entry-content park's face, and what the stack stands on is
all that differs. -/

example {sp_start sp_node sp_scan' : SurfPos} {k nv : Nat} {ks : List FrameLevel}
    (closeFEV : ∀ sp_m : SurfPos, SBlockNode (k + 1) .blockIn sp_node sp_m →
      ∀ sp_end : SurfPos, SCompactSeqTail k sp_m sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end)
    (h_nodeAt : ∀ sp_mid : SurfPos, SSLComments sp_scan' sp_mid →
      SBlockNode (k + 1) .blockIn sp_node sp_mid) :
    ∀ sp_mid : SurfPos, SSLComments sp_scan' sp_mid →
      ∀ sp_end : SurfPos, SCompactSeqTail k sp_mid sp_end →
        ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end :=
  fun sp_mid h_ssl sp_end h_tail => closeFEV sp_mid (h_nodeAt sp_mid h_ssl) sp_end h_tail

/-! **§18.3 — and the stream-bottomed entry face cannot stand in for it**, which
is why relaying `h_closeFE` through the same fold was never the answer: -/

example {sp_start sp_node sp_scan' : SurfPos} {k _nv : Nat} {ks : List FrameLevel}
    (_closeFE : ∀ sp_m : SurfPos, SBlockNode (k + 1) .blockIn sp_node sp_m →
      ∀ sp_end : SurfPos, SCompactSeqTail k sp_m sp_end →
      ResumeFrames (DocStream dF sp_start) ks sp_end)
    (_h_nodeAt : ∀ sp_mid : SurfPos, SSLComments sp_scan' sp_mid →
      SBlockNode (k + 1) .blockIn sp_node sp_mid) : True := by
  fail_if_success
    have : ∀ sp_mid : SurfPos, SSLComments sp_scan' sp_mid →
        ∀ sp_end : SurfPos, SCompactSeqTail k sp_mid sp_end →
          ResumeFrames (ExplValueLine dF sp_start _nv) ks sp_end :=
      fun sp_mid h_ssl sp_end h_tail => _closeFE sp_mid (_h_nodeAt sp_mid h_ssl) sp_end h_tail
  trivial

/-! From there §17 carries it: the park's collection closes on the landing's
comments with a `nil` tail, `resumeAt` pops the levels the dedent ended, and
`resumeFrameRoute` (item 197) routes the opener's entry into the level with the
enclosing frame's line still owed.

**The domain**, measured before the field was priced — item 198's family with a
`[96]` property run on the entry's node, at both indicators and both readings: -/

#guard pins "?\n  ?\n    - &p a\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL &p :a -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    - &p a\n  : c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL &p :a -SEQ =VAL :c -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    - &p a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL &p :a -SEQ =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  - &p a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL &p :a -SEQ =VAL :w -MAP -DOC -STR")

/-! …with a TAG run, and with both, since the park's `ha`/`ht` are independent
indices and the field is stated over neither: -/

#guard pins "?\n  ?\n    - !!str a\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL <tag:yaml.org,2002:str> :a -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    - &p !!str a\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL &p <tag:yaml.org,2002:str> :a -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! …and with the node on the NEXT line, which is the shape the ENTRY face is
named for — the run parks, the node arrives across a break, and the entry is
still the one the collection owes: -/

#guard pins "?\n  ?\n    - &p\n      a\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL &p :a -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    - &p\n  ? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +SEQ =VAL &p : -SEQ =VAL : =VAL :b =VAL : -MAP =VAL :w -MAP -DOC -STR")

/-! The CONTROLS: the same run with no open frame is refused before any dispatch
runs, the mapping-VALUE lane is the accepted one item 99 has served all along,
and the undecorated row is item 198's, unchanged — the properties ride and
nothing else moves: -/

#guard pins "- &p a\nb: 2\n" == ("scan-refused L4YAML.ScanError.trailingContent 1 0", "ERR L4YAML.ScanError.trailingContent 1 0")
#guard pins "k:\n  - &p a\nb: 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +SEQ =VAL &p :a -SEQ =VAL :b =VAL :2 -MAP -DOC -STR")

/-! ## §19  Payable is not informative (item 200)

Items 198 and 199 closed the bottom census by asking each park CONSTRUCTOR
whether it carried both bottoms.  This item asks the SITES a different
question.  Several of the park's fields stand in an implication: one is the
other at `ks = []`, because `ResumeFrames P [] sp` is `P sp` under one
constructor.  Wherever a site pays the stronger and punts the weaker, the punt
is payable by construction — no new datum, no new parameter, no measurement.
Over the park family the pairs are `h_kslot`/`h_closeFV` (on `pendingBlock` and
on `pendingBlockContent`), `h_kslotE`/`h_closeFEV`, and `h_vpack`/`h_framesV`,
and at `df6b3e15` they read FOUR such sites:

| site | pair | payable from | paid here |
|---|---|---|---|
| `accum_block_on_pendingBlock` (`- - a`) | `h_kslot`/`h_closeFV` | the enclosing park's OWN stack | **yes** |
| `accum_block_on_closeThenBlock` (`? - a`) | `h_kslot`/`h_closeFV` | `ks = []` only | no |
| `accum_step_flow` (`[a]` close) | `h_vpack`/`h_framesV` | `ks = []` only | no |
| `accum_step_flow` (`{x: y}` close) | `h_vpack`/`h_framesV` | `ks = []` only | no |

Items 198 and 199 named the first two and neither of the last two; the flow
lane was the NEXT entry on item 199's list and the census reaches it one item
early.  **But payable is not informative.**  Three of the four can only be paid
by restating a field the park already carries, and the one door that spends a
value-line stack cannot use the result.  So only the first is paid, and the
other three punts keep their `Or.inr trivial` with the measurement written
beside them — a restatement would hide the gap from the very instrument that
found it.

**§19.1 — the implication.**  `pendingBlock.h_kslot` IS `h_closeFV` at
`ks = []`: the payload is `ExplValueLine` spelled out, and `ResumeFrames.bottom`
is the whole step. -/

example {sp_start sp_scan : SurfPos} {n nv : Nat}
    (kslot : ∀ sp_m : SurfPos, SBlockIndented n .blockIn sp_scan sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail n sp_m sp_e →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_e sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v) :
    ∃ (nv : Nat) (ks : List FrameLevel),
      ∀ sp_mid : SurfPos, SBlockIndented n .blockIn sp_scan sp_mid →
      ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end :=
  ⟨nv, [], fun sp_mid h_bi sp_end h_tail =>
    ResumeFrames.bottom sp_end (kslot sp_mid h_bi sp_end h_tail)⟩

/-! …and the flow lane's pair is the same implication with the ancestor LIST in
front of it (item 191's shape): the list is where it is decided, not the
payload. -/

example {sp_start sp_scan : SurfPos} {ns : List Nat} {nv : Nat} (hmem : nv ∈ ns)
    (vpack : ∀ nv ∈ ns, ∀ sp_mid sp_i sp_c : SurfPos, SSLComments sp_scan sp_mid →
      SIndent nv sp_mid sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v) :
    ∃ (nv : Nat) (ks : List FrameLevel),
      ∀ sp_mid : SurfPos, SSLComments sp_scan sp_mid →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_mid :=
  ⟨nv, [], fun sp_mid h_ssl =>
    ResumeFrames.bottom sp_mid
      (fun sp_i sp_c h_iv h_lit sp_v h_sbi =>
        vpack nv hmem sp_mid sp_i sp_c h_ssl h_iv h_lit sp_v h_sbi)⟩

example (k : Nat) : k ∉ ([] : List Nat) := by simp

/-! **§19.2 — and the consumers gate on MEMBERSHIP**, which is what makes those
payments worthless.  Item 155 wrote the sentence for the stream bottom — *the
lane's cover is unspendable: `ResumeFrames.resumeAt` gates on `FrameLevel.map j ∈ ks`, so a
landing can pop to no width an empty list names* — and it holds verbatim here.
The POSITIVE CONTROL first: a stack that names the landing width pops to
exactly the shape `indicator_open_map`'s `h_resV_land` asks for. -/

example {sp_start sp_mid : SurfPos} {nv k : Nat}
    (fV : ResumeFrames (ExplValueLine dF sp_start nv) [FrameLevel.map k] sp_mid) :
    ∃ (nv : Nat) (ks : List FrameLevel), (∀ fr ∈ ks, fr.width ≤ k) ∧
      ∀ sp_end : SurfPos, SCompactMapTail k sp_mid sp_end →
        ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end :=
  match fV.resumeAt (List.mem_singleton.mpr rfl) with
  | ⟨ks', h_w, cont⟩ => ⟨nv, ks', h_w.le, cont⟩

/-! …and the refutation: an empty stack hands back the frame's value line AT
the landing, and the consumer needs that line past the level's REMAINING TAIL.
Nothing carries it across — so a `ks = []` payment cannot change either spend's
outcome, and the two spends are the only eliminators a value-line stack has in
this file (every other reader relays it verbatim into the next park). -/

example {sp_start sp_mid : SurfPos} {nv _k : Nat}
    (_fV : ResumeFrames (ExplValueLine dF sp_start nv) [] sp_mid) : True := by
  fail_if_success
    exact (⟨nv, [], fun _ h => absurd h (by simp),
      fun sp_end _h_tail => ResumeFrames.bottom sp_end _fV.close⟩ :
      ∃ (nv : Nat) (ks : List FrameLevel), (∀ fr ∈ ks, fr.width < _k) ∧
        ∀ sp_end : SurfPos, SCompactMapTail _k sp_mid sp_end →
          ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end)
  trivial

/-! **§19.3 — the one payment that carries something.**  The nested compact `-`
(`- - a`) parks a `pendingBlock` at `n + 1 + m` inside the outer park's entry,
and the outer park's own `h_closeFV` is in scope with whatever `ks` it was paid
at.  The crossing is the `[185]` compactSeq fold `h_kslot` already used twelve
lines above: the inner entry and its tail become the OUTER park's slot, and the
outer tail is `nil`. -/

example {sp_start sp_scan sp_sc sp_scan' : SurfPos} {n m nv : Nat} {ks : List FrameLevel}
    (h_ind : SIndent m sp_scan sp_sc)
    (h_dash2 : GLit '-' sp_sc sp_scan') (h_gnot2 : GNot SNsChar sp_scan')
    (closeFV : ∀ sp_mid : SurfPos, SBlockIndented n .blockIn sp_scan sp_mid →
      ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_end) :
    ∀ sp_m : SurfPos, SBlockIndented (n + 1 + m) .blockIn sp_scan' sp_m →
      ∀ sp_e : SurfPos, SCompactSeqTail (n + 1 + m) sp_m sp_e →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_e :=
  fun sp_m h_bi sp_e h_tail =>
    closeFV sp_e
      (SBlockIndented.compactSeq n .blockIn m sp_scan sp_sc sp_e h_ind
        (SCompactSeq.mk (n + 1 + m) sp_sc sp_scan' sp_m sp_e h_dash2 h_gnot2 h_bi h_tail))
      sp_e (SCompactSeqTail.nil n sp_e)

/-! …and the STREAM-bottomed field beside it cannot stand in, through the same
fold — which is why item 198's field was the one this crossing needed and
`h_closeF` was never the answer: -/

example {sp_start sp_scan sp_sc sp_scan' : SurfPos} {n m _nv : Nat} {ks : List FrameLevel}
    (_h_ind : SIndent m sp_scan sp_sc)
    (_h_dash2 : GLit '-' sp_sc sp_scan') (_h_gnot2 : GNot SNsChar sp_scan')
    (_closeF : ∀ sp_mid : SurfPos, SBlockIndented n .blockIn sp_scan sp_mid →
      ∀ sp_end : SurfPos, SCompactSeqTail n sp_mid sp_end →
      ResumeFrames (DocStream dF sp_start) ks sp_end) : True := by
  fail_if_success
    have : ∀ sp_m : SurfPos, SBlockIndented (n + 1 + m) .blockIn sp_scan' sp_m →
        ∀ sp_e : SurfPos, SCompactSeqTail (n + 1 + m) sp_m sp_e →
        ResumeFrames (ExplValueLine dF sp_start _nv) ks sp_e :=
      fun sp_m h_bi sp_e h_tail =>
        _closeF sp_e
          (SBlockIndented.compactSeq n .blockIn m sp_scan sp_sc sp_e _h_ind
            (SCompactSeq.mk (n + 1 + m) sp_sc sp_scan' sp_m sp_e _h_dash2 _h_gnot2
              h_bi h_tail))
          sp_e (SCompactSeqTail.nil n sp_e)
  trivial

/-! **The domain**, measured before the payment was priced.  The nested compact
`-` at the root, with a sibling, and with the two things that give the field
something to carry — a still-open MAPPING level underneath it, and a still-open
`?` FRAME: -/

#guard pins "- - a\n" == ("scan-accepted", "+STR +DOC +SEQ +SEQ =VAL :a -SEQ -SEQ -DOC -STR")
#guard pins "- - a\n- b\n" == ("scan-accepted", "+STR +DOC +SEQ +SEQ =VAL :a -SEQ =VAL :b -SEQ -DOC -STR")
#guard pins "- - a\n  - b\n" == ("scan-accepted", "+STR +DOC +SEQ +SEQ =VAL :a =VAL :b -SEQ -SEQ -DOC -STR")
#guard pins "k:\n  - - a\nb: 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +SEQ +SEQ =VAL :a -SEQ -SEQ =VAL :b =VAL :2 -MAP -DOC -STR")
#guard pins "? - - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL :a -SEQ -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "? - - a\n  - b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL :a -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  - - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL :a -SEQ -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  k:\n    - - a\n  j: 2\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k +SEQ +SEQ =VAL :a -SEQ -SEQ =VAL :j =VAL :2 -MAP =VAL :w -MAP -DOC -STR")

/-! …the three shapes whose punts this item measured and LEFT — the compact
fill alone, and the two flow closes inside an open frame: -/

#guard pins "? - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "? - a\n  - b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "? : a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL : =VAL :a -MAP =VAL :w -MAP -DOC -STR")
#guard pins "? {x: y}\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP {} =VAL :x =VAL :y -MAP =VAL :w -MAP -DOC -STR")

/-! …and the CONTROLS: the nested compact with no frame and no level is refused
before any dispatch runs, and the same collection under a mapping key is the
accepted reading it has always had — the payment rides and nothing moves: -/

#guard pins "- - a\nb: 2\n" == ("scan-refused L4YAML.ScanError.trailingContent 1 0", "ERR L4YAML.ScanError.trailingContent 1 0")
#guard pins "k:\n  - - a\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +SEQ +SEQ =VAL :a -SEQ -SEQ -MAP -DOC -STR")

/-! ## §20  The census over CONCLUSIONS (item 201)

Items 198–200 ran two censuses over the park family: 198's over park
CONSTRUCTORS, 200's over their APPLICATION SITES.  Both items recorded that
neither reaches a lemma's own CONCLUSION, and both named the same unmeasured
row — `flowKeyRoute_of_root`, which carries a value-line-bottomed resume
conjunct and punts it.  **A census over conclusions is the instrument that
would find it, and nobody has built one.**  This is that instrument
(`Tests/Guards/Proofs/ConclusionCensus.lean`, gated on its own pinned rows): split each constant's type into its binder telescope and its
conclusion, collect the `… ∨ True` components of the CONCLUSION, and read the
value for an `Or.inl` and an `Or.inr` of each.  Over `StreamAccum` it reads
**16 lemmas / 24 conclusion conjuncts**, and it moved here:

| | conjuncts with a paying arm | never paid |
|---|---|---|
| at `123e3313` | **13** | **11** |
| here | **15** | **9** |

**And the two it moved are the whole finding.**  The census's three
multi-conjunct rows are `flowKeyRoute_of_open` (5), `flowKeyRoute_of_root` (5)
and the field that carries them (`FlowBaseRoutes.key`, 5) — conclusion-level
optionality in this module is the flow-key lane and nothing else.  Of
`flowKeyRoute_of_root`'s five, two read `inl=0`: the value-line PAIR (item 96's)
and the value-line RESUME (item 120's, item 197's named non-finding).  Both are
paid here, off ONE new premise.

**The punt's recorded reason was a claim about the file, and went stale** —
item 200's lesson at the conclusion level.  The pair's reason reads *the ROOT's
entry has no enclosing value line — its sibling `: v` is `[187]`'s own next
entry, not a `[188]` close*, which is true of the `rootMapRoute` arm it was
written at and no longer true of the LEMMA: item 176 gave it a RESUME arm, and
a mapping keyed at a level the park names can stand inside a `?` frame.
`?⏎  a: 1⏎  [1]: b⏎: w` is accepted, keys the width-2 level, and still owes the
frame's `: w`.

**§20.1 — what the stream bottom cannot do.**  Item 197's sentence, machine-
checked: the input `flowKeyRoute_of_root` had is `ResumeFrames` at the STREAM
bottom, and no amount of it is the value line. -/

example {sp_start sp_scan : SurfPos} {_nv : Nat} {ks : List FrameLevel}
    (_fS : ∀ sp_m : SurfPos, SSLComments sp_scan sp_m →
      ResumeFrames (DocStream dF sp_start) ks sp_m) : True := by
  fail_if_success
    have : ∀ sp_m : SurfPos, SSLComments sp_scan sp_m →
        ResumeFrames (ExplValueLine dF sp_start _nv) ks sp_m :=
      _fS
  trivial

/-! **§20.2 — the resume, paid.**  `ResumeFrames` is bottom-polymorphic since
item 108 and `resumeAt` gates on MEMBERSHIP, not on the bottom — so the
value-line twin of item 176's landing spend is that spend verbatim, one bottom
over, and `resumeMapRouteF` (already bottom-parametric) carries it across the
keyed entry. -/

example {sp_start sp_mid sp_key : SurfPos} {nv w : Nat} {ks : List FrameLevel}
    (hmem : FrameLevel.map w ∈ ks)
    (h_ind : SIndent w sp_mid sp_key)
    (fV : ResumeFrames (ExplValueLine dF sp_start nv) ks sp_mid) :
    ∃ (nv : Nat) (ks' : List FrameLevel), (∀ fr ∈ ks', fr.width ≤ w) ∧
      ∀ sp_v : SurfPos, SBlockMapEntry w sp_key sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail w sp_v sp_e →
      ResumeFrames (ExplValueLine dF sp_start nv) ks' sp_e :=
  match fV.resumeAt hmem with
  | ⟨ks', h_w, cont⟩ => ⟨nv, ks', h_w.le, resumeMapRouteF h_ind cont⟩

/-! **§20.3 — and the PAIR is the resume's own bottom**, which is the second
conjunct for free: `ResumeFrames.close` runs every level down with its empty
tail and reaches whatever the bottom owes, **at any stack**.  That is the
difference from item 200's three measured-and-left punts — those were payable
only at `ks = []`, where the consumer's `resumeAt` gate can spend nothing; this
one is paid at the stack the park was holding. -/

example {sp_start sp_mid sp_key : SurfPos} {nv w : Nat} {ks : List FrameLevel}
    (hmem : FrameLevel.map w ∈ ks)
    (h_ind : SIndent w sp_mid sp_key)
    (fV : ResumeFrames (ExplValueLine dF sp_start nv) ks sp_mid) :
    ∃ ns : List Nat, ∀ nv ∈ ns,
      ∀ sp_v : SurfPos, SBlockMapEntry w sp_key sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail w sp_v sp_e →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp_e sp_i → GLit ':' sp_i sp_c →
      ∀ sp_w : SurfPos, SBlockIndented nv .blockOut sp_c sp_w →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_w :=
  match fV.resumeAt hmem with
  | ⟨_ks', _, cont⟩ =>
      ⟨[nv], frameChainOneTest (a := nv)
        (fun sp_v h_entry sp_e h_tail =>
          (resumeMapRouteF h_ind cont sp_v h_entry sp_e h_tail).close)⟩

/-! …and the STREAM-bottomed twin beside it, which item 176 already pays, cannot
close to a value line through the same term — so the pair needed the new
premise and not a re-reading of the old one: -/

example {sp_start sp_mid sp_key : SurfPos} {_nv w : Nat} {ks' : List FrameLevel}
    (_h_ind : SIndent w sp_mid sp_key)
    (_cont : ∀ sp_e : SurfPos, SCompactMapTail w sp_mid sp_e →
      ResumeFrames (DocStream dF sp_start) ks' sp_e) : True := by
  fail_if_success
    have : ∀ sp_v : SurfPos, SBlockMapEntry w sp_key sp_v →
        ∀ sp_e : SurfPos, SCompactMapTail w sp_v sp_e →
        ExplValueLine dF sp_start _nv sp_e :=
      fun sp_v h_entry sp_e h_tail =>
        (resumeMapRouteF _h_ind _cont sp_v h_entry sp_e h_tail).close
  trivial

/-! **The domain**, measured at the runtime before the payment was priced — a
flow collection keying a level that stands inside a still-open `?` frame, at
one rung and at two, with a sibling entry after it and with a dedent between
it and the frame's `:`; the mapping twin of the same shape; and the BLOCK twin,
which has been paid since item 192 and is what says the flow lane was the one
missing: -/

#guard pins "?\n  a: 1\n  [1]: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :a =VAL :1 +SEQ [] =VAL :1 -SEQ =VAL :b -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  a: 1\n  {x: y}: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :a =VAL :1 +MAP {} =VAL :x =VAL :y -MAP =VAL :b -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  a: 1\n  [1]: b\n  d: 3\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :a =VAL :1 +SEQ [] =VAL :1 -SEQ =VAL :b =VAL :d =VAL :3 -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  ?\n    a: 1\n    [1]: b\n  j: 2\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP +MAP =VAL :a =VAL :1 +SEQ [] =VAL :1 -SEQ =VAL :b -MAP =VAL : =VAL :j =VAL :2 -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  a: 1\n  c: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :a =VAL :1 =VAL :c =VAL :b -MAP =VAL :w -MAP -DOC -STR")

/-! …and the CONTROLS.  Without the frame the same collection keys the root's
own mapping, which is item 176's row and unmoved; and the shapes that reach
this landing with a CONTENT park and no level to key are refused at §9.2 before
any of this runs — which is what `FlowBaseRoutes.vslot` stays punted for at the
shared landing, measured and left: -/

#guard pins "a: 1\n[1]: b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a =VAL :1 +SEQ [] =VAL :1 -SEQ =VAL :b -MAP -DOC -STR")
#guard pins "a: 1\n[1]: b\nc: 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a =VAL :1 +SEQ [] =VAL :1 -SEQ =VAL :b =VAL :c =VAL :2 -MAP -DOC -STR")
#guard pins "\"x\"\n[1, 2]\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 0", "ERR L4YAML.ScanError.invalidBareDocument 1 0")
#guard pins "? \"x\"\n  [1]\n: v\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 2", "ERR L4YAML.ScanError.invalidBareDocument 1 2")
#guard pins "?\n  k:\n    - x\n  [1]\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 3 2", "ERR L4YAML.ScanError.invalidBareDocument 3 2")

/-! ## §21  The instrument's own number, and the two routes that had no twin (item 202)

Item 201 built the census over conclusions and read the module at **15
conjuncts with a paying arm, 9 with none**.  **The 9 was wrong, and the
instrument was what made it wrong.**  Its key was the type's head-constant
SKELETON, described in its own docstring as instantiation-insensitive; it is
insensitive to a bound variable's NAME and not to an instantiated INDEX.
`flowKeyRoute_of_open` pays at `k = nc + 1 + w`, whose `HAdd.hAdd` /
`OfNat.ofNat` / `instHAdd` ride into the skeleton and match nothing — so four
of that lemma's five fields read low, and the sentence item 201 handed forward
(*`flowKeyRoute_of_OPEN`'s four never-paid conjuncts ARE the next row*) named
two conjuncts that were paid before item 202 started: the HEAD, by the relay
blind spot item 201 had already written down, and the compact arm's value-line
PAIR, by item 96.

The correction is a key over the `L4YAML` vocabulary alone, which an index
cannot enter, and it is not asserted: `ConclusionCensus.attribControl` reads
BOTH keys and pins every lemma where they disagree, so the module states for
itself that exactly one lemma computes its key and that the corrected key
attributes strictly more of its sites.  Corrected, and then paid here:

| | conjuncts with a paying arm | never paid |
|---|---|---|
| item 201, as published | 15 | 9 |
| item 201, re-read | **16** | **8** |
| here | **17** | **7** |

**And what the corrected reading says is sharper than the wrong one was.**
Six of the seven remaining are the relay blind spot — `flowKeyHead`,
`back_col`, `close_col_of_base`, `scanValue_ok_park_facts` and the two `head`
conjuncts those last two feed.  **Exactly one conclusion conjunct in the module
is unpaid and not a relay**, and it is `flowKeyRoute_of_open`'s value-line
resume.

**§21.1 — the two routes that had no entries-level twin.**  The punt's recorded
reason was *both arms' routes end in the closed stream
(`valueMapRoute`/`compactMapRoute`)* — true of the two routes and never re-read
after the entries level was built.  Five of the family's six routes have
carried an `F` twin since items 148/176; these two never got theirs, and both
were one constructor slot away.  `compactMapRoute` was filling
`SCompactMap.mk`'s tail with `nil`: -/

example {sp_start sp_entry sp_key : SurfPos} {nc w : Nat} {cc : YamlContext}
    (h_close : ∀ sp, SBlockIndented nc cc sp_entry sp → DocStream dF sp_start sp)
    (h_ind : SIndent w sp_entry sp_key) :
    ∃ ks : List FrameLevel, (∀ fr ∈ ks, fr.width < nc + 1 + w) ∧
      ∀ sp_v : SurfPos, SBlockMapEntry (nc + 1 + w) sp_key sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail (nc + 1 + w) sp_v sp_e →
      ResumeFrames (DocStream dF sp_start) ks sp_e :=
  ⟨[], fun _ h => absurd h (List.not_mem_nil), compactMapRouteF h_close h_ind⟩

/-! …and `valueMapRoute` was filling `[187] l+block-mapping` with
`SBlockMapEntries.single`, where `SBlockMapEntries_of_compactTail` — the fold
built for `rootMapRouteF` and used by four routes since — takes the entry and
its tail together: -/

example {sp_start sp_scan sp_land sp_key : SurfPos} {n w : Nat}
    (hnw : n ≤ w)
    (h_node : ∀ sp, SBlockNode n .blockIn sp_scan sp → DocStream dF sp_start sp)
    (h_ssl : SSLComments sp_scan sp_land)
    (h_ind : SIndent w sp_land sp_key) :
    ∃ ks : List FrameLevel, (∀ fr ∈ ks, fr.width < w) ∧
      ∀ sp_v : SurfPos, SBlockMapEntry w sp_key sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail w sp_v sp_e →
      ResumeFrames (DocStream dF sp_start) ks sp_e :=
  ⟨[], fun _ h => absurd h (List.not_mem_nil), valueMapRouteF hnw h_node h_ssl h_ind⟩

/-! **§21.2 — and the closed routes cannot stand in for them**, which is what
says the two twins are the payment and not a re-reading.  A closed route
delivers the stream at the ENTRY's end; the conjunct asks for it past the
TAIL, and there is no term from the one to the other: -/

example {sp_start sp_scan sp_land sp_key : SurfPos} {n w : Nat}
    (_hnw : n ≤ w)
    (_h_node : ∀ sp, SBlockNode n .blockIn sp_scan sp → DocStream dF sp_start sp)
    (_h_ssl : SSLComments sp_scan sp_land)
    (_h_ind : SIndent w sp_land sp_key) : True := by
  fail_if_success
    have : ∀ sp_v : SurfPos, SBlockMapEntry w sp_key sp_v →
        ∀ sp_e : SurfPos, SCompactMapTail w sp_v sp_e →
        ResumeFrames (DocStream dF sp_start) [] sp_e :=
      fun sp_v h_entry sp_e _h_tail =>
        ResumeFrames.bottom sp_e (valueMapRoute _hnw _h_node _h_ssl _h_ind sp_v h_entry)
  trivial

/-! **§21.3 — the one conjunct left, and it is a SHAPE and not a route.**  The
value-line resume stays punted on both arms, for two different reasons, and
neither is *the route ends in the closed stream*.

The LANDING arm has no value-line face to reach at any price: its bottom is
`h_node`, a `[199]` node slot at `.blockIn`, and an `ExplValueLine` bottom is
the `[186]` explicit KEY slot, which is `.blockOut` — a different production,
not a weaker reading of the same one (§20.1 is the same refusal one level up).

The COMPACT arm DOES have one — `h_compact_pair`, which pays the conjunct
above it.  What stops it is that item 196 widened the pair to a CHAIN and left
the resume twins naming a single index, so a possibly-empty `ns` cannot name
the `nv` the conjunct wants.  **Given one index rather than the chain, the
derivation is three lines** — the pair payment's own term at `ks = []` — which
is what says the remaining work is item 196's widening and not a missing
carrier: -/

example {sp_start sp_entry sp_key : SurfPos} {nc w nv : Nat} {cc : YamlContext}
    (pair : ∀ sp, SBlockIndented nc cc sp_entry sp →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v)
    (h_ind : SIndent w sp_entry sp_key) :
    ∃ (nv : Nat) (ks : List FrameLevel), (∀ fr ∈ ks, fr.width < nc + 1 + w) ∧
      ∀ sp_v : SurfPos, SBlockMapEntry (nc + 1 + w) sp_key sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail (nc + 1 + w) sp_v sp_e →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_e :=
  ⟨nv, [], fun _ h => absurd h (List.not_mem_nil),
    fun sp_v h_entry sp_e h_tail =>
      ResumeFrames.bottom sp_e
        (pair sp_e
          (SBlockIndented.compactMap nc cc w sp_entry sp_key sp_e h_ind
            (SCompactMap.mk (nc + 1 + w) sp_key sp_v sp_e h_entry h_tail)))⟩

/-! **The domain**, measured at the runtime before the payment was priced: the
sibling entry AFTER a flow key, under a parked block entry (the landing arm)
and on a sequence entry's own line (the compact arm), each as ONE inner mapping
with two entries — which is exactly what the closed routes could not say: -/

#guard pins "k:\n  [1]: b\n  c: 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP +SEQ [] =VAL :1 -SEQ =VAL :b =VAL :c =VAL :2 -MAP -MAP -DOC -STR")
#guard pins "- [1]: b\n  c: 2\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP +SEQ [] =VAL :1 -SEQ =VAL :b =VAL :c =VAL :2 -MAP -SEQ -DOC -STR")
#guard pins "k:\n  [1]: b\n  [2]: d\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP +SEQ [] =VAL :1 -SEQ =VAL :b +SEQ [] =VAL :2 -SEQ =VAL :d -MAP -MAP -DOC -STR")

/-! …the same two shapes inside a still-open `?` frame, which is the domain of
the conjunct §21.3 leaves punted — accepted, and measured so the next item has
its inputs rather than a forecast: -/

#guard pins "?\n  k:\n    [1]: b\n    c: 2\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k +MAP +SEQ [] =VAL :1 -SEQ =VAL :b =VAL :c =VAL :2 -MAP -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  - [1]: b\n    c: 2\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP +SEQ [] =VAL :1 -SEQ =VAL :b =VAL :c =VAL :2 -MAP -SEQ =VAL :w -MAP -DOC -STR")

/-! …and the CONTROLS: the same two shapes with NO sibling, which the closed
routes already served and which therefore move nothing here, beside the BLOCK
twin of the first, whose sibling has never needed a flow route at all: -/

#guard pins "k:\n  [1]: b\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP +SEQ [] =VAL :1 -SEQ =VAL :b -MAP -MAP -DOC -STR")
#guard pins "- [1]: b\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP +SEQ [] =VAL :1 -SEQ =VAL :b -MAP -SEQ -DOC -STR")
#guard pins "k:\n  a: 1\n  c: 2\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP =VAL :a =VAL :1 =VAL :c =VAL :2 -MAP -MAP -DOC -STR")

/-! ## §22  The consumers cannot spend a list, and the payment was a BINDER (item 203)

Item 202 closed with a priced row and an instruction attached to it:

> the work is carrying item 196's chain into the resume twins …  **Measure
> whether the CONSUMERS can spend a list before widening the producers**; that
> is the direction item 189–192 went and it cost four items.

**Measured, and the answer is no** — not because the consumers refuse a list
but because they never touch the index at all.
`Tests/Guards/Proofs/IndexCensus.lean` reads every `∃` binder in the module's
surface that scopes a `ResumeFrames` and counts its occurrences in its own
body:

| | binders | occurrences each |
|---|---|---|
| value-line lane, the bottom's index | **34** | **1** |
| sequence lane, the bottom's index | **9** | **1** |
| stream lane, the bottom's index | — | the stream bottom carries none |
| every lane, the FRAMES list | 43 | 1–4, and the 2-4 rows are read |

An index that occurs once is written and never read: nothing else in the field
mentions it, so no consumer can be testing it.  **43 bottom indices in
`StreamAccum`, not one of them tested**, against frames lists that are tested
at every landing (`resumectx_of_landing` decides `FrameLevel.map w ∈ ks`; the covers and the
`∀ fr ∈ ks, fr.width < k` guards quantify over the same list).  A widening buys
exactly what something reads, so widening these buys nothing.

**§22.1 — and it would cost the field.**  A chain over a list nothing reads is
payable from no premises at all, because the list may be empty: -/

example {sp_start sp_key : SurfPos} {k : Nat} :
    ∃ (nvs : List Nat) (ks : List FrameLevel), (∀ fr ∈ ks, fr.width < k) ∧
      ∀ nv ∈ nvs, ∀ sp_v : SurfPos, SBlockMapEntry k sp_key sp_v →
        ∀ sp_e : SurfPos, SCompactMapTail k sp_v sp_e →
        ResumeFrames (ExplValueLine dF sp_start nv) ks sp_e :=
  ⟨[], [], fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil)⟩

/-! That term takes no hypothesis, names no route and holds for every `k`,
`sp_key` and `sp_start` — so had item 202's priced widening been carried out,
the conjunct it was meant to pay would have been dischargeable by a caller
holding nothing, and the census's `inl` would have moved for a payment that
said nothing.  That is item 200's finding — **payable is not informative** —
reached from the producer's side instead of the consumer's.

Item 196's PAIR field has the same shape and is NOT empty of content, and the
difference is the whole lesson: something reads its list.
`block_dispatch_deferred_stamp_offcol` takes `k ∉ ns`, so a member of the chain
is what STOPS the escape, and the reading is recovered by a membership test at
a column the consumer already knows: -/

example {P : Nat → Prop} {k : Nat} {ns : List Nat} (up : ∀ nv ∈ ns, P nv) :
    P k ∨ (∃ nsU : List Nat, k ∉ nsU) := by
  by_cases hU : k ∈ ns
  · exact Or.inl (up k hU)
  · exact Or.inr ⟨ns, hU⟩

/-! **§22.2 — what the narrow conjunct actually wanted.**  Not width: a single
inhabitant.  No term takes a chain to an index, and the reason is a model
rather than a failed search — the chain holds at `ns = []` for every predicate,
including one with nothing to hand over: -/

example : (∃ ns : List Nat, ∀ _nv ∈ ns, (False : Prop)) ∧ ¬ ∃ _nv : Nat, (False : Prop) :=
  ⟨⟨[], fun _ h => absurd h (List.not_mem_nil)⟩, fun ⟨_, hf⟩ => hf⟩

/-! With the list written as a CONS — the same chain with its inhabitation kept
rather than a narrower field — the index comes back out in one line, and this
is the positive control that says the refusal above is about the empty list and
not about the shape: -/

example {P : Nat → Prop} (h : ∃ (nv0 : Nat) (ns : List Nat), ∀ nv ∈ nv0 :: ns, P nv) :
    ∃ nv, P nv :=
  let ⟨nv0, ns, up⟩ := h; ⟨nv0, up nv0 (List.Mem.head ns)⟩

/-! …and that is the payment `flowKeyRoute_of_open`'s compact arm now makes,
written out at the conjunct's own type — §21.3's three lines, reached from the
chain's head instead of from an index handed in: -/

example {sp_start sp_scan sp_key : SurfPos} {nc w : Nat} {cc : YamlContext}
    (h_ind : SIndent w sp_scan sp_key)
    (chain : ∃ (nv0 : Nat) (ns : List Nat), ∀ nv ∈ nv0 :: ns,
      ∀ sp, SBlockIndented nc cc sp_scan sp →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v) :
    ∃ (nv : Nat) (ks : List FrameLevel), (∀ fr ∈ ks, fr.width < nc + 1 + w) ∧
      ∀ sp_v : SurfPos, SBlockMapEntry (nc + 1 + w) sp_key sp_v →
      ∀ sp_e : SurfPos, SCompactMapTail (nc + 1 + w) sp_v sp_e →
      ResumeFrames (ExplValueLine dF sp_start nv) ks sp_e := by
  obtain ⟨nv0, ns, pair⟩ := chain
  exact ⟨nv0, [], fun _ h => absurd h (List.not_mem_nil),
    fun sp_v h_entry sp_e h_tail =>
      ResumeFrames.bottom sp_e
        (pair nv0 (List.Mem.head ns) sp_e
          (SBlockIndented.compactMap nc cc w sp_scan sp_key sp_e h_ind
            (SCompactMap.mk (nc + 1 + w) sp_key sp_v sp_e h_entry h_tail)))⟩

/-! **And the widening item 202 priced would not have reached it either**, which
is the refutation that says the binder and not the width was the obstacle: give
the conjunct a list in place of its index and the compact arm's term no longer
types, because the conjunct then asks for the resume at every member of a list
it does not itself choose: -/

example {sp_start sp_scan sp_key : SurfPos} {nc w : Nat} {cc : YamlContext}
    (_h_ind : SIndent w sp_scan sp_key)
    (_chain : ∃ (nv0 : Nat) (ns : List Nat), ∀ nv ∈ nv0 :: ns,
      ∀ sp, SBlockIndented nc cc sp_scan sp →
      ∀ sp_i sp_c : SurfPos, SIndent nv sp sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (DocStream dF sp_start) [FrameLevel.map nv] sp_v) : True := by
  fail_if_success
    have : ∃ (nvs ks : List FrameLevel), (∀ fr ∈ ks, fr.width < nc + 1 + w) ∧
        ∀ nv ∈ nvs, ∀ sp_v : SurfPos, SBlockMapEntry (nc + 1 + w) sp_key sp_v →
        ∀ sp_e : SurfPos, SCompactMapTail (nc + 1 + w) sp_v sp_e →
        ResumeFrames (ExplValueLine dF sp_start nv) ks sp_e := by
      obtain ⟨nv0, ns, pair⟩ := _chain
      exact ⟨nv0 :: ns, [], fun _ h => absurd h (List.not_mem_nil),
        fun nv hmem sp_v h_entry sp_e h_tail =>
          ResumeFrames.bottom sp_e
            (pair nv0 (List.Mem.head ns) sp_e
              (SBlockIndented.compactMap nc cc w sp_scan sp_key sp_e _h_ind
                (SCompactMap.mk (nc + 1 + w) sp_key sp_v sp_e h_entry h_tail)))⟩
  trivial

/-! **§22.3 — and the inhabitant was at the call site all along.**  Both callers
that pay `h_compact_pair` build their chain with `frameChainOne`, whose list is
a literal singleton; `∃ ns` is where the head was lost.  `[a]` IS `a :: []`, so
the premise's new shape costs those callers nothing but a comma: -/

example {P : Nat → Prop} {a : Nat} (ha : P a) : ∃ (nv0 : Nat) (ns : List Nat), ∀ x ∈ nv0 :: ns, P x :=
  ⟨a, [], frameChainOneTest (a := a) ha⟩

example {P : Nat → Prop} {a : Nat} (h : ∀ x ∈ [a], P x) : P a := h a (List.Mem.head [])

/-! **The domain**, measured at the runtime before the payment was priced — the
inputs item 202 recorded as this item's, accepted, with the inner mapping
reading TWO entries inside a still-open `?` whose value line is still owed: -/

#guard pins "?\n  - [1]: b\n    c: 2\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP +SEQ [] =VAL :1 -SEQ =VAL :b =VAL :c =VAL :2 -MAP -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  k:\n    [1]: b\n    c: 2\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k +MAP +SEQ [] =VAL :1 -SEQ =VAL :b =VAL :c =VAL :2 -MAP -MAP =VAL :w -MAP -DOC -STR")

/-! …with the no-sibling shapes as the controls the closed routes already
served, and the sibling one column off as the refusal that says the reading is
the width's and not the shape's: -/

#guard pins "?\n  - [1]: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP +SEQ [] =VAL :1 -SEQ =VAL :b -MAP -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  k:\n    [1]: b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k +MAP +SEQ [] =VAL :1 -SEQ =VAL :b -MAP -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  k:\n    [1]: b\n   c: 2\n: w\n" == ("scan-refused L4YAML.ScanError.trailingContent 3 3", "ERR L4YAML.ScanError.trailingContent 3 3")
#guard pins "?\n  k:\n    a: b\n    c: 2\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k +MAP =VAL :a =VAL :b =VAL :c =VAL :2 -MAP -MAP =VAL :w -MAP -DOC -STR")

/-! ## §23  The COMPACT route is REFUTABLE, and the refutation costs one number
(item 204)

Item 203 handed this item "the REFUTATION for `_stamp_compact` (2 sites,
measured empty)".  The parenthesis had ridden NINETEEN consecutive items since
item 185, and the sweep that produced it was a syntactic proxy that no longer
existed — §10's own failure mode, at nearly three times the length of the
record case item 166 set.  So the measurement was re-run first, by an
instrument that reads the wrapper's premise off the SCANNER STATE rather than
off the program text (`CompactRouteCensus`).

| what | item 185 | item 204 |
|---|---|---|
| domain | 35 937 three-line programs | the same shape, re-derivable |
| how the class is detected | the program TEXT carries a compact `:` | the DISPATCH STATE has the stamp source undecided and `InlineResidue`'s premise |
| reach the class | "1 412 carry a landed class-A `:`" | **244** |
| accepted | **0** | **0** |
| why | "refused, by §8.2.2 `[197]`'s indent test" | **all 244, by that one error and no other** |

The syntactic proxy is not merely cruder: run as written it reports 28 accepted
hits, every one a false positive whose register an intervening column-0 `:` had
already consumed.  The emptiness survives, and the reason it survives is now a
single-cause histogram rather than a count.

**And the refutation is the same fact.**  `[197]`'s test is `col = currentIndent`
on the accepted path — exactly what `explicit_at_indent_of_dispatch` reads
forwards out of the branch.  The COMPACT geometry contradicts it: the park sits
at `n + 1` (`pendingBlock.h_col`, `pendingMapValue.h_vslot`'s own conjunct), the
step crosses only `s-white`, so the `:` stands at `n + 1` or right of it — while
the stack top at an entry park is the indicator's own column `n`.  One number is
missing from that sentence, and §23.2 is what says it is the only one. -/

section Item204
open L4YAML.Proofs.PreprocessIndentStable L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.TabIndentBridge L4YAML.Proofs.IndentStackCover

/-! ### §23.1  The refutation, PROVED — to exactly one premise
~~(stated here)~~ — **MOVED INTO PRODUCTION at item 209 and SPENT**

Stated over what the two sites already produce: `inline_residue_of_landing`'s
own four arguments, the park's column, the stack surviving the break-less step,
and `explicit_at_indent_of_dispatch`'s equation at the dispatch state.  ~~The
one premise the sites do NOT hold is `h_top`.~~  **They hold it now**, and they
hold `h_stable` too — item 204 named both gaps and item 209 closed both, so the
lemma lives in `StreamAccum` beside the escape it empties and the two sites end
in `.elim`.  What stays here is the pin that it is the SAME statement. -/

example {sc s_prep : ScannerState}
    {sp_scan sp_mid sp_ws sp_p : SurfPos} {n : Nat} {c : Char}
    (h_mid : sp_mid = sp_scan ∧ sp_scan.col ≠ 0)
    (hws : GStar SSWhite sp_mid sp_ws)
    (h_pk : sp_p = sp_ws ∨ s_prep.peek? = none)
    (hcorr : ScannerSurfCorr s_prep sp_p)
    (hpeek : s_prep.peek? = some c)
    -- the park's own column: the entry index plus the indicator
    (h_col_old : sp_scan.col = n + 1)
    -- the break-less step, which `preprocess_some_ssl_comments_landing` carries
    -- since item 209 (item 204's second finding: a datum proved upstream and
    -- discarded by its own reader)
    (h_stable : s_prep.indents = sc.indents)
    -- **THE CARRIER** — `pendingBlock.h_park_top`, required since item 209
    (h_top : sc.currentIndent ≤ (n : Int))
    (h_indent : ((if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true }
      else s_prep).col : Int) = (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true }
      else s_prep).currentIndent) : False :=
  compact_deferral_refuted h_mid hws h_pk hcorr hpeek h_col_old h_stable h_top h_indent

/-! ### §23.2  The carrier is LOAD-BEARING

Without `h_top` the arithmetic is satisfiable, so the remaining premises do not
refute anything: at `currentIndent = n + 1` the park's column, the white run and
`[197]`'s equation all hold together.  This is the price stated as a model
rather than as a failed search — a `fail_if_success` here would only report that
one tactic did not find a proof. -/

example : ¬ (∀ (ci : Int) (col n : Nat),
    col = n + 1 → (col : Int) = ci → (n : Int) ≤ ci → False) := by
  intro h; exact h 1 1 0 rfl rfl (by decide)

/-- …and `pendingBlock.h_floor` is the OTHER half of the same number, which is
    why it cannot stand in: a floor bounds the top from BELOW. -/
example {sc : ScannerState} {n : Nat} (h : IndentFloor sc (n + 1))
    (h_nonneg : (0 : Int) ≤ sc.currentIndent) : (n : Int) ≤ sc.currentIndent := by
  obtain ⟨_, h2⟩ := h
  unfold minContentIndentOf at h2
  omega

/-! ### §23.3  The carrier is PAYABLE, and this is the chain

`[183]`'s `-` pushes at its own column, so an entry park's top IS the entry's
index — `scanBlockEntry_top_le`, item 204's addition to `IndentStackCover`,
beside `scanKey_top_le` which has said the same of `[187]`'s `?` since item 147.
What a producer must supply is the landing floor it already reasons with. -/

example {s_dis s' : ScannerState} {n : Nat}
    (h_noflow : s_dis.inFlow = false)
    (h_dispatch : scanNextToken_dispatchBlockIndicators s_dis '-' = .ok (some s'))
    (h_col : s_dis.col = n)
    (h_floor : s_dis.currentIndent ≤ (s_dis.col : Int)) :
    s'.currentIndent ≤ (n : Int) := by
  have := scanBlockEntry_top_le h_noflow
    (dispatchBlock_dash_scanBlockEntry h_dispatch) h_floor
  rw [h_col] at this; exact this

end Item204

/-! ### §23.4  The price, derived by the COMPILER

The carrier was added to `PendingNodeF.pendingBlock` and the module rebuilt; the
error list IS the producer census, and it is **7** — the same seven a grep for
the constructor finds, which is the one direction §10 warns a literal census can
still be trusted in (a constructor application cannot hide in a bound variable).
Site 1's carrier rides `pendingMapValue.h_vslot` instead, whose own tuple
already states `sp_scan.col = nv + 1`; `pendingMapValue` has **6** producers, of
which only the payers of that field's LEFT disjunct owe anything.

So `_stamp_compact` is not "the stamp, or a refutation" any more.  It is a
REFUTATION, written above, waiting on one number at ~~≤ 13 producers~~ — the
same shape `_stamp_nopack`'s carrier had at item 186, which items 187 and 188
then priced and began paying.

**Corrected at item 205.**  The seven ARE the producers of the field, and all
seven pay — item 205 paid them and the compiler accepted every one.  What the
count does not include is the PREMISE five of them pay from, whose own
producers are the next ring; the closure is **52 sites across 20 declarations**,
~~and it does not terminate.~~  **It terminates at ring 2** — item 206 paid the
member that re-enters the escape and item 207 paid the twenty-one below it, so
what is left is ring 1's fifteen.  See §24, §25, §26.  What this item removes is the uncertainty, not the
wrapper: the class's emptiness is re-derivable, its cause is one error, its
refutation is machine-checked, and its remaining cost is counted rather than
estimated.

**The boundary**, re-pinned at the current runtime — the compact shape at two
depths and the `?`/`-` neighbours at the identical coordinate.  Until item 337
the `:` rows were refused by `[197]`'s test and the neighbours accepted (so the
refusal belonged to the `:`); since item 337 the hook kills the register on the
dedenting `-` and all four are accepted — the premise is unreachable rather
than refused (§4). -/

#guard pins "- ? a\n- : b\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP =VAL :a =VAL : -MAP +MAP =VAL : =VAL :b -MAP -SEQ -DOC -STR")
#guard pins "- - ? a\n- - : b\n" == ("scan-accepted", "+STR +DOC +SEQ +SEQ +MAP =VAL :a =VAL : -MAP -SEQ +SEQ +MAP =VAL : =VAL :b -MAP -SEQ -SEQ -DOC -STR")
#guard pins "- ? a\n- ? b\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP =VAL :a =VAL : -MAP +MAP =VAL :b =VAL : -MAP -SEQ -DOC -STR")
#guard pins "- ? a\n- - b\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP =VAL :a =VAL : -MAP +SEQ =VAL :b -SEQ -SEQ -DOC -STR")

/-! …and one of the 28 the census's own first version mistook for the class.
The text carries a mid-line `?` and a later mid-line `:` at the same column, so
the syntactic proxy counted it; the STATE does not reach the premise at any
step.  Since item 335 the column-0 `:` closes the stale `? b` (it stands LEFT of
the key's column) and `: a` is trailing content — the program is refused, as
libyaml refuses it; before, the stale register manufactured an acceptance. -/

#guard pins "- ? b\n: a\n- : b\n" == ("scan-refused L4YAML.ScanError.trailingContent 1 0", "ERR L4YAML.ScanError.trailingContent 1 0")


/-! ## §24  The error list is a census of ONE RING (item 205)

Item 204 added the carrier to `PendingNodeF.pendingBlock`, rebuilt, and read the
price off the error list: **7 producers**, plus `pendingMapValue.h_vslot`'s six
— "≤ 13".  That number is correct about what it counts and wrong about what it
was used for.  It counts the sites that must SUPPLY the field.  It does not
count the sites that must supply what those sites supply it FROM.

Paying the seven settles which is which, and all seven do pay:

| producer | what pays the `-`'s floor | ring |
|---|---|---|
| `accum_block_on_pendingBlock`, landed ×2 | `landing_floor_of_arm` — the park is at `n + 1`, so the walk crossed a break and the unwind ran | **closed** |
| `accum_block_on_pendingBlock`, inline | the park's own new field, one premise on the consumer | **closed** (self-fed) |
| `accum_block_on_noPending` | a new `h_ntop` on `noPending`: 8 producers, 7 refuting `inFlow = false` as they already do for `h_col`/`h_arm`/`h_noek`, and the seed paying `mk'`'s empty stack | **LANDED at item 208** — and the 8 is an instrument's now (§27) |
| `accum_block_on_closeThenBlock`, landed | `dash_landing_floor` — free off a park off a line start, and item 154's `h_nic0` at a park on one | **PAID at item 208**, off item 207's field |
| `accum_block_on_pendingBlockContent`, landed | the same | **PAID at item 208** |
| `accum_block_on_closeThenBlock`, compact fill | ~~`pendingMapValue.h_vslot`'s own conjunct (item 204's other six)~~ | ~~not measured here~~ — **MEASURED at item 208** (1 payer, then a ~~6~~-producer field, then a ring under that, §27) and **PAID at item 209**, where the field's price turned out to be **3** and the ring **6** (§28).  Item 204's phrase was right after all: the conjunct IS `h_vslot`'s |

So the first ring closes at 7 + 8 = 15, and two of the seven leave a premise
owed.  That premise — `sp_scan.col = 0 → sc.needIndentCheck = true`, item 154's
field read at the BLOCK landing — has ~~**12**~~ application sites, of which 5 pay
by refuting the hypothesis from a column field the park already carries
(`pendingProps.h_col0`, `pendingMapValue.h_col0`, `pendingBlock.h_col`).  The
other 7 need the field on `pendingContent` (whose own is an OPTION,
~~17 producers to make unconditional~~), `pendingDocEnd` (1), `pendingDocStart`
(~~4~~), `pendingFlow` (~~10~~) and `pendingBlockContent` (6).

> **Corrected at item 210 (§29), the last unmeasured number in this
> paragraph.**  `lake run price -- landing-nic0` prices the premise the way
> `lake run price -- park-nic0` prices the field: **15 sites across 4 declarations**, not
> 12.  The **5** is exactly right and the three parks named are the three; what
> the reading missed is the RELAY — three sites where a landing arm hands the
> premise to another landing arm and no park stands at all.  `12 = 15 - 3`, so
> the number is a correct census of the park-FACING payments and a wrong one of
> the premise's own sites.  The ring itself was closed in passing at item 208,
> which printed this very census ("fifteen call sites") without matching it to
> the forecast it discharged.

**All five carry it now, required** — `pendingFlow` at item 206, the other four
at item 207 — so the twenty-two producers of this ring are paid and the second
ring is closed.  See §26.

**~~And that ring does not close.~~**  One of `pendingFlow`'s producers is
`block_dispatch_deferred` itself — the escape being retired parks `pendingFlow`,
so a field there is a field the escape must pay, at all ELEVEN of its
application sites, two of which are the `_stamp_compact` sites the carrier
exists to refute.

**Corrected at item 206 (§25), which re-derived every number in this paragraph
with an instrument instead of a reading, and closed the ring.**  The five
counts are `lake run price -- park-nic0 <park>`: `pendingContent` **12** (not
17), `pendingDocEnd` **1**, `pendingDocStart` **2** (not 4), `pendingFlow`
**1** (not 10), `pendingBlockContent` **6**.  The one that carried the order
was off by ten times, and it was off because it counted the escape's
APPLICATION sites — which the field does reach, one ring further out — as the
constructor's producers.  `pendingFlow` has exactly one producer, as item 35
measured and this item re-measured: `block_dispatch_deferred` itself.  Its
field is PAID (§25) and the remaining ring-2 surface is **21** producers, not
38.

The blanket measurement agrees: the same carrier asked of every block-context
park at once is ~~**52 sites across 20 declarations**~~ **49 across 20**
(`lake run price -- park-top all`) — the 52 counted a cascade as three extra
producers, and item 208's §27 says which three — against **7 across 4** for the
field alone (`lake run price -- park-top ring1`, which reproduces item 204's
number and needs no correction: all seven are distinct applications). -/

section Item205
open L4YAML.Proofs L4YAML.Proofs.IndentStackCover

/-! ### §24.1  The payment chain, end to end

What all seven producers reduce to, once the landing's floor is in hand: the
`-`'s top is `indicator_top_dash` and nothing else.  This is the whole content
of the seven payments, stated once. -/

example {sc s_prep s' : ScannerState} {sp_scan sp_land sp_prep : SurfPos} {k : Nat}
    (h_noflow : s_prep.inFlow = false)
    (h_larm : sp_scan.col ≠ 0 → s_prep.inFlow = false →
      s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col ∧
      s_prep.simpleKeyAllowed = true ∧
      (s_prep.currentIndent ≤ (s_prep.col : Int) ∨ s_prep.indents.size ≤ 1))
    (h_nic0 : sp_scan.col = 0 → sc.needIndentCheck = true)
    (h_base : IndentStackBase.SentinelBase sc)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (hcol_land : sp_land.col = 0)
    (h_ind : SIndent k sp_land sp_prep)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) '-' = .ok (some s')) :
    s'.currentIndent ≤ (k : Int) :=
  indicator_top_dash hcol_land h_ind hcorr_prep
    (dash_landing_floor h_noflow h_larm h_nic0 h_base h_preprocess) h_dispatch

/-! …and the INLINE twin, where no break was crossed, preprocessing wrote no
indents, and the stack the `-` pushes onto is the PARK's — which is the one arm
the carrier feeds itself. -/

example {sc s_prep s' : ScannerState} {sp_prep : SurfPos} {n m : Nat}
    (h_base : IndentStackBase.SentinelBase sc)
    (h_top : sc.currentIndent ≤ (n : Int))
    (h_col : sp_prep.col = n + 1 + m)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) '-' = .ok (some s')) :
    s'.currentIndent ≤ ((n + 1 + m : Nat) : Int) :=
  indicator_top_dash_at_col h_col hcorr_prep
    (dash_dispatch_floor h_base
      (by have hc := hcorr_prep.col_eq; rw [← hc, h_col]; omega) h_preprocess)
    h_dispatch

/-! ### §24.2  Why the second ring exists at all

`landing_floor_of_arm` reads the floor off the walk that carried a park DOWN to
a line start.  At a park already AT one the arm is INHABITED BY EVERY STATE —
its own hypothesis is the column being non-zero — so it is not a weaker floor,
it is no floor.  That is the whole reason item 154's flag has to be a field, and
the whole reason the second ring is not empty. -/

example {s_prep : ScannerState} {sp_scan : SurfPos} (hc0 : sp_scan.col = 0) :
    sp_scan.col ≠ 0 → s_prep.inFlow = false →
      s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col ∧
      s_prep.simpleKeyAllowed = true ∧
      (s_prep.currentIndent ≤ (s_prep.col : Int) ∨ s_prep.indents.size ≤ 1) :=
  fun h => absurd hc0 h

/-! ### §24.3  ~~Why the third ring does not close~~ — **CORRECTED at item 206
(§25), which closed it**

The escape's own park is `pendingFlow`, built from exactly what
`block_dispatch_deferred` holds — a stream, an arm and the directive face.  A
field on that constructor is therefore a field the ESCAPE must pay, at every one
of its eleven application sites; and two of those sites are
`block_dispatch_deferred_stamp_compact`'s, the ones the carrier is being bought
to delete.  ~~The ring re-enters the thing being retired.~~

Both sentences are TRUE and the conclusion drawn from them was not.  The ring
does re-enter the escape, and the escape pays: ten of the eleven sites are
block-indicator dispatches, which spend a column and so open a park that is
never at a line start, and the eleventh is the content dispatch, whose one
line-start scan reaches column 0 by consuming the break that arms the flag.  A
site an escape re-enters is not the same thing as a site an escape cannot pay —
the re-entry was read as the price and it was only the SHAPE of the price
(item 206, §25). -/

example {sc : ScannerState} {sp_start sp_X sp_scan' : SurfPos}
    (h_stream : SLYamlStream sp_start sp_X)
    (h_arm : (sc.simpleKeyAllowed = true ∧ sc.simpleKey.possible = false) ∨ 0 < sp_scan'.col)
    (h_nodir : sc.allowDirectives = false)
    -- Item 206: and this, which the section above said would be unpayable.
    (h_nic0 : sp_scan'.col = 0 → sc.needIndentCheck = true)
    -- Item 293: and the park's `flag ∨ live`.
    (h_live0 : sc.simpleKeyAllowed = true ∨ sc.simpleKey.possible = true)
    (h_gate : sc.col ≠ 0 → ¬(Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#')) :
    PendingNode sc false sp_start sp_X sp_scan' :=
  PendingNodeF.pendingFlow sp_start sp_X sp_scan' h_stream h_arm h_nodir h_nic0 h_live0
    ⟨sp_scan', GStar.nil _, fun _ => h_gate⟩

end Item205

/-! ### §24.4  The runtime behind the three closed payments

The shapes the paid ring-1 producers cover, pinned at the current runtime so a
move shows up here and not only in a price: the seed's `-` (`noPending`), the
landed sibling and the compact nested `-` (`pendingBlock`'s three), and the
compact fill off an open `?` slot — the one producer this item did NOT pay. -/

#guard pins "- a\n- b\n" == ("scan-accepted", "+STR +DOC +SEQ =VAL :a =VAL :b -SEQ -DOC -STR")
#guard pins "- - a\n" == ("scan-accepted", "+STR +DOC +SEQ +SEQ =VAL :a -SEQ -SEQ -DOC -STR")
#guard pins "  - a\n  - b\n" == ("scan-accepted", "+STR +DOC +SEQ =VAL :a =VAL :b -SEQ -DOC -STR")
#guard pins "? - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "...\n- a\n" == ("scan-accepted", "+STR +DOC +SEQ =VAL :a -SEQ -DOC -STR")

/-! ## §25  The third ring CLOSES (item 206)

§24 measured the carrier's price as a transitive closure and stopped at the
third ring, because that ring re-enters `block_dispatch_deferred` itself.  It
recorded the re-entry as the price.  The re-entry is real; the price was not.

`PendingNodeF.pendingFlow` now carries item 154's flag
(`sp_scan.col = 0 → sc.needIndentCheck = true`), REQUIRED rather than optional,
and all ELEVEN of the escape's application sites pay it (**NINE since item
209**, which refuted `_stamp_compact`'s class and deleted the wrapper — its two
sites were block-indicator ones, so the split below becomes 8 + 1):

| entrance                                    | sites | pays with |
|---------------------------------------------|-------|-----------|
| `_stamp_offcol` / `_stamp_nopack`            | 3 + 3 | `nic0_of_block_dispatch` |
| ~~`_stamp_compact`~~ / `_inline`             | ~~2~~ + 2 | `nic0_of_block_dispatch` |
| `block_dispatch_deferred` itself             | 1     | `content_park_nic_any` |

Ten of the eleven are BLOCK-indicator dispatches, and a block indicator is one
character that is not a break, so the park it opens stands one column right of
the indicator — never at a line start, and the premise is vacuous there.  The
eleventh is the CONTENT dispatch, where the question is real: its scans cross
breaks.  It closes anyway, because the only content scan that reaches column 0
is the block scalar and it reaches it by consuming the break that ARMS the
check.

**What item 205 got wrong is not a number but a reading.**  A ring that
re-enters the escape is not the same thing as a ring the escape cannot pay.
§24.3 is struck above.

### §25.1  The two payments, at the exact hypotheses each site holds -/

section Item206

open L4YAML.Proofs L4YAML.Proofs.LineOpenGuard

/-- The ten block-indicator entrances. -/
example {sc s_prep s' : ScannerState} {sp_scan' : SurfPos} {c : Char}
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) c = .ok (some s'))
    (hcorr_result : ScannerSurfCorr s' sp_scan') :
    sp_scan'.col = 0 → s'.needIndentCheck = true :=
  nic0_of_block_dispatch h_preprocess h_dispatch hcorr_result

/-- The eleventh, the content dispatch — item 154's lemma with its
    block-scalar premise retired. -/
example {s_prep s' : ScannerState} {sp_scan' : SurfPos} {c : Char}
    (hpeek : s_prep.peek? = some c)
    (h_flow_disp : (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep).inFlow = false)
    (h_not_doc : (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep).col = 0 →
      atDocumentBoundary (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) = false)
    (h_dispatch : scanNextToken_dispatchContent
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) c = .ok s')
    (hcorr_result : ScannerSurfCorr s' sp_scan') :
    sp_scan'.col = 0 → s'.needIndentCheck = true :=
  content_park_nic_any hpeek h_flow_disp h_not_doc h_dispatch hcorr_result

/-! ### §25.2  Why item 77's old conclusion could not be the source

§24.2 showed the landed arm is INHABITED BY EVERY STATE at a column-0 park, so
it is no floor.  The block-scalar arm's disjunct is the same shape one ring
out: "the simple key is armed and none is saved" is satisfied at a line start
with the indent check DOWN, so it says nothing about the flag whatever the
character.  What closed the question was not a stronger arm but the arm NAMING
ITS CHARACTER — `dispatchContent_col_pos_or_armed`'s left half now pins
`c = '|' ∨ c = '>'`, and `dispatchContent_blockScalar_nic` was already waiting
for exactly that. -/

example : ∃ s : ScannerState,
    (s.simpleKeyAllowed = true ∧ s.simpleKey.possible = false) ∧
    s.col = 0 ∧ s.needIndentCheck = false :=
  ⟨{ ScannerState.mk' "x" with needIndentCheck := false }, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- …and the pin that keeps the strengthening from drifting back out: the
    character is part of the conclusion now. -/
example {s s' : ScannerState} {c : Char}
    (hflow : s.inFlow = false) (hna : c ≠ '&') (hnt : c ≠ '!')
    (hpk : s.peek? = some c)
    (hnotdoc : s.col = 0 → atDocumentBoundary s = false)
    (hok : scanNextToken_dispatchContent s c = .ok s') :
    ((c = '|' ∨ c = '>') ∧
      s'.simpleKeyAllowed = true ∧ s'.simpleKey.possible = false) ∨ 0 < s'.col :=
  dispatchContent_col_pos_or_armed hflow hna hnt hpk hnotdoc hok

end Item206

/-! ### §25.3  The same two claims at the RUNTIME, and the count that keeps
the check honest

`parkRow` reports, per input, `(parks, parks at column 0, the invariant)` —
where the invariant is the pair of lemmas read as one sentence: **no park sits
at a line start with the indent check down.**

The middle number is what makes this a check rather than a tautology.  Twelve
shapes below; the five with a column-0 park are all block scalars, and the
seven without span block indicators, quoted and plain scalars, an explicit key,
a flow key, a dedent, a blank line and a document marker.  If the middle
column went to zero everywhere the invariant would pass vacuously, so it is
asserted as a total. -/

private def parkStates (input : String) : List (Nat × Bool) :=
  let rec go (s : ScannerState) (fuel : Nat) (acc : List (Nat × Bool)) : List (Nat × Bool) :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      match scanNextToken s with
      | .ok (some s') => go s' fuel' ((s'.col, s'.needIndentCheck) :: acc)
      | _ => acc.reverse
  go ((ScannerState.mk' input).emit .streamStart) 200 []

private def parkRow (input : String) : Nat × Nat × Bool :=
  let ps := parkStates input
  (ps.length, (ps.filter (·.1 == 0)).length,
   ps.all (fun p => p.1 != 0 || p.2))

-- The block scalar: the ONE content scan that reaches a line start, and it
-- arrives there armed.  Root, mapping value, folded, and inside an entry.
#guard parkRow "a: |\n  x\nb: 2\n" == (6, 1, true)
#guard parkRow "a: |\n  x\n  y\nb: 2\n" == (6, 1, true)
#guard parkRow "a: >\n  x\nb: 2\n" == (6, 1, true)
#guard parkRow "|\n x\n" == (1, 1, true)
#guard parkRow "- |\n  x\n- b\n" == (4, 1, true)

-- Everything else parks inside a line: the three block indicators, the quoted
-- and plain scalars, the flow key, the dedent, a blank line, a marker.
#guard parkRow "- a\n- b\n" == (4, 0, true)
#guard parkRow "- - a\n" == (3, 0, true)
#guard parkRow "? a\n: b\n" == (4, 0, true)
#guard parkRow "k:\n  :\nb: 2\n" == (6, 0, true)
#guard parkRow "a: \"x\"\nb: 1\n" == (6, 0, true)
#guard parkRow "? [a]\n: b: c\n" == (8, 0, true)
#guard parkRow "---\n- a\n" == (3, 0, true)

private def corpus206 : List String :=
  ["a: |\n  x\nb: 2\n", "a: |\n  x\n  y\nb: 2\n", "a: >\n  x\nb: 2\n",
   "|\n x\n", "- |\n  x\n- b\n", "- a\n- b\n", "- - a\n", "? a\n: b\n",
   "k:\n  :\nb: 2\n", "a: \"x\"\nb: 1\n", "? [a]\n: b: c\n", "---\n- a\n"]

-- The invariant over the whole corpus…
#guard corpus206.all (fun i => (parkRow i).2.2)
-- …and the non-vacuity, as a number: twelve inputs, five column-0 parks.
#guard corpus206.length == 12
#guard (corpus206.map (fun i => (parkRow i).2.1)).sum == 5

/-! ## §26  The second ring CLOSES (item 207)

§25 paid the ring that re-enters the escape and left the one BELOW it: item 154's
flag, asked of the four remaining block-context parks.  Item 206 recorded that
ring at **21** producers and forecast that `content_park_nic_any` — the term §25
built — would pay "the eighteen of them that sit behind a content dispatch".
The 21 is right, re-derived here at the paid tree.  The 18 was a reading, and
the instrument disagrees with it twice over.

| park | producers | pays with |
|---|---|---|
| `pendingContent` | 12 | 7 × `content_park_nic_any`, 3 × `content_park_nic` (item 154's, unchanged), 2 × `nic0_of_col_pos` |
| `pendingBlockContent` | 6 | 6 × `content_park_nic_any` |
| `pendingDocStart` | 2 | 2 × `nic0_of_col_pos` off `scDirectivesEnd_col` |
| `pendingDocEnd` | 1 | 1 × `nic0_of_col_pos` off `scDocumentEnd_col` |

**Sixteen sit behind a content dispatch, not eighteen.**  Two of
`pendingContent`'s twelve are in `accum_step_flow`, whose dispatch is
`scanNextToken_dispatchFlowIndicators` — a `]` or a `}` closing a flow
collection, not a content scan at all — and three more parks (the markers) sit
behind `scanNextToken_dispatchStructural`.  The forecast counted parks and read
off a dispatcher.

**And of the sixteen, `content_park_nic_any` pays thirteen.**  The other three
are the block-scalar arms, which have held item 154's narrower term since item
154 and keep it: that lemma takes the character and spends one hypothesis fewer
for it, so neither lemma subsumes the other at a call site (§25's own note).
What item 207 removed there is the `Or.inl`, not the term.

**The five that are free were free for a reason already written down.**  Each of
the five `nic0_of_col_pos` sites had a comment saying the park stands inside a
line — "a `...` park's producers all end on the marker's own line", "a `---`
park ends on the marker, inside its line" — written as the reason to PUNT.  It
is the reason to PAY: `[203]`/`[204]` spend three columns and a flow close
spends one, so the premise is asked of nothing there.

### §26.1  The three payments, at the exact hypotheses each site holds -/

section Item207

open L4YAML.Proofs L4YAML.Proofs.IndentStackCover L4YAML.Proofs.LineOpenGuard

/-- The thirteen content-dispatch sites — §25's term, one ring down. -/
example {s_prep s' : ScannerState} {sp_scan' : SurfPos} {c : Char}
    (hpeek : s_prep.peek? = some c)
    (h_flow_disp : (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep).inFlow = false)
    (h_not_doc : (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep).col = 0 →
      atDocumentBoundary (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) = false)
    (h_dispatch : scanNextToken_dispatchContent
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) c = .ok s')
    (hcorr_result : ScannerSurfCorr s' sp_scan') :
    sp_scan'.col = 0 → s'.needIndentCheck = true :=
  content_park_nic_any hpeek h_flow_disp h_not_doc h_dispatch hcorr_result

/-- The two FLOW closes, which are not content dispatches: the `]` is one
    literal, and one literal is one column. -/
example {sc : ScannerState} {sp sp' : SurfPos} (h_close_lit : GLit ']' sp sp') :
    sp'.col = 0 → sc.needIndentCheck = true :=
  nic0_of_col_pos (by have := glit_col h_close_lit; omega)

/-- The `...` park, paid from the field it ALREADY carries — the wrapper pin
    for the constructor as well as the payment, so a signature drift fails
    here. -/
example {sc : ScannerState} {sp_start sp_block sp_scan : SurfPos}
    (h_line : sp_scan.col = 0 ∨ LineTailSuffix sp_scan.chars)
    (h_marker : SCDocumentEnd sp_block sp_scan)
    (h_arm : (sc.simpleKeyAllowed = true ∧ sc.simpleKey.possible = false) ∨ 0 < sp_scan.col)
    -- Item 284: and the offer the `...` records — the token the marker pushed,
    -- which `structural_dispatch_to_pending` reads off `scanDocumentEnd`.
    (h_offer : OfferPred sc.tokens)
    -- Item 320: and the dead register the marker leaves (lane (e)'s field).
    (h_noek : sc.explicitKeyLine = none)
    (h_next : sc.inFlow = false → NextIsSep sc) (h_ntop : sc.currentIndent < 0) :
    PendingNode sc false sp_start sp_block sp_scan :=
  PendingNodeF.pendingDocEnd (h_next := h_next) (h_offer := h_offer) (h_ntop := h_ntop) sp_start sp_block sp_scan h_line h_marker h_arm
    (nic0_of_col_pos (by rw [scDocumentEnd_col h_marker]; omega)) h_noek

/-- …and the `---` park, whose marker its producers hold but the constructor
    does not keep, which is why the field is stated rather than derived. -/
example {sp sp' : SurfPos} (h : SCDirectivesEnd sp sp') : sp'.col = 3 :=
  scDirectivesEnd_col h

/-! ### §26.2  What the ring buys: a reader with no case analysis in it

§24.1 wrote the `-`'s whole payment chain with `h_nic0` as a HYPOTHESIS,
because no park supplied it.  Eight of the nine `false`-indexed parks supply it
now — five by the field, three by refuting the premise from a column they
already carry — so the chain starts from a park.

**Measured at item 210 (§29): production never takes the saving.**  The reader
is applied nowhere but here.  The landing's case analysis is forced by ARM
SELECTION — the dispatcher must know which park it holds to choose which of the
five consumers to call — and once it has cased, the arm's own field is in hand.
The capability below is real; what it was built to remove is a split the landing
makes for another reason. -/

example {sc s_prep s' : ScannerState}
    {sp_start sp_block sp_scan sp_land sp_prep : SurfPos} {k : Nat}
    (h_noflow : s_prep.inFlow = false)
    (h_larm : sp_scan.col ≠ 0 → s_prep.inFlow = false →
      s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col ∧
      s_prep.simpleKeyAllowed = true ∧
      (s_prep.currentIndent ≤ (s_prep.col : Int) ∨ s_prep.indents.size ≤ 1))
    (h_park : PendingNode sc false sp_start sp_block sp_scan)
    -- The ninth park, named rather than hidden: `noPending` is where ring 1
    -- pays by its own route (`h_ntop`, eight producers).
    (h_virgin : sp_block = sp_scan → sp_scan.col = 0 → sc.needIndentCheck = true)
    (h_base : IndentStackBase.SentinelBase sc)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (hcol_land : sp_land.col = 0)
    (h_ind : SIndent k sp_land sp_prep)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) '-' = .ok (some s')) :
    s'.currentIndent ≤ (k : Int) :=
  indicator_top_dash hcol_land h_ind hcorr_prep
    (dash_landing_floor h_noflow h_larm (h_park.nic0 h_virgin) h_base h_preprocess)
    h_dispatch

/-! ### §26.3  Why `noPending` is the arm that stays open

The reader's premise is not a gap in the measurement, it is the measurement.  A
block-context virgin park is AT column 0 by its own field, so the flag's
hypothesis there is SATISFIED rather than refuted — the one park of the nine
where no column can answer and a field would have to.  That is also the park
§24's table pays through `noPending.h_ntop` instead, so nothing is waiting on
this. -/

example {sc : ScannerState} {sp : SurfPos}
    (h_noflow : sc.inFlow = false)
    (h_col : sp.col = 0 ∨ sc.inFlow = true) : sp.col = 0 :=
  h_col.resolve_right (by rw [h_noflow]; simp)

/-- …and the premise the five field-carrying parks answer is not free either:
    a state at column 0 with the check DOWN exists, so `nic0_of_col_pos` cannot
    be strengthened into a term that needs no column. -/
example : ∃ s : ScannerState, s.col = 0 ∧ s.needIndentCheck = false :=
  ⟨{ ScannerState.mk' "x" with needIndentCheck := false }, rfl, rfl⟩

end Item207

/-! ### §26.4  The same claim at the RUNTIME, split by whether it is ASKED

Item 206's §25.3 asked one question of twelve shapes.  This item's claim divides
them, and the division is the check: the parks that pay by a COLUMN must
produce no column-0 park at all, and the parks that pay by a TERM must produce
some.  Both totals are asserted, so neither half can start passing vacuously.

`parkRow` is §25.3's, unchanged: `(parks, parks at column 0, no park at a line
start with the check down)`. -/

-- ASKED: six shapes whose content scan reaches a line start — the root and
-- mapping-value block scalars, the entry-level one, one under a `---`, one
-- before a `...`, and one in an explicit key.  Exactly one column-0 park each.
private def asked207 : List String :=
  ["a: |\n  x\nb: 2\n", "- |\n  x\n- b\n", "---\na: |\n  x\nb: 2\n",
   "k:\n  - |\n    x\n  - y\n", "a: |\n  x\n...\n", "? |\n  x\n: b\n"]

#guard parkRow "a: |\n  x\nb: 2\n" == (6, 1, true)
#guard parkRow "- |\n  x\n- b\n" == (4, 1, true)
#guard parkRow "---\na: |\n  x\nb: 2\n" == (7, 1, true)
#guard parkRow "k:\n  - |\n    x\n  - y\n" == (6, 1, true)
#guard parkRow "a: |\n  x\n...\n" == (4, 1, true)
#guard parkRow "? |\n  x\n: b\n" == (4, 1, true)

-- VACUOUS: ten shapes covering the three dispatchers whose parks pay by a
-- column — the two markers and a directive document (structural), the flow
-- closes (flow indicators), the quoted entry and the two indicators.  No
-- column-0 park anywhere.
private def vacuous207 : List String :=
  ["---\na: 1\n", "a: 1\n...\n", "a: 1\n...\n---\nb: 2\n", "%YAML 1.2\n---\na: 1\n",
   "[1, 2]\n", "{a: b}\n", "a: [1, 2]\nb: 3\n", "- \"x\"\n- y\n",
   "? a\n: b\n", "- - a\n- b\n"]

#guard parkRow "---\na: 1\n" == (4, 0, true)
#guard parkRow "a: 1\n...\n" == (4, 0, true)
#guard parkRow "a: 1\n...\n---\nb: 2\n" == (8, 0, true)
#guard parkRow "%YAML 1.2\n---\na: 1\n" == (5, 0, true)
#guard parkRow "[1, 2]\n" == (5, 0, true)
#guard parkRow "{a: b}\n" == (5, 0, true)
#guard parkRow "a: [1, 2]\nb: 3\n" == (10, 0, true)
#guard parkRow "- \"x\"\n- y\n" == (4, 0, true)
#guard parkRow "? a\n: b\n" == (4, 0, true)
#guard parkRow "- - a\n- b\n" == (5, 0, true)

-- The invariant over both halves…
#guard (asked207 ++ vacuous207).all (fun i => (parkRow i).2.2)
-- …and the division, as two numbers that cannot both drift.
#guard asked207.length == 6
#guard vacuous207.length == 10
#guard (asked207.map (fun i => (parkRow i).2.1)).sum == 6
#guard (vacuous207.map (fun i => (parkRow i).2.1)).sum == 0

/-! ## §27  The FIRST ring, six of seven — and an error is not a producer
    (item 208)

§26 closed the second ring, which unblocked two of the seven producers §24 had
left open.  This item pays ring 1 itself: `pendingBlock.h_park_top`, the number
item 204 proved `block_dispatch_deferred_stamp_compact`'s class FALSE without.

**Every count in §24's table was a reading, and re-deriving them moved two.**

| what | §24 recorded | instrument | why it moved |
|---|---|---|---|
| ring 1's producers | 7 | **7** | — (`lake run price -- park-top ring1`) |
| `noPending`'s producers | 8 | **8** | right number, never re-derived; the naive census says **11** |
| the blanket closure floor | 52 | **49** | the same three errors, counted as producers |
| the compact fill's price | "item 204's other six" | **1** payer → a field with **6** producers | two different questions, one number (and the **6** is itself corrected to **3** at §28: it priced a field where the carrier is a conjunct) |

**An error is not a producer.**  A constructor application whose arguments are
`by` blocks reports one failure per broken block, so the raw error list counts
the SHAPE of a payment, not the sites that make it.  `noPending` has one such
producer — the stream seed, whose `h_arm`, `h_noek` and now `h_ntop` are each a
tactic block — and it alone turns a census of 8 into a list of 11.  All three
instruments collapse cascades now and print what they collapsed, and the proof
that the collapse is the right one is in this item's own diff: paying `h_ntop`
gave the seed a FOURTH `by` block, the raw count went 11 → 12, and the census
held at 8.

**Six of the seven pay, and the seventh is priced rather than forecast.**

| producer | what pays the `-`'s floor |
|---|---|
| `accum_block_on_pendingBlock`, landed ×2 | `landing_floor_of_arm` — the park is at `n + 1`, so the walk crossed a break and the unwind ran |
| `accum_block_on_closeThenBlock`, landed | `dash_landing_floor` — item 207's flag where the park stands ON a line start, the walk where it stands off one |
| `accum_block_on_pendingBlockContent`, landed | the same |
| `accum_block_on_noPending` | `noPending.h_ntop` — the seed's stack is EMPTY, which floors every landing column at once |
| `accum_block_on_pendingBlock`, inline | this very field, one park back: the carrier feeds itself |
| `accum_block_on_closeThenBlock`, compact fill | **nothing yet** — `Or.inr trivial` |

The seventh is a `-` scanned INLINE off an already-open `[185]`/`[186]` slot
(`? - a`).  No break was crossed, so preprocessing's unwind never ran and the
stack the `-` pushes onto is the SLOT's — a number neither the landing nor this
park states.  Its price is three rings and all three are measured:
`lake run price -- vslot-top` says **1** payer (`accum_block_pending`'s relay,
whose raw error list reads five and whose four extras are arms of one tuple);
that payer needs a top field on `pendingMapValue`, ~~**6** producers, one in
each `*_open_map` lemma~~ (`lake run price -- park-top pendingMapValue`); and
not one of those six holds the dispatch floor such a field would be built from.
So `h_park_top` lands as an OPTION — item 154's shape, for item 154's reason —
and the arm lands with the ring below it.

**Corrected at item 209 (§28).**  The **6** prices a FIELD, and the honest
carrier is a CONJUNCT on `h_vslot` — read only where there is a slot to fill,
paid only by the producers that open one, which is **3**
(`lake run price -- mv-slot-top`).  The two that fall away are the implicit-key
openers, whose push is at the KEY's column rather than the indicator's: the
price that vanished is also the hardest part of the price that stayed.  Ring 3
under them is **6** call sites in 4 declarations
(`lake run price -- open-map`) — **9** in 6 if the field is asked of all six
producers, which is the number a field would have cost. -/

section Item208
open L4YAML.Proofs L4YAML.Proofs.IndentStackCover

/-! ### §27.1  The three payments that are new here

The seed's, which is a FIELD because the park is already at the line start the
other arms are carried down to; the flow producers' refutation, which is the
same one they hand `h_col`, `h_arm`, `h_nodoc` and `h_noek`; and the inline
arm's, where the carrier is its own payer. -/

/-- The seed's stack is empty, and empty floors every column. -/
example {sc s_prep : ScannerState} {c : Char}
    (h_noflow : sc.inFlow = false)
    (h_ntop : sc.inFlow = false → sc.currentIndent < 0)
    (h_base : IndentStackBase.SentinelBase sc)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.currentIndent ≤ (s_prep.col : Int) :=
  dash_dispatch_floor h_base (by have := h_ntop h_noflow; omega) h_preprocess

/-- The seven flow-interior producers pay by refuting, from the one fact all
    seven hold — and this is the fifth face on `noPending` they pay that way. -/
example {sc : ScannerState} {n : Nat} (h_fl1 : sc.flowLevel = n + 1) :
    sc.inFlow = false → sc.currentIndent < 0 :=
  ntop_of_flowLevel_succ h_fl1

/-- The INLINE arm, where the field is spent to pay itself one park on: no
    break, so no unwind, so the stack the `-` pushes onto is the park's. -/
example {sc s_prep s' : ScannerState} {sp_prep : SurfPos} {n m : Nat}
    (h_top : sc.currentIndent ≤ (n : Int))
    (h_base : IndentStackBase.SentinelBase sc)
    (h_col : sp_prep.col = n + 1 + m)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) '-' = .ok (some s')) :
    s'.currentIndent ≤ ((n + 1 + m : Nat) : Int) :=
  indicator_top_dash_at_col h_col hcorr_prep
    (dash_dispatch_floor h_base
      (by have hc := hcorr_prep.col_eq; rw [← hc, h_col]; omega) h_preprocess)
    h_dispatch

/-! ### §27.2  The punt is STARVED, not false

The distinction §10 prices: a stuck goal is false, starved or hard, and they
cost differently.  The compact fill's floor is TRUE at every state the scanner
reaches — §27.3 measures it — and what is absent is a carrier.  Stated here as
the exact term the arm would spend, with the one number it cannot get as a
hypothesis, so the shape of item 209's payment is checked rather than
described. -/

example {sc s_prep s' : ScannerState} {sp_prep : SurfPos} {nv m : Nat}
    -- the conjunct `lake run price -- vslot-top` prices at ONE payer
    (h_slot_top : sc.currentIndent ≤ (nv : Int))
    (h_base : IndentStackBase.SentinelBase sc)
    (h_col : sp_prep.col = nv + 1 + m)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) '-' = .ok (some s')) :
    s'.currentIndent ≤ ((nv + 1 + m : Nat) : Int) :=
  indicator_top_dash_at_col h_col hcorr_prep
    (dash_dispatch_floor h_base
      (by have hc := hcorr_prep.col_eq; rw [← hc, h_col]; omega) h_preprocess)
    h_dispatch

/-- …and the control that makes that a real gap rather than a missing `omega`:
    a state whose stack top is strictly RIGHT of a column exists, so nothing
    derives the slot's floor from the slot's index alone. -/
example : ∃ s : ScannerState, ¬ (s.currentIndent ≤ (0 : Int)) :=
  ⟨{ ScannerState.mk' "x" with
       indents := #[{ column := 3, isSequence := false }] }, by decide⟩

end Item208

/-! ### §27.3  The same claim at the RUNTIME, and the punt measured beside it

`topRow` reads the pair the whole chain is about — the scanner's column and its
indent-stack top — at every state a scan reaches, and asks the dispatch floor
of each: `currentIndent ≤ col`.

The corpus splits the way the payment does.  `paid208` is the six arms that
carry a term; `punted208` is the compact fill, the seventh.  The invariant is
asserted on BOTH, which is the point: the arm that punts is not punting on a
falsehood, it is punting on a number no field states.  The seed's own `-1` is
pinned separately, because `noPending.h_ntop` is the one payment of the six
that is a witness rather than a reading. -/

private def topStates (input : String) : List (Nat × Int) :=
  let rec go (s : ScannerState) (fuel : Nat) (acc : List (Nat × Int)) : List (Nat × Int) :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      match scanNextToken s with
      | .ok (some s') => go s' fuel' ((s'.col, s'.currentIndent) :: acc)
      | _ => acc.reverse
  go ((ScannerState.mk' input).emit .streamStart) 200 []

/-- `(states, states whose top floors their column, the invariant)`. -/
private def topRow (input : String) : Nat × Nat × Bool :=
  let ts := topStates input
  (ts.length, (ts.filter (fun t => t.2 ≤ (t.1 : Int))).length,
   ts.all (fun t => t.2 ≤ (t.1 : Int)))

-- PAID: the six arms, one shape each — the seed's `-`, the nested and landed
-- siblings, the closed-park landing, the entry-content landing, and a landed
-- `-` behind a marker park.
private def paid208 : List String :=
  ["- a\n- b\n", "- - a\n", "  - a\n  - b\n", "a: \"x\"\n- b\n",
   "- \"x\"\n- b\n", "---\n- a\n"]

#guard topRow "- a\n- b\n" == (4, 4, true)
#guard topRow "- - a\n" == (3, 3, true)
#guard topRow "  - a\n  - b\n" == (4, 4, true)
#guard topRow "a: \"x\"\n- b\n" == (3, 3, true)
#guard topRow "- \"x\"\n- b\n" == (4, 4, true)
#guard topRow "---\n- a\n" == (3, 3, true)

-- PUNTED: the compact fill of an open `[185]`/`[186]` slot, in the three
-- shapes the arm covers.  Same invariant, no carrier.
private def punted208 : List String :=
  ["? - a\n: w\n", "? ? b\n: w\n", "? - a\n: - w\n"]

#guard topRow "? - a\n: w\n" == (5, 5, true)
#guard topRow "? ? b\n: w\n" == (5, 5, true)
#guard topRow "? - a\n: - w\n" == (6, 6, true)

-- …and the two dedent shapes, where the floor is least obvious and where a
-- regression in preprocessing's unwind would show up first.
#guard topRow "k:\n  - a\n- b\n" == (4, 4, true)
#guard topRow "-\n  -\n- b\n" == (4, 4, true)

-- The invariant over both halves — the claim that makes the punt a MISSING
-- CARRIER rather than a false branch.
#guard (paid208 ++ punted208).all (fun i => (topRow i).2.2)
-- …and the division, as two numbers that cannot both drift.
#guard paid208.length == 6
#guard punted208.length == 3
-- Every state of every shape floors its column: the two totals agree exactly.
#guard (paid208 ++ punted208).all (fun i => (topRow i).1 == (topRow i).2.1)

-- The seed's own reading, which is what `noPending.h_ntop` states: before the
-- first token is scanned the indent stack is EMPTY and `currentIndent` is -1.
#guard ((ScannerState.mk' "k:\n  - a\n- b\n").emit .streamStart).currentIndent == -1
#guard (topStates "k:\n  - a\n- b\n").head? == some (1, -1)

/-! ## §28  The FIRST ring's SEVENTH arm, and the CLASS that goes with it
    (item 209)

§27 paid six of ring 1's seven and priced the seventh at three rings.  This
item pays it, makes `pendingBlock.h_park_top` REQUIRED, and spends the number
on what item 204 bought it for: `block_dispatch_deferred_stamp_compact` is
DELETED, its two sites replaced by `compact_deferral_refuted … |>.elim`.

**Two of §27's numbers moved, and both moved the same way §27's own did — the
instrument answered a question nobody had asked.**

| what | §27 recorded | instrument | why it moved |
|---|---|---|---|
| the field on `pendingMapValue` | **6** producers | **3** | the **6** prices a FIELD; the carrier is a CONJUNCT on `h_vslot`, read only where there is a slot and paid only by the openers that make one (`lake run price -- mv-slot-top`) |
| the ring under it | "not one of the six holds the floor" | **6** call sites in 4 declarations | true of the six as stated, and the relay above two of them has held the floor since item 147 — inside `h_cov`, as an option (`lake run price -- open-map`) |

The three that owe nothing are `colon_open_map`, `colon_open_map_implicit` and
`colon_open_map_props` — `[189]`'s keyless `:` and the two implicit-key
openers, which item 125 already recorded as paying `h_vslot` no slot at all
because `s-l+block-node` has no compact alternative.  They are also exactly the
two whose `scanValuePrepare` pushes at the KEY's column rather than the
indicator's, and so the only two whose top would need a premise stronger than
the dispatch floor.  **The price that fell away was the hard part of the price
that stayed**, and the reason is a fact about the grammar that was already
written down one field over.

**Ring 3, and every payment in it is item 208's own field spent one lemma
further out.**

| caller | what pays the dispatch floor |
|---|---|
| `accum_block_on_noPending` → `indicator_open_map` | `noPending.h_ntop` — the seed's empty stack |
| `accum_block_on_closeThenBlock` → `indicator_open_map`, `colon_open_map_explicit` | `dash_landing_floor` off item 207's `h_nic0` |
| `accum_block_on_pendingBlockContent` → both | the same |
| `accum_block_on_pendingBlock` → both | `landing_floor_of_arm` — the park is at `n + 1`, never at a line start |
| `accum_block_on_closeThenBlock` → `compact_open_map` | the SLOT's own top, the new `h_vslot` conjunct |
| `accum_block_on_pendingBlock` → `compact_open_map` | `pendingBlock.h_park_top`, now required |

The last two are the chain closing on itself: the carrier that the compact fill
spends is the carrier the compact fill's own park hands on.

**And what it buys.**  `h_park_top` required makes `compact_deferral_refuted`
firable, and firing it deletes a wrapper.  Item 204 proved that refutation and
could spend neither of its two missing facts; §28.1 is the pair, §28.2 is the
class, §28.3 is the same claim at the runtime. -/

section Item209
open L4YAML.Proofs L4YAML.Proofs.IndentStackCover

/-! ### §28.1  The two facts item 204 could not spend

The first is ring 1's seventh arm.  The second is a conjunct
`preprocess_some_ssl_comments_anyCol` has always concluded and
`preprocess_some_ssl_comments_landing` dropped when it repackaged — item 204's
own second finding, a datum proved upstream and discarded by its reader. -/

/-- The seventh arm: an inline `-` off an open slot, its top read off the
    slot's.  No break was crossed, so `dash_dispatch_floor`'s PARK disjunct is
    the live one and the slot's bound is the dispatch's floor a fortiori. -/
example {sc s_prep s' : ScannerState} {sp_scan sp_prep : SurfPos} {nv m : Nat}
    (h_slot_top : sc.currentIndent ≤ (nv : Int))
    (h_col_vslot : sp_scan.col = nv + 1)
    (h_ind : SIndent m sp_scan sp_prep)
    (h_base : IndentStackBase.SentinelBase sc)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, '-')))
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) '-' = .ok (some s')) :
    s'.currentIndent ≤ ((nv + 1 + m : Nat) : Int) :=
  indicator_top_dash_at_col (by have := SIndent_col h_ind; omega) hcorr_prep
    (dash_dispatch_floor h_base
      (by have hc := (hcorr_prep.col_eq).symm; have := SIndent_col h_ind; omega)
      h_preprocess)
    h_dispatch

/-- The same reading at the `?`/`:` openers, which is what `pendingMapValue`'s
    own conjunct is built from: `[187]`'s push is at the indicator's column and
    `[196]`'s at the key's, and a FRESH save makes them the same column. -/
example {s_prep s' : ScannerState} {sp_prep : SurfPos} {k : Nat} {c : Char}
    (hc : c = ':' ∨ c = '?')
    (hcol_prep : sp_prep.col = k)
    (hcorr_prep : ScannerSurfCorr s_prep sp_prep)
    (h_save : s_prep.simpleKey.pos.col = s_prep.col)
    (h_noflow : (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true }
      else s_prep).inFlow = false)
    (h_fl : s_prep.currentIndent ≤ (s_prep.col : Int))
    (h_dispatch : scanNextToken_dispatchBlockIndicators
        (if s_prep.allowDirectives then
          { s_prep with allowDirectives := false, documentEverStarted := true }
        else s_prep) c = .ok (some s')) :
    s'.currentIndent ≤ (k : Int) :=
  indicator_top_kv_at_col hc hcol_prep hcorr_prep h_save h_noflow h_fl h_dispatch

/-- The dropped conjunct, recovered: with the park's flag down, the landing
    splitter now says EITHER a break was crossed — a column-0 landing — OR the
    stack the dispatch reads is the park's own, untouched.  That second arm is
    the fact `compact_deferral_refuted` spends, and until this item the
    splitter's mid arm dropped it on the floor. -/
example {sc s_prep : ScannerState} {sp : SurfPos} {c : Char}
    (hcorr : ScannerSurfCorr sc sp)
    (hok : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (h_nic : sc.needIndentCheck = false)
    (h_gate : sc.col ≠ 0 → ¬(Proofs.ScannerCoupling.CommentOk sc ∧ sc.peek? = some '#')) :
    (∃ sp_mid, SSLComments sp sp_mid ∧ sp_mid.col = 0) ∨
      s_prep.indents = sc.indents := by
  obtain ⟨sp_mid, _, _, h_disj, _, _, _, _⟩ :=
    preprocess_some_ssl_comments_landing sc sp s_prep c hcorr hok (GStar.nil _) (fun _ => h_gate)
  rcases h_disj with ⟨h_ssl, h_c0, _⟩ | ⟨_, _, _, h_ids⟩
  · exact Or.inl ⟨sp_mid, h_ssl, h_c0⟩
  · exact Or.inr (h_ids.1 h_nic)

/-! ### §28.2  The class is EMPTY, and the emptiness is a PROOF

`[197]`'s test is `col = currentIndent`.  At a compact fill the park stands one
column past its entry's index, the white run only moves the indicator further
right, and the step crossed no break — so the stack is the park's own and its
top is at or left of the index.  `currentIndent ≤ n < n + 1 ≤ col`, and the
branch is entered on an equation nothing satisfies. -/

example {sc s_prep : ScannerState}
    {sp_scan sp_mid sp_ws sp_p : SurfPos} {n : Nat} {c : Char}
    (h_mid : sp_mid = sp_scan ∧ sp_scan.col ≠ 0)
    (hws : GStar SSWhite sp_mid sp_ws)
    (h_pk : sp_p = sp_ws ∨ s_prep.peek? = none)
    (hcorr : ScannerSurfCorr s_prep sp_p)
    (hpeek : s_prep.peek? = some c)
    (h_col_old : sp_scan.col = n + 1)
    (h_stable : s_prep.indents = sc.indents)
    (h_top : sc.currentIndent ≤ (n : Int))
    (h_indent : ((if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true }
      else s_prep).col : Int) = (if s_prep.allowDirectives then
        { s_prep with allowDirectives := false, documentEverStarted := true }
      else s_prep).currentIndent) : False :=
  compact_deferral_refuted h_mid hws h_pk hcorr hpeek h_col_old h_stable h_top
    h_indent

/-- …and the arithmetic is NOT vacuous: drop `h_top` and the same three facts
    are satisfiable, which is §23.2's model restated at the number this item
    supplies. -/
example : ¬ (∀ (ci : Int) (col n : Nat),
    col = n + 1 → (col : Int) = ci → False) := by
  intro h; exact h 1 1 0 rfl rfl

end Item209

/-! ### §28.3  The same claim at the RUNTIME

§27.3 read the pair `(col, currentIndent)` at every state a scan REACHES and
found the dispatch floor `currentIndent ≤ col` everywhere.  This item's
refutation needs the STRICT form, and only where preprocessing stayed on the
line — which is what makes the measurement discriminating rather than a
restatement.

`prepRow` reads the PREPROCESSED state at every dispatch and splits the steps
by whether the walk crossed a line.  Two numbers per shape, and they answer
opposite questions: on same-line steps the top is STRICTLY left of the column,
every time; on crossed steps it is often EQUAL, which is the configuration
`[197]`'s test is satisfiable at and the one the compact class was read as. -/

/-- `(sameLine, s_prep.col, s_prep.currentIndent)` at every dispatch. -/
private def prepRows (input : String) : List (Bool × Nat × Int) :=
  let rec go (s : ScannerState) (fuel : Nat) (acc : List (Bool × Nat × Int)) :
      List (Bool × Nat × Int) :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      let acc' := match scanNextToken_preprocess s with
        | .ok (some (sp, _)) => (sp.line == s.line, sp.col, sp.currentIndent) :: acc
        | _ => acc
      match scanNextToken s with
      | .ok (some s') => go s' fuel' acc'
      | _ => acc'.reverse
  go ((ScannerState.mk' input).emit .streamStart) 200 []

/-- `(same-line steps, of those STRICT, crossed steps, of those EQUAL)`. -/
private def prepRow (input : String) : Nat × Nat × Nat × Nat :=
  let rs := prepRows input
  let same := rs.filter (fun r => r.1)
  let cross := rs.filter (fun r => !r.1)
  (same.length, (same.filter (fun r => r.2.2 < (r.2.1 : Int))).length,
   cross.length, (cross.filter (fun r => r.2.2 == (r.2.1 : Int))).length)

-- The three compact fills §27 punted and this item pays.
#guard prepRow "? - a\n: w\n" == (4, 4, 1, 1)
#guard prepRow "? ? b\n: w\n" == (4, 4, 1, 1)
#guard prepRow "? - a\n: - w\n" == (5, 5, 1, 1)
-- The six arms §27 paid.
#guard prepRow "- a\n- b\n" == (3, 3, 1, 1)
#guard prepRow "- - a\n" == (3, 3, 0, 0)
#guard prepRow "  - a\n  - b\n" == (3, 3, 1, 1)
#guard prepRow "a: \"x\"\n- b\n" == (3, 3, 1, 1)
#guard prepRow "- \"x\"\n- b\n" == (3, 3, 1, 1)
#guard prepRow "---\n- a\n" == (2, 2, 1, 0)
-- Dedents, a flow run with no unwind at all, and the landed explicit `:`.
#guard prepRow "k:\n  - a\n- b\n" == (3, 3, 2, 1)
#guard prepRow "-\n  -\n- b\n" == (2, 2, 2, 1)
#guard prepRow "a: [1, 2]\n" == (7, 7, 0, 0)
#guard prepRow "? a\n: b\n" == (3, 3, 1, 1)
#guard prepRow "? - a\n  - b\n: w\n" == (5, 5, 2, 2)

private def prep209 : List String :=
  ["? - a\n: w\n", "? ? b\n: w\n", "? - a\n: - w\n", "- a\n- b\n", "- - a\n",
   "  - a\n  - b\n", "a: \"x\"\n- b\n", "- \"x\"\n- b\n", "---\n- a\n",
   "k:\n  - a\n- b\n", "-\n  -\n- b\n", "a: [1, 2]\n", "? a\n: b\n",
   "? - a\n  - b\n: w\n"]

-- THE CLAIM: every same-line dispatch has its top STRICTLY left of its column.
#guard prep209.all (fun i => (prepRow i).1 == (prepRow i).2.1)
-- THE CONTROL: equality DOES occur — on crossed steps, twelve times over the
-- corpus — so the strict claim is a discrimination and not a tautology.
#guard (prep209.map (fun i => (prepRow i).2.2.2)).sum == 12
-- …and the corpus really reaches both kinds of step.
#guard (prep209.map (fun i => (prepRow i).1)).sum == 50
#guard (prep209.map (fun i => (prepRow i).2.2.1)).sum == 15
#guard prep209.length == 14
-- The one row read out in full: the `? - a` fill's three same-line dispatches
-- at `(0,-1)`, `(2,0)`, `(4,2)` — each strictly floored — and the landing's
-- own `(0,0)`, which is the equality the class was read as holding inline.
#guard prepRows "? - a\n: w\n"
    == [(true, 0, -1), (true, 2, 0), (true, 4, 2), (false, 0, 0), (true, 2, 0)]

/-! ## §29  The landing ring, RE-DERIVED — and the number was a census of a
different OBJECT (item 210)

Item 205 recorded the block landing's half of `_stamp_compact`'s carrier chain
in one sentence, and every number in that sentence has since been re-derived by
an instrument except one:

> That premise — `sp_scan.col = 0 → sc.needIndentCheck = true`, item 154's field
> read at the BLOCK landing — has **12** application sites, of which 5 pay by
> refuting the hypothesis from a column field the park already carries.

The **12** rode five NEXT lists verbatim — 205, 206, 207, 208, 209 — as the ring
still to pay.  `lake run price -- landing-nic0` is the instrument it never had:
it splices a SECOND copy of the premise into a landing consumer's signature,
rebuilds, and groups the failures by the declaration containing them, which is
`lake run price -- park-top`'s method one ring further out.  **The census is 15 sites
across 4 declarations**, and the five per-lemma runs sum to the blanket one,
which is the instrument's own control.

| probed consumer | sites | where they sit |
|---|---|---|
| `accum_block_on_closeThenBlock` | **11** | 7 in `accum_block_pending`, 2 in `…_pendingContent`, 1 in `…_pendingBlockContent`, 1 in `…_pendingBlock` |
| `accum_block_on_noPending` | 1 | `accum_block_pending` |
| `accum_block_on_pendingContent` | 1 | `accum_block_pending` |
| `accum_block_on_pendingBlockContent` | 1 | `accum_block_pending` |
| `accum_block_on_pendingBlock` | 1 | `accum_block_pending` |

**The 5 is exactly right; the 12 is a census of a different object.**  `payers`
splits the fifteen by what each site spends:

| payment | sites |
|---|---|
| a COLUMN refutation — `nic0_of_col_pos` off `pendingProps.h_col0` (2), `pendingMapValue.h_col0` (2), `pendingBlock.h_col` (1) | **5** |
| the PARK's own field — `pendingDocEnd`, `pendingDocStart`, `pendingContent`, `pendingFlow`, `pendingBlockContent`, one each | **5** |
| a RELAY — a landing arm handing its OWN premise to another landing arm | **3** |
| another route — `noPending`'s `h_ntop`, `pendingBlock`'s `h_floor208`: the two arms that take no flag at all | **2** |

Item 205's five are the five, and the three parks it named are the three.  What
a park census cannot see is the RELAY: **12 = 15 − 3, and the three missing
sites are exactly the ones where no park stands.**  A consumer calling a
consumer holds a premise, not a `PendingNode`, so the 12 is a correct count of
the park-FACING payments and a wrong one of the premise's own sites.  That is
[item 209]'s lesson taken the other way round — there the unit was right and the
object wrong; here the object is a park under both readings, and the premise's
sites are not parks.

**The ring closed two items before the ledger said so.**  Item 208 threaded this
premise through the consumers in order to pay two of ring 1's seven producers,
and printed what it cost: *"a premise threaded through five consumer lemmas and
fifteen call sites, and nothing else."*  That fifteen is this census — published
by the item that discharged the forecast, and never matched to it.  Thirteen of
the fifteen pay the flag today and the other two take no flag.

**The control is the `drop` mode**: rename the premise in each carrier's
signature, leaving its arity alone, and the body stops compiling at **9** sites
— 6 `dash_landing_floor` applications and 3 relays, across the three consumers
that carry it (3 / 2 / 4).  Nothing here is a premise its consumer does not
read, which is item 197's rule asked of a premise instead of a field.

**And `PendingNodeF.nic0` is spent nowhere in production.**  Item 207 built the
reader so that `dash_landing_floor` would be "spendable at a block landing
without asking which park it is standing off"; the capability is real and §26.2
exercises it, but the landing never takes the saving, because its case split is
forced by ARM SELECTION rather than by the flag — the dispatcher must know which
park it holds to pick which of the five consumers to call, and once it does, the
arm's own field is in hand.  A reader that removes a case analysis is worth what
that case analysis costs, and a split you must make anyway is free.

### §29.1  The fifth column refutation, at the site outside the dispatcher

Four of the five refuting payments sit in `accum_block_pending`, where the park
has just been `cases`d.  The fifth is at `accum_block_on_pendingBlock`'s relay,
and it is the site that makes the two censuses differ: a park is in hand there,
but the consumer being called is another landing arm. -/

section Item210
open L4YAML.Proofs L4YAML.Proofs.IndentStackCover

example {sc s_prep : ScannerState} {sp_scan : SurfPos} {c : Char} {n : Nat}
    (h_col_old : sp_scan.col = n + 1)
    (h_noflow : s_prep.inFlow = false)
    (h_larm : sp_scan.col ≠ 0 → s_prep.inFlow = false →
      s_prep.simpleKey.possible = true ∧ s_prep.simpleKey.pos.col = s_prep.col ∧
      s_prep.simpleKeyAllowed = true ∧
      (s_prep.currentIndent ≤ (s_prep.col : Int) ∨ s_prep.indents.size ≤ 1))
    (h_base : IndentStackBase.SentinelBase sc)
    (h_preprocess : scanNextToken_preprocess sc = .ok (some (s_prep, c))) :
    s_prep.currentIndent ≤ (s_prep.col : Int) :=
  dash_landing_floor h_noflow h_larm (nic0_of_col_pos (by omega)) h_base
    h_preprocess

/-! …and the arm that takes no flag takes none because no column can answer it:
`noPending`'s own field puts a block-context virgin park AT column 0, which is
where `nic0_of_col_pos`' hypothesis is false rather than vacuous.  §26.3 states
the first half; this is why the second half cannot be had. -/

example {sp : SurfPos} (h : sp.col = 0) : ¬ (0 < sp.col) := by omega

/-! ### §29.2  The same claim at the RUNTIME, read AT THE LANDING

§25.3 and §26.4 asked *is any park at a line start with the check down?* of every
park the scanner makes.  This item's object is narrower and so is its reading
point: the premise is supplied only where a BLOCK INDICATOR lands, so `landRow`
asks it there — the park's own `(col, needIndentCheck)` at each step whose
preprocessed dispatch character is `-`, `?` or `:`, and nowhere else.

Three numbers per shape, and the middle one is what makes it a check: the
landings, those standing off a park at column 0 — where the flag's hypothesis is
LIVE and `landing_floor_of_arm` gives nothing — and those of THOSE with the
check armed.  The claim is that the second and third are equal; the control is
that the second is not zero. -/

/-- `(park col, park check, dispatch char)` at every block-indicator landing. -/
private def landRows (input : String) : List (Nat × Bool × Char) :=
  let rec go (s : ScannerState) (fuel : Nat) (acc : List (Nat × Bool × Char)) :
      List (Nat × Bool × Char) :=
    match fuel with
    | 0 => acc.reverse
    | fuel' + 1 =>
      let acc' := match scanNextToken_preprocess s with
        | .ok (some (_, c)) =>
          if c == '-' || c == '?' || c == ':' then
            (s.col, s.needIndentCheck, c) :: acc
          else acc
        | _ => acc
      match scanNextToken s with
      | .ok (some s') => go s' fuel' acc'
      | _ => acc'.reverse
  go ((ScannerState.mk' input).emit .streamStart) 200 []

/-- `(landings, off a column-0 park, of those ARMED)`. -/
private def landRow (input : String) : Nat × Nat × Nat :=
  let rs := landRows input
  let zero := rs.filter (fun r => r.1 == 0)
  (rs.length, zero.length, (zero.filter (fun r => r.2.1)).length)

-- The three block indicators off parks inside a line, and off parks at one.
#guard landRow "- a\n- b\n" == (2, 1, 1)
#guard landRow "- - a\n" == (2, 1, 1)
#guard landRow "? a\n: b\n" == (2, 1, 1)
#guard landRow "k:\n  - a\n- b\n" == (3, 0, 0)
-- A block scalar is the content scan that reaches a line start; a block
-- indicator landing behind one is where the flag is asked and answered.
#guard landRow "a: |\n  x\n- b\n" == (2, 1, 1)
#guard landRow "a: |\n  x\nb: 2\n" == (2, 0, 0)
#guard landRow "|\n x\n- a\n" == (1, 1, 1)
#guard landRow "- |\n  x\n- b\n" == (2, 2, 2)
#guard landRow "a: >\n  x\n- b\n" == (2, 1, 1)
#guard landRow "? a\n: |\n  x\n? b\n: c\n" == (4, 2, 2)
-- The markers, a flow run, a compact fill, a dedent ladder, a quoted scalar.
#guard landRow "---\n- a\n" == (2, 1, 1)
#guard landRow "...\n- a\n" == (1, 0, 0)
#guard landRow "? - a\n: w\n" == (3, 1, 1)
#guard landRow "-\n  -\n- b\n" == (3, 1, 1)
#guard landRow "a: [1, 2]\n- b\n" == (2, 0, 0)
#guard landRow "? [a]\n: b: c\n" == (3, 1, 1)
#guard landRow "a: \"x\"\n- b\n" == (2, 0, 0)
#guard landRow "k:\n  :\nb: 2\n" == (3, 0, 0)

private def land210 : List String :=
  ["- a\n- b\n", "- - a\n", "? a\n: b\n", "k:\n  - a\n- b\n",
   "a: |\n  x\n- b\n", "a: |\n  x\nb: 2\n", "|\n x\n- a\n",
   "---\n- a\n", "...\n- a\n", "? - a\n: w\n", "-\n  -\n- b\n",
   "a: [1, 2]\n- b\n", "? [a]\n: b: c\n", "a: \"x\"\n- b\n",
   "- |\n  x\n- b\n", "k:\n  :\nb: 2\n", "a: >\n  x\n- b\n",
   "? a\n: |\n  x\n? b\n: c\n"]

-- THE CLAIM: every landing off a park at a line start finds the check ARMED.
#guard land210.all (fun i => (landRow i).2.1 == (landRow i).2.2)
-- THE CONTROL: the hypothesis is LIVE — fourteen of the forty-one landings
-- stand off a column-0 park, so the claim is not passing vacuously…
#guard (land210.map (fun i => (landRow i).2.1)).sum == 14
#guard (land210.map (fun i => (landRow i).2.2)).sum == 14
-- …and the other twenty-seven stand inside a line, which is the half the five
-- column refutations pay.
#guard (land210.map (fun i => (landRow i).1)).sum == 41
#guard land210.length == 18
-- The row read out in full: one shape holding BOTH halves — a `:` landing off a
-- park at column 1 with the check DOWN (so a check-down park is reachable) and
-- a `-` landing off a park at column 0 with it UP.
#guard landRows "a: |\n  x\n- b\n" == [(1, false, ':'), (0, true, '-')]

end Item210

/-! ## §30  `_stamp_nopack`'s DOMAIN, measured — the pack's flip census and the
class-A `:` by key shape (item 301)

Item 264 §3 carried `_stamp_nopack` as STARVED with item 187's carrier — the
seq-spaces alternative at `accum_block_on_closeThenBlock`'s dash arm — and item
188 paid that carrier; the three applications did not move, and what they still
stand under was not re-measured after it.  Two instruments do that here.

**The flip, over the whole pack family at once.**  `lake run pack-census -- flip`
(`Scripts/Pack/Census.lean`, formerly `scripts/pack_flip_census.py`)
flips the family's NAMED alternative — since item 311 every value-line pack,
chain pack and value-line stack in `StreamAccum` is typed `… ∨ PackAlt sc`
(`∨ PackAltG g` on the flow frame), and the script rewrites the two bodies to
`False` in ONE patched tree, sorries the three conversion stubs (the lanes'
obligations, counted as `stubs`), and iterates `lake env lean` to a fixpoint: each
`Or.inr trivial` it breaks is sorried (a DECLINE), each relay from an unflipped
`∨ True` source is wrapped (a RELAY), and the tree is restored byte-identical.
Item 312 gave it a second flip, `pack-census -- residue` (the Python's `--alt refused`): `PackAlt sc` becomes the predicate
itself, so a relay between two park states is a type error the census wraps in a
probe and counts as `relayState` — the transports the lanes owe, which the `False`
flip reads as the identity.  Item 186
ran a one-field flip and read 23 payments; item 187 counted 31 alternatives in
16 declarations by grep; §7 and §9 ran one-field flips at four fields and found
each one's surface SMALLER than the family's.  The whole-family flip reads
**103 sites in 20 declarations, in 3 rounds** (101 + 2 + 0): 102 declines and
one relay (none since item 309: `frameChainUnion` is generic in the alternative).  By shape, **70** are split leaves — `| Or.inr _ => Or.inr trivial`,
a decline conditional on the incoming optional declining, i.e. TRANSPORT — and
**32** are unconditional, the ROOTS — **29** since item 307 threaded the three γ roots.  The pin is read from this side by the
script, as `expectedInlineArms` is. -/

-- 2026-10-20 (item 307): `uncond` 32 → 29, `leaf` 70 → 72 — the three γ roots are threaded
-- (`h_vpack` from the closed park's stack, closed), so their bare declines are gone.
-- 2026-10-20 (item 309): `sites` 102 → 99, `decls` 20 → 18, `rounds` 3 → 2, `decline` 101 → 99, `relay` 1 → 0, `leaf` 72 → 70 — `frameChainUnion`, `flowVPack_of_close` and
-- `explFrameValueLine` are generic in the alternative (item 309): the flip reaches them through their callers, so
-- the one RELAY (`question_open_map`'s union of the frame above) and the two helpers' own leaves (`Or.inr h` relays
-- now) are no longer sites of the family's textual surface; the roots stand at 29.
-- 2026-10-21 (item 311): the flip is the family's NAMED alternative — `PackAlt`'s and `PackAltG`'s one body each
-- → `False` — so it reads the whole component item 310 found: the 99 pack sites stand (70 leaves, 29 roots, matched
-- by declaration and source line) and the chain-pack and value-stack families add 165 (91 leaves, 74 roots) in 24
-- declarations, 6 new to the surface; `rounds` 2 → 4 (item 312: the cap — see below); the three conversion stubs (`ofRefused`, `ofPark`,
-- `ofGateClose`) are sorried up front and counted as `stubs`, not as sites; the leaf reading also accepts
-- `| … => exact Or.inr trivial`.
-- 2026-10-21 (item 312): `rounds` 4 → 2 — the four rounds were Lean's 100-error cap (`maxErrors`), not the component's
-- depth: the census raises the cap, and the same 264 sites are read at once.
-- 2026-10-21 (item 313): `stubs` 3 → 4 — `PackAlt.step_content`, lane (b)'s transport wrapper, is `trivial` with its
-- predicate proof promised after `-- refused:`; the `False` flip sorries every promised body (a lemma, not a site).
-- 2026-10-21 (item 314): `sites` 264 → 203, `leaf` 161 → 100, `stubs` 4 → 5 — the content lane's sixty-one
-- leaves hand the alternative on (through `PackAlt.step_content`/`step_dispatch` or verbatim) and are no `trivial` to flip;
-- `PackAlt.step_dispatch` is the fifth promised body.
-- 2026-10-21 (item 315): `sites` 203 → 197, `leaf` 100 → 94 — the two key-pack lemmas' six transport arms
-- step through `PackAlt.step_content` (`entryPropsKeyPack_of_dispatch` takes the content dispatch as a premise).
-- 2026-10-21 (item 318): `sites` 197 → 196, `leaf` 94 → 93, `stubs` 5 → 7 — the predicate is the dead register alone
-- (item 317 ended the register at a marker, so the sentinel disjunct had no producer); the block lane's two transport
-- wrappers `PackAlt.step_blockEntry`/`step_value` are the sixth and seventh promised bodies, and one dash-arm leaf of
-- `accum_block_on_pendingBlock` is paid through the first (item 319's consumer probe).
-- 2026-10-21 (item 319): `sites` 196 → 163, `leaf` 93 → 60 — the block lane's thirty-three leaf transports and identities
-- are paid (fourteen through `PackAlt.step_blockEntry`, nineteen `Or.inr h_alt` at the park's own state); the two `h_resKslot`
-- relays were never sites of this mode.  The roots stand at 103.
-- 2026-10-21 (item 320): `sites` 163 → 155, `uncond` 103 → 95 — the eight marker-arm premises of `accum_block_pending` and
-- `accum_content_pending` pay through `PackAlt.ofRefused h_noek…` (the marker parks' dead-register field, lane (e)); the
-- eighteen other `(Or.inr trivial)` of those arms are `∨ True` optionals, which this mode reads as relays when paid and
-- which are therefore not paid; the surfaced `h_seqFramesV` relay was never a site of this mode.
-- 2026-10-21 (item 321): `sites` 155 → 146 — `accum_block_on_noPending`'s five roots pay from its own
-- `h_noek` (three through `PackAlt.step_blockEntry`, two directly, item 186's fact), `colon_open_map_props`'s three leaves through
-- `PackAlt.step_value` and `question_open_map`'s have-block identity: the roots fall by five, the leaves by four.
-- 2026-10-21 (item 322): `sites` 146 → 140, `leaf` 56 → 50 — the colon openers' six leaves
-- (`colon_open_map` 3, `colon_open_map_implicit` 3) hand the alternative on through the new step premise `h_alt_step`, which
-- their one caller each supplies as `PackAlt.step_value …`; the roots stand.
-- 2026-10-21 (item 323): `sites` 140 → 136, `leaf` 50 → 46 — the key-pack lemmas' four
-- `h_dframesV` catch arms step through `PackAlt.step_content` as their `h_nodeFV` neighbours did at item 315; the roots stand.
-- 2026-10-21 (item 324): `sites` 136 → 129 — the flow lane's register-fact payments
-- (`accum_flow_open_depth0`'s `noPending`, `...` and `---` arms hand their parks' dead register to the flow opener) and its
-- same-state identities (`pendingBlock`/`pendingMapValue` arms, `flowKeyRoute_of_root`'s have) and `resumectx_of_landing`'s
-- `PackAlt.step_preprocess` (the one transport the family lacked; `stubs` 7 → 8 is its wrapper); roots and leaves as read.
-- 2026-10-22 (item 336): `sites` 129 → 119, `decline` 129 → 119, `leaf` 42 → 32 — item 332's ten
--   `Or.inr trivial` kind-refutation leaves on the family are gone (the residue moves the same way,
--   111/110/32 → 101/100/22); `uncond` and `stubs` unchanged.
-- 2026-10-22 (item 340): 119 → 89 / 101 → 71 — `content_dispatch_routed` (23 packs), `entryKeyPack_of_dispatch` and
-- `entryPropsKeyPack_of_dispatch` (16) relay a caller-paid `h_alt` instead of declining, and three park arms pay it
-- from `h_noek`; the declarations the flip breaks drop 23 → 21 (the two producers are paid on the flip tree).
-- 2026-10-24 (item 356): sites 89 → 91, decls 21 → 20, decline 89 → 87, relay 0 → 2, leaf 26 → 45, uncond 63 → 42 —
-- first complete reading since #83 (same instrument repair as `expectedPackResidue` above); the two relays are
-- item 355's domained twins riding `MarkedColsIn.step_content` through the content step.
def expectedPackFlip : String :=
  -- 2026-10-25 (item 357, on the #102 base): the two `h_closeFV108.imp (fun ⟨nv, ks, h_le, _, fV⟩ => …)` arms of
  -- `accum_block_pending` (#99) lose their expected type under the flip — a round-3 cascade the instrument stops on;
  -- the base alone reads the same two, so `decline` is read whole.
  -- 2026-10-25 (item 358): decline 87 → 92, sites 95 → 94, relay 2 → 0, rounds 3 → 2: the three K1 arms (+3, as
  -- above) and the two `Or.inr (PackAlt.ofRefused …)` sites of #99 in `accum_block_pending`, which a producer pays
  -- from a real refused fact — nothing is left of that once the alternative is `False`, so the census now stubs them
  -- as declines (+2) instead of wrapping them as relays and cascading on its own wrap; the two former relays were
  -- those same sites.
  -- 2026-10-25 (item 359): sites 94 → 93, decls 21 → 20, decline 92 → 91, uncond 49 → 48: `accum_block_on_noPending`'s
  -- last `Or.inr trivial` (the `pendingBlock` constructor's value-park face at the `-` root arm) pays from `h_noek`,
  -- so the lemma leaves the roster.
  -- 2026-10-25 (item 362): leaf 51 → 55, uncond 40 → 36 (sites/decline unchanged): the four flow CLOSE faces
  -- (`accum_step_flow`'s `h_vpack`/`h_framesV` after `]`/`}`) pay `PackAlt.ofRefused` under `h_markedF.elim`
  -- from the carried marked domain; `ELIM_LEAF` widened to a bridge application.
  -- 2026-10-26 (item 365): sites 93 → 95, decls 20 → 19, decline 91 → 93, leaf 56 → 69, uncond 35 → 24: the eleven
  -- content producers' `h_alt := trivial` pay `PackAlt.ofRefused` under `h_refused.elim` (`ELIM_ARG`, the argument
  -- shape); `content_dispatch_after_close`'s relay becomes a premise stepped at its three callers (−1 +3 sites, the
  -- lemma leaves the roster).
  "sites=95 decls=19 rounds=2 decline=93 relay=0 leaf=69 uncond=24 stubs=8"

/-- **The RESIDUE** (item 312): the same census with `PackAlt sc := ExplicitValueRefused sc` — the
    predicate the family will carry — in place of `False`.  A bare `trivial` still fails (an unpaid
    decline); a relay between two park states (`Or.inr h` with `h : PackAlt sc` where `PackAlt s'` is
    owed, `.imp f id` across a step) fails too, and `False` could not see it.  `relayState` is the
    count of those transports, `decline` the unpaid sites; a lane pays the first with a preservation
    lemma and the second with `PackAlt.ofRefused`, and this line is what each lane drives down.
    `PackAltG g` stays `True` in this mode (the frame's carrier is lane (d)'s), so `stubs=1` is
    `PackAlt.ofGateClose` alone.  Read from the script's side, as `expectedPackFlip` is. -/
-- 2026-10-21 (item 313): `relayState` 20 → 3 — the content lane's transports pay through `PackAlt.step_content`
-- (`promised=2`: it and `ofRefused`), four of them surfacing only as the ones before them in the same application were
-- paid (an application reports its first failing argument); the ones left are the `-`/`:` dispatch's (lane (e),
-- `accum_block_on_closeThenBlock`) and the flow open's (`compact_open_map`); `decline` stands at 245, no root is paid yet.
-- 2026-10-21 (item 314): `decline` 245 → 184 (`leaf` 151 → 90), `relayState` 3 → 3, `promised` 2 → 3 — the
-- content lane's leaves are paid; what stands are its roots (the resumed sequence levels, the fresh parks of
-- `content_dispatch_routed`), the key-pack lemmas' arms (no step in scope) and the other dispatches' sites.
-- 2026-10-21 (item 315): `decline` 184 → 178 (`leaf` 90 → 84) — the key-pack lemmas' six arms; what stands in
-- the content lane is its roots (fresh parks after a landing, resumed sequence levels, the frames without the landing's
-- width), none with a register fact in scope yet.
-- 2026-10-21 (item 318): `decline` 178 → 177 (`leaf` 84 → 83), `promised` 3 → 5 — the one paid dash leaf, and the two
-- block-lane transports' promises (`ExplicitValueRefused.step_blockEntry`, `.step_value`) substituted and elaborating;
-- `relayState` stands at 3 (`accum_block_on_closeThenBlock`'s `h_resKslot` ×2, `compact_open_map`'s `h_expl105`), item 319's.
-- 2026-10-21 (item 319): `decline` 177 → 144 (`leaf` 83 → 50), `relayState` 3 → 2, `rounds` 2 → 3 — the block lane's
-- thirty-three transports and identities and its two `h_resKslot` relays are paid; the third round surfaced one relay the
-- paid ones had hidden (`accum_block_on_closeThenBlock`'s `h_seqFramesV`, an application reports its first failing argument),
-- which stands beside `compact_open_map`'s `h_expl105`.  What declines in the block lane now (39 rows) is measured by kind in
-- item 319's entry: twelve side-condition declines on resume facts, three catch-alls, five fresh fields, fourteen caller-side
-- premises of `accum_block_pending`, and `accum_block_on_noPending`'s five roots.
-- 2026-10-21 (item 320): `decline` 144 → 136, `relayState` 2 → 1 — the eight marker-arm premises paid from the new field,
-- `accum_block_on_closeThenBlock`'s `h_seqFramesV` relayed through `PackAlt.step_blockEntry`, and two catch-alls split into
-- their inner-alternative arm; what declines in the block lane now is item 319's list less these (item 320's entry).
-- 2026-10-21 (item 321): `decline` 136 → 127 — the same nine sites; `relayState` stands at 1 (`compact_open_map`'s
-- `h_expl105`, whose `?` half has no step).
-- 2026-10-21 (item 322): `decline` 127 → 121 — the same six leaves; `relayState` stands at 1.
-- 2026-10-21 (item 323): `decline` 121 → 117 — the same four arms; `relayState` stands at 1.
-- 2026-10-21 (item 324): `decline` 117 → 110 — the same seven sites; `relayState` 1 (the resume-context arm read
-- RELAY-STATE as an identity and is a transport now); `promised` 5 → 6 for `PackAlt.step_preprocess`.
-- 2026-10-23 (item 344): `decline` 70 → 66 — four block-park relays paid from the park's faces (`h_valFV` at the
-- `on_pendingBlock` caller, `h_mapFV` ×2 and `h_vpack` behind a props park); `relayState` stands at 1.
-- 2026-10-23 (item 345): `decline` 66 → 61 — five content-park relays (two twins off `h_closeFV_old`/`h_closeFV`,
-- three `h_kslotUp` packs off the decorated dispatch's single slot); `relayState` stands at 1.
-- 2026-10-24 (item 356): sites 62 → 72, decls 19 → 18, decline 61 → 68, relayState 1 → 4, leaf 16 → 35,
-- uncond 45 → 33 — the first complete reading since #83 (the instrument dropped the tail of a same-line
-- relay edit and stopped on the cascade): item 355's visible declines on the five domained faces and the
-- block-step-fed twins, items 349–352's relays, #83's `dispatchContent_tag_tokens` site.
def expectedPackResidue : String :=
  -- 2026-10-25 (item 357, on the #102 base): same two #99 arms as `expectedPackFlip`; `decline` 68 unchanged.
  -- 2026-10-25 (item 358): decline 68 → 71, sites 74 → 75 — the three paid K1 arms each decline in TWO named
  -- sub-sites (cover `inr`, `¬h_pay`) where they declined in one; `cascade`/`unhandled` gone: the census now reads
  -- the pattern of an already-probed `.imp … (fun h => alt_probe h)` relay as settled (rounds 3 → 2).
  -- 2026-10-25 (item 359): sites 75 → 74, decls 19 → 18, decline 71 → 70, uncond 38 → 37: the same `noPending` face,
  -- paid by `PackAlt.ofRefused (h_noek …)` (K7's one unconditional site); the six `colon_open_map_explicit`/
  -- `compact_open_map` K7 faces stay declined — their payer `scanValue_refused_of_outer` is proved, its five-conjunct
  -- carrier is not threaded (item 360).
  -- 2026-10-25 (item 362): leaf 41 → 45, uncond 29 → 25 — the same four CLOSE faces, read as `nested-?` declines.
  -- 2026-10-26 (item 365): sites 74 → 76, decls 18 → 17, decline 70 → 72, leaf 46 → 59, uncond 24 → 13 — the same
  -- eleven sites and the three stepped `content_dispatch_after_close` arguments, read as `nested-?` leaves (K8c-b).
  -- 2026-10-30 (item 405): decline 72 → 82 as read on this tree (`--alt refused`: sites 86, decls 18, leaf 66, uncond 16) — the `?`-park chain ladder PAID with nine declines (ruling "405 a"); items 403/404 quoted decline=73 off the same script (the pinned 72 was one reading behind).
  -- 2026-10-30 (item 405, Rule 8 fix): decline 82 → 84, sites 86 → 88, leaf 66 → 68 — the two head consumers of the `?`-park
  -- chain split on the projection `markedCols sc` and decline at the markless list.
  -- 2026-11-03 (item 423 chore): sites 88 → 74, decls 18 → 15, decline 84 → 70, leaf 68 → 58, uncond 16 → 12 — items 415–418
  -- paid 14 declines (statement-shaped, kslotE, colon bridge, held chains) while the census was a Python reading, not a gate;
  -- re-pinned to `lake run pack-census -- residue` on the merged #207 tree (53a36ba0).
  "sites=74 decls=15 rounds=2 decline=70 relayTrue=0 relayState=4 leaf=58 uncond=12 stubs=1 promised=6"

/-- Item 431 ((α-close), 2026-11-04): the pack lane's recorded residue — the three pack producers'
`PackAlt` writes, counted off the source by `lake run pack-census -- births` (no flip): `h_alt` births
(`… h_dispatch h_alt)`) `+` relays of a frames premise's `PackAlt` arm.  Items 427–430 read the births
to the bottom (refused / guard-else / frame / fresh-document / mid-line classes in DOCS 431); a move
here is a producer paid or born, and is an item's to record.  Item 500 (2026-11-14): 9+5 → 8+5 at both
entry producers — the nested branch's dead `if hlt : n < w` split (its `else` birth unreachable under
`hnw : n + 1 ≤ w`) deleted; the dedent / root / compact births stand, named by class in DOCS 500.
Item 512 (2026-11-15): 8+5 → 7+2 at both entry producers, a READING move, not a producer paid or
born — the value-line lane's every-mark `h_nodeFV` / `h_dframesV` turned three `match … | Or.inr h_alt
=> Or.inr (PackAlt.step_blockEntry …)` relays into `.elim … (fun h_alt => Or.inr (…))` lambdas the
`+` pattern does not read, and the `h_dframesV` write that declined both ways (`| ⟨_, _, _⟩ => Or.inr
(PackAlt.step_content …)` beside its `else`) collapsed to the one decline it took; the same PackAlt
obligations sit at the same sites (DOCS 512 lists them as the next flip). -/
def expectedPackBirths : String :=
  "entryKeyPack_of_dispatch=7+2 entryPropsKeyPack_of_dispatch=7+2 content_dispatch_routed=25+0"

/-- Item 540: `content_dispatch_routed`'s refused-landing payments (`Classical.byCases` on
`ExplicitValueRefused s_prep`, the `Or.inl` branch), counted by `lake run check-pack-births` beside
the births: the births count reads the same whether the decline is guarded or not. -/
def expectedPackRefusedPays : String :=
  "content_dispatch_routed=2"

/-! **The 32 roots (29 since item 307), by what the register does there** — a READING of each site
(the compiler prices it when the construction is attempted, §1):

| the register at the site | roots | where |
|---|---|---|
| provably DEAD — no `?` frame is open | ~~20~~ 12 | `accum_block_on_noPending` ×2 (`h_noek`); `accum_flow_open_depth0`'s `noPending` arm ×1 (`h_noek`); ~~the `pendingDocEnd`/`pendingDocStart` arms of `accum_block_pending` ×3 and `accum_flow_open_depth0`'s `pendingDocStart` arms ×2 (a marker scan writes `explicitKeyLine := none`)~~ **item 308: the markers do NOT write the register** (the writers are `scanKey`, `scanValue`, the flow brackets and `scanFlowEntry`; probe `726`: a `?` frame crosses `---`/`...` with its register live, and the references accept the same inputs) — those 4 marker roots are LIVE and pay by the marker's unwind (`currentIndent = -1`), the `pendingProps` arm ×1 of `accum_block_pending` and the two constructions inside `accum_flow_open_depth0`'s `main` relay the enclosing pack; `FlowBaseRoutes.ofValue` ×1 (a flow open saves the register to `explicitKeyStack` and writes `none`); `content_dispatch_routed` ×6 (bare-document content under a `noPending` park); `colon_open_map_explicit` ×2 (the frame's own `:` fired — `scanValue`'s `explicitValue` branch writes `none`); `pendingFlow`'s arm ×1 (12.4 deletes it) |
| a different FACE — this `∨ True` is not "pack unknown" | 9 | `colon_open_map`/`_implicit`/`_props` ×3 and `compact_open_map` ×1 are `pendingMapValue.h_expl`, the entry's own `?` slot, which an implicit entry does not have — its alternative is the stamp, passed beside it as `h_stamp`; `accum_content_pending` ×3 are `h_kslotUp`, the frame ABOVE — never class A's, since a nested `?` overwrites the register (the rows below); `accum_content_on_pendingMapValue_indented` ×1 is `h_kslotE` and the node-domain faces; `accum_content_pending` ×1 is `h_vslot51.imp … (fun _ => trivial)`, a relay of the `?` park's slot |
| ~~LIVE, the pack available upstream, NOT threaded~~ — the γ roots, THREADED at item 307 (`h_vpack` is the closed park's stack closed at the landing, `h_mapFV` the stack itself, and `closeThenBlock`'s landed-`-` arm resumes it) | ~~3~~ 0 | `accum_block_on_pendingBlock`'s dedent `-`, `accum_block_on_pendingBlockContent`'s `k ≠ n` `-`, `accum_block_on_pendingContent`'s non-`:` indicator: each calls `accum_block_on_closeThenBlock` with `h_vpack := Or.inr trivial` AND `h_vslot := Or.inr trivial`, and the landed-`-` arm pays the new park's `h_kslot` from `h_vslot` ALONE (item 188's `slotLandedSeq`) — `h_vpack` is the `:` arm's.  So a `-` that lands on the frame's key sequence from any park that is not the `?` park itself hands the next entry no pack, and the class-A `:` after it is this escape |

**The runtime, by KEY SHAPE.**  §6 pinned the register's family and §7 the
sequence family item 188 paid; the three sites take ANY park inside a frame, so
the second instrument walks every shape a `?` frame's key can end in and records
at every class-A `:` the last real token before it — the runtime proxy for which
`accum_block_on_*` lemma consumes the `:` (which ARM it takes is not a runtime
question; the readings above are the proof's).  `scratchpad/l4yaml-row12-steps/`
`581-classA-shapes.py` (102 inputs, 95 accepted) and `582-classA-gamma.py` (38
inputs, 31 accepted).  Every accepted class-A `:` lands after a `scalar`, a
`flow*End`, an `anchor`/`tag`, an `alias`, a `blockEntry`, the `?` itself or a
`value` — `pendingContent`/`pendingBlockContent`, `pendingProps`, `pendingBlock`,
`pendingMapValue` — and each of those parks is paid from the `?` slot by item 188's
chain EXCEPT where a `-` reached it through `closeThenBlock`.  That family — the
γ roots' — is accepted in every variant tried, and it is the escape's domain: -/

#guard pins "?\n-\n  -\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL : -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  - a\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL :a -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  - a\n  - b\n- c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL :a =VAL :b -SEQ =VAL :c -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- - a\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL :a -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  k: v\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :k =VAL :v -MAP =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- a:\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :a =VAL : -MAP =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- a: 1\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :a =VAL :1 -MAP =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- ? a\n  : b\n- c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :a =VAL :b -MAP =VAL :c -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- [a]\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ [] =VAL :a -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- |\n  x\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL |x\\n =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- &p\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL &p : =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- a\n-\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL :a =VAL : -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  -\n  -\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL : =VAL : -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "- ?\n  -\n    - a\n  - b\n  : w\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP +SEQ +SEQ =VAL :a -SEQ =VAL :b -SEQ =VAL :w -MAP -SEQ -DOC -STR")
-- …class A at the frame's own column (`(explicitKeyLine, explicitKeyCol, col)`):
#guard classAReg "?\n-\n  - a\n- b\n: w\n" == some (some 0, 0, 0)
#guard classAReg "?\n- a: 1\n- b\n: w\n" == some (some 0, 0, 0)
#guard classAReg "- ?\n  -\n    - a\n  - b\n  : w\n" == some (some 0, 2, 2)

/-! **Controls**: the same nesting WITHOUT a dedent before the frame's `:` is
item 188's chain (the inner park's `h_kslot` is the outer's, consed), and a `-`
landing after a CONTENT park — the third γ root's `-` case — is refused by the
scanner (`invalidBareDocument`), while its `?` case opens a NEW frame whose own
slot `question_open_map` pays: -/

#guard pins "?\n-\n  - a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL :a -SEQ -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  k: v\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :k =VAL :v -MAP -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  a\n- b\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 2 0", "ERR L4YAML.ScanError.invalidBareDocument 2 0")
#guard pins "? a\n- b\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 0", "ERR L4YAML.ScanError.invalidBareDocument 1 0")
#guard pins "?\n  [a]\n- b\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 2 0", "ERR L4YAML.ScanError.invalidBareDocument 2 0")
#guard pins "? [a]\n- b\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 0", "ERR L4YAML.ScanError.invalidBareDocument 1 0")
#guard pins "?\n  a\n? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a =VAL : =VAL :b =VAL :w -MAP -DOC -STR")
#guard pins "? a\n? b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :a =VAL : =VAL :b =VAL :w -MAP -DOC -STR")

/-! **Boundaries the scanner draws**: a keyless compact entry inside the frame
is refused (`misindentedExplicitValue` — §8's rule that a `:` strictly inside
the frame is refused), a nested `?` owns the register so the OUTER `:` is not
class A at all (`_stamp_offcol`'s lane, §8–§10), and the four shapes at the
frame's own column that §6 reads the register of are REFUSED at that `:` — §6's
`?⏎a⏎: w` row reads a register the scanner then refuses, so the register family
and the accepted family are not one set, and the escape's domain is the
accepted one: -/

-- item 826: the three are accepted, the `:` behind the `-` on the empty key
#guard pins "?\n- : v\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL : =VAL :v -MAP -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- :\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL : =VAL : -MAP -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- : v\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL : =VAL :v -MAP =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- ? x\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :x =VAL : -MAP -SEQ =VAL :w -MAP -DOC -STR")
-- Item 335: the outer `?` survives the inner one's entry — the `:` at column 0
-- reads the OUTER key's register off the pending-key stack (was `none`).
#guard classAReg "?\n  ? a\n: w\n" == some (some 0, 0, 0)
#guard classAReg "?\n  ?\n    ? -\n: w\n" == some (some 0, 0, 0)
#guard classAReg "?\n  ? a\n  : b\n: w\n" == some (some 1, 2, 2)
#guard pins "?\na\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 0", "ERR L4YAML.ScanError.invalidBareDocument 1 0")
#guard pins "?\n\"a\"\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 0", "ERR L4YAML.ScanError.invalidBareDocument 1 0")
#guard pins "?\n[a]\n: w\n" == ("scan-refused L4YAML.ScanError.underIndentedFlowContent 1 0", "ERR L4YAML.ScanError.underIndentedFlowContent 1 0")
#guard pins "?\n&x a\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 1 0", "ERR L4YAML.ScanError.invalidBareDocument 1 0")

/-! **Read PAID by the chain, pinned ACCEPTED here**: a props-only node as a
value inside the key's mapping, and a props-only entry in the key's sequence —
`pendingProps.h_kslot` is `explFrameValueLine h_expl h_kslot` at the indented
map-value arm and the entry park's own pack at the entry arm, both relays of
item 189's `slotLandedMap`/item 188's `slotLandedSeq`.  These rows are the
inputs; whether the chain pays them is the proof's, and the next item's flip
decides it. -/

#guard pins "?\n  k: &p\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k =VAL &p : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  k: !!str\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k =VAL <tag:yaml.org,2002:str> : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n  k: &p\n  m: 1\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k =VAL &p : =VAL :m =VAL :1 -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n- k: &p\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :k =VAL &p : -MAP -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n  k:\n    &p\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +MAP =VAL :k =VAL &p : -MAP =VAL :w -MAP -DOC -STR")
#guard pins "?\n- &p\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL &p : -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- &p a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL &p :a -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- &p\n  a\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL &p :a -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- !!str\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ =VAL <tag:yaml.org,2002:str> : -SEQ =VAL :w -MAP -DOC -STR")

/-! **The consumer side is already in hand.**  All three applications pass
`_h_park` as `fun h => h_src (Or.inl (ekl_disp_none_of_park_none h_preprocess h))`
— so once the pack's alternative carries `sc.explicitKeyLine = none` instead of
`True`, the `inr` branch at each site is that term, and the wrapper goes.  The
price of that narrowing is the census above: 20 register-dead proofs, 9 faces
re-read, 70 transports (one lemma per dispatch kind — content, `-`, implicit
`:`, props run, flow open/close, marker), and the 3 γ payments, whose carrier
is `h_seqF`'s value-line twin (`SeqEntryTail` at the `ExplValueLine` bottom,
as `h_closeF`/`h_closeFV`): consumer and producer terms typechecked at
`scratchpad/l4yaml-row12-steps/583-consumer-probe.lean`. -/


/-! ## §31  The carrier's SHAPE — a landing two levels out, and a mapping level
between the sequence levels (item 302)

§30 named the three γ roots' carrier as `h_seqF`'s value-line twin and item 301
priced it at "one item, item 198's shape".  Item 167 §4 carried `h_seqF` as ONE
width — "`- - - a⏎- b` names its INNERMOST enclosing collection, so a landing
two levels out punts to the document reading … A stack would be `ResumeFrames`
with `SCompactSeqTail` in place of `SCompactMapTail`; nothing in the corpus asks
for it" — and the stream twin can afford that because the stream has the
document reading to fall back on.  The frame's value line has no fallback: a
class-A `:` after a landing two levels out is this escape or it is paid.  So
the question item 301 did not ask is whether such landings are ACCEPTED inside a
frame, and they are — two levels out, three levels deep, and with a MAPPING
level between the sequence levels (`?⏎- k:⏎    - a⏎- b⏎: w`, item 168's shape,
76 of item 167's corpus): -/

#guard pins "?\n-\n  -\n    - a\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ +SEQ =VAL :a -SEQ -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  -\n    - a\n  - b\n- c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ +SEQ =VAL :a -SEQ =VAL :b -SEQ =VAL :c -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- - - a\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ +SEQ =VAL :a -SEQ -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  -\n    -\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ +SEQ =VAL : -SEQ -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  -\n    - a\n  -\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ +SEQ =VAL :a -SEQ =VAL : -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- - a\n  - b\n- c\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ =VAL :a =VAL :b -SEQ =VAL :c -SEQ =VAL :w -MAP -DOC -STR")
-- …with a mapping level between the sequence levels:
#guard pins "?\n-\n  - k:\n      - a\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ +MAP =VAL :k +SEQ =VAL :a -SEQ -MAP -SEQ =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- k:\n    - a\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :k +SEQ =VAL :a -SEQ -MAP =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  k:\n    - a\n- b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +MAP =VAL :k +SEQ =VAL :a -SEQ -MAP =VAL :b -SEQ =VAL :w -MAP -DOC -STR")
-- …all class A at the frame's own column:
#guard classAReg "?\n-\n  -\n    - a\n- b\n: w\n" == some (some 0, 0, 0)
#guard classAReg "?\n- - - a\n- b\n: w\n" == some (some 0, 0, 0)
#guard classAReg "?\n- k:\n    - a\n- b\n: w\n" == some (some 0, 0, 0)

/-! A dedent that lands on an INNER level and then reaches the frame's `:` is the
same stack read one level higher, and the frame itself may be nested: -/

#guard pins "?\n-\n  -\n    - a\n  - b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ +SEQ =VAL :a -SEQ =VAL :b -SEQ -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n- - - a\n  - b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ +SEQ =VAL :a -SEQ =VAL :b -SEQ -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "?\n-\n  - k:\n      - a\n  - b\n: w\n" == ("scan-accepted", "+STR +DOC +MAP +SEQ +SEQ +MAP =VAL :k +SEQ =VAL :a -SEQ -MAP =VAL :b -SEQ -SEQ =VAL :w -MAP -DOC -STR")
#guard pins "- ?\n  -\n    -\n      - a\n  - b\n  : w\n" == ("scan-accepted", "+STR +DOC +SEQ +MAP +SEQ +SEQ +SEQ =VAL :a -SEQ -SEQ =VAL :b -SEQ =VAL :w -MAP -SEQ -DOC -STR")
#guard pins "k:\n  ?\n  -\n    - a\n  - b\n  : w\n" == ("scan-accepted", "+STR +DOC +MAP =VAL :k +MAP +SEQ +SEQ =VAL :a -SEQ =VAL :b -SEQ =VAL :w -MAP -MAP -DOC -STR")

/-! The one refusal in the family is the scanner's — a `-` at the map VALUE's
indentation after that value's own sequence closed: -/

#guard pins "?\n- k:\n    - a\n  - b\n: w\n" == ("scan-refused L4YAML.ScanError.invalidBareDocument 3 2", "ERR L4YAML.ScanError.invalidBareDocument 3 2")

/-! **So the twin is a STACK over mixed levels, not one width**: `ResumeFrames`
with a sequence level beside the mapping one, at the `ExplValueLine` bottom —
`KeyFrames` in `scratchpad/l4yaml-row12-steps/591-keyframes-probe.lean`, where
the inductive, `close`, the embedding of every mapping-lane stack
(`ofResumeFrames`), a kind-aware `resumeAt` (the level at the landing's width
hands back a mapping tail OR a sequence tail), the dedent's spend at
`closeThenBlock`'s landed-`-` arm (pop to `k`, cons the new entry, close for the
new park's `h_kslot` and keep the popped stack as its own), the nested-`-` payer
(the outer entry's sequence level pushed on the outer park's stack over the
same `compactSeq`/`nestedBlockSeq` crossing the outer `h_kslot` payment
writes) and the bottom (item 188's park: its own `h_kslot`) all typecheck.
Item 301's 12.3.4.1 row is restated accordingly; the price is items 149–155's
shape on the sequence lane (`resumeAt` has 35 spenders today, `ResumeFrames` 200
mentions in `StreamAccum` and 84 in this file), not item 198's. -/


end L4YAML.Tests.Guards.BlockDeferralClasses

end Blanket
