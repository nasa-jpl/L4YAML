module

public import Tests.AdversarialInstantiation.TraceSidePrice
public meta import Tests.AdversarialInstantiation.TraceSidePrice

/-!
# Item 960 — `closeKeyRest`'s three facts: `CloseLine` proved, `SavedOff` and `UnsavedOff` priced

Rows first: every base close of a flow collection, by the line of its open's landing and its own
(`P957.CloseLine`'s last conjunct), on closes behind a line feed, a carriage return and both, at
depths one to four, nested and across lines.  A search over this population; the lemma below is the
proof.  Nothing here is a payer: `TraceSidesCensus` reads none of it.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P960
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- A flow collection at depth `d` whose brackets stand apart by `br`. -/
def nest (br : String) : Nat → String
  | 0 => "a"
  | d + 1 => "[" ++ br ++ nest br d ++ br ++ "]"

/-- Flow keys closed on their open's line and on a later one, by break and by depth. -/
def flows : List String :=
  (["", " ", "\n ", "\r ", "\r\n ", "\n\n ", " # c\n ", "\n\t"].flatMap fun br =>
    [1, 2, 3, 4].map (nest br)) ++
  ["[a,\n b]", "{a: b,\n c: d}", "[[a],\n [b]]", "[{a: [b,\n c]}]", "[a\r\n ,b]", "{a:\r b}",
   "[\"a\n b\"]", "['a\r\n b']", "[[a]\n ]", "{a: [b\n ]\n }", "[[[a]\n ]\n ]", "[]", "{}", "[\n]"]

/-- Where a flow key lands. -/
def heads : List String :=
  ["", "- ", "a: ", "? ", "--- ", "&x ", "a: &x ", "- &x !t ", "a:\n  ", "-\n", "- - ", "\t", "a: b\n",
   "- &x b: &y\n  !u ", "a:\r\n  ", "- a\r- "]

def tails : List String := [": b", "", ":\n  b", "\n: b", " : b", ":\r\n  b"]

def pop : List String :=
  heads.flatMap fun h => flows.flatMap fun f => tails.map fun t => h ++ f ++ t

/-- Flow keys behind an open that saved no key off a value's line (`UnsavedOff`'s rows). -/
def unsaved : List String :=
  ["a:\n  - &x !t b: &y\n  !u ", "a:\n  - &x\n    !t b: &y\n  !u ", "--- &x ", "--- &x !t ",
   "a:\r\n  - &x !t b: &y\r\n  !u ", "- - &x b: &y\n  !u "].flatMap fun h =>
    flows.flatMap fun f => tails.map fun t => h ++ f ++ t

/-- Flow keys with a document marker's text inside: in a scalar, alone on a line at column 0, behind
a break of either kind, in quotes. -/
def markers : List String :=
  ["", "--- ", "a: b\n--- ", "\t", "- ", "--- &x "].flatMap fun h =>
    ["[---]", "[a\n---\n]", "[\n--- a\n]", "[a\r\n---\r\n]", "[a\r---\r]", "{a: b\n...\n}", "[---\n]", "[a,\n ---]",
     "[a\n --- \n]", "['a\n---\nb']", "[\"\n--- \"]", "[a, --- ]", "{---: a}", "[[a\n---\n]]", "[a\n...\n--- \n]",
     "[a] # ---", "[a\n# ---\n]", "[- --]", "[a\n--- [b]\n]"].flatMap fun f => tails.map fun t => h ++ f ++ t

/-- At every base close of an owed open: the marker's line is the one read at the open's landing. -/
def docKept (r : String) : List Bool := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut od : Option Nat := none
  let mut out : List Bool := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      if s.flowLevel == 0 && t.flowLevel != 0 then od := (P205.prepS s).docStartLine
      if s.flowLevel != 0 && t.flowLevel == 0 && b then out := out ++ [t.docStartLine == od]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

/-- In accepted and in refused inputs: (closes of an owed open, those that kept the marker's line). -/
def docTally (rs : List String) : (Nat × Nat) × (Nat × Nat) :=
  rs.foldl (fun a r =>
    let l := docKept r
    let n := l.length
    let k := (l.filter id).length
    if P869.cls r == 0 then ((a.1.1 + n, a.1.2 + k), a.2) else (a.1, (a.2.1 + n, a.2.2 + k))) ((0, 0), (0, 0))

/-- `markers` by what the scan does: (accepted, refused with a close row, refused before any close). -/
def markerReach : Nat × Nat × Nat :=
  ((markers.filter (P869.cls · == 0)).length,
   (markers.filter fun r => P869.cls r != 0 && !(docKept r).isEmpty).length,
   (markers.filter fun r => P869.cls r != 0 && (docKept r).isEmpty).length)

/-- At every base close: (the open's landing line, the close's line, the open owed the key's state). -/
def closes (r : String) : List (Nat × Nat × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut b := false
  let mut ol := 0
  let mut out : List (Nat × Nat × Bool) := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    match scanNextToken s with
    | .ok (some t) =>
      if s.flowLevel == 0 && t.flowLevel != 0 then ol := (P205.prepS s).line
      if s.flowLevel != 0 && t.flowLevel == 0 then out := out ++ [(ol, t.line, b)]
      b := P287.nextFlag s b t
      s := t
    | _ => fuel := 0
  return out

/-- In accepted and in refused inputs: (base closes, those of an owed open, those of an owed open on
a later line than its landing, those of any open the landing's line is behind). -/
def tally (rs : List String) : (Nat × Nat × Nat × Nat) × (Nat × Nat × Nat × Nat) :=
  rs.foldl (fun a r =>
    let l := closes r
    if l.isEmpty then a else
    let add := fun (x : Nat × Nat × Nat × Nat) =>
      (x.1 + l.length, x.2.1 + (l.filter (·.2.2)).length,
        x.2.2.1 + (l.filter fun c => c.2.2 && c.1 < c.2.1).length,
        x.2.2.2 + (l.filter fun c => c.1 ≤ c.2.1).length)
    if P869.cls r == 0 then (add a.1, a.2) else (a.1, add a.2)) ((0, 0, 0, 0), (0, 0, 0, 0))

/-- The first `n` inputs with a close of an owed open on a later line. -/
def later (n : Nat) (rs : List String) : List String :=
  (rs.filter fun r => (closes r).any fun c => c.2.2 && c.1 < c.2.1).take n

/-- `closeKeyRest`'s asked rows only. -/
def off (rs : List String) : List (String × Nat × Nat) :=
  (P957.classHist rs).filter fun e => e.1.startsWith "closeKeyRest"

/-! ## The pins.  A search, not a proof

`tally`: in accepted and in refused inputs, (base closes, those of an owed open, those of an owed open
on a later line than its landing, those the landing's line is behind): the last equals the first on
every row, so `CloseLine`'s last conjunct has no refuter; then by break (line feed, carriage return,
both) and by depth one to four.  `off`: `closeKeyRest`'s asked rows by class; `pop` reaches `SavedOff` (a tab,
`---`) and the paid value's line; `unsaved` reaches `UnsavedOff`.  No row is a `STOP`: at each the `:`
is absent, refused, or saves its own key (the open on an earlier line than the `:`). -/

#guard (pop.length, (pop.filter (P869.cls · == 0)).length) ==
  (4416, 1007)

#guard tally pop ==
  ((1007, 256, 196, 1007), 2677, 1034, 794, 2677)

#guard ["\n ", "\r ", "\r\n "].map (fun b => tally (pop.filter fun r => (r.splitOn b).length > 1)) ==
  [((622, 156, 156, 622), 2222, 794, 694, 2222),
  ((85, 30, 30, 85), 335, 120, 120, 335),
  ((222, 36, 36, 222), 987, 329, 279, 987)]

#guard [1, 2, 3, 4].map (fun d => tally (heads.flatMap fun h => tails.map fun t => h ++ nest "\n " d ++ t)) ==
  [((17, 6, 6, 17), 67, 24, 24, 67),
  ((17, 6, 6, 17), 67, 24, 24, 67),
  ((17, 6, 6, 17), 67, 24, 24, 67),
  ((17, 6, 6, 17), 67, 24, 24, 67)]

#guard off pop ==
  [("closeKeyRest | a tab in the landing's run, key saved at the open | no `:` next", 46, 0),
  ("closeKeyRest | a tab in the landing's run, key saved at the open | the `:` refused (invalidImplicitKey)", 0, 144),
  ("closeKeyRest | a tab in the landing's run, key saved at the open | the `:` refused (tabInIndentation)", 0, 40),
  ("closeKeyRest | a tab in the landing's run, key saved at the open | the key saved at the `:`", 0, 46),
  ("closeKeyRest | on the park's line behind `---`, key saved at the open | no `:` next", 46, 0),
  ("closeKeyRest | on the park's line behind `---`, key saved at the open | the `:` refused (contentOnDocumentStartLine)",
   0,
   40),
  ("closeKeyRest | on the park's line behind `---`, key saved at the open | the `:` refused (invalidImplicitKey)",
   0,
   144),
  ("closeKeyRest | on the park's line behind `---`, key saved at the open | the key saved at the `:`", 0, 46),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | no `:` next",
   41,
   0),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | the `:` refused (invalidImplicitKey)",
   0,
   124),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | the `:` refused (nestedMappingOnLine)",
   0,
   40),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open, on a value's line | the key saved at the `:`",
   41,
   0)]

#guard (unsaved.length, tally unsaved) ==
  (1656, (92, 92, 72, 92), 700, 700, 360, 700)

#guard off unsaved ==
  [("closeKeyRest | on the park's line behind a property, key not saved at the open | no `:` next", 92, 40),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open | the `:` refused (contentOnDocumentStartLine)",
   0,
   80),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open | the `:` refused (invalidImplicitKey)",
   0,
   288),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open | the `:` refused (trailingContent)",
   0,
   160),
  ("closeKeyRest | on the park's line behind a property, key not saved at the open | the key saved at the `:`", 0, 132)]

#guard ([pop, unsaved, markers].map docTally, markers.length, markerReach) ==
  ([((256, 256), 1034, 1034), ((92, 92), 700, 700), ((40, 40), 152, 152)], 684, 75, 152, 457)

#guard ["\n ", "\r ", "\r\n "].map (fun b => docTally (pop.filter fun r => (r.splitOn b).length > 1)) ==
  [((156, 156), 794, 794), ((30, 30), 120, 120), ((36, 36), 329, 329)]

open P957

/-! ## `CloseLine`, proved in the test tree (no library line; `TraceSidesCensus` reads none of it) -/

/-- The base open is a flow-indicator dispatch off its landing. -/
lemma open_flow {sc s' p : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (p, c))) :
    scanNextToken_dispatchFlowIndicators (adOf p) c = .ok (some s') := by
  obtain ⟨p', c', hp, hk⟩ := step_kind h_ok
  obtain ⟨rfl, rfl⟩ : p' = p ∧ c' = c := by
    have h := hp.symm.trans h_pre
    simpa using h
  have hfl : p'.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel _ _ _ hp
  have hfa : (adOf p').flowLevel = sc.flowLevel := by rw [adOf_flowLevel, hfl]
  rcases hk with ⟨-, -, -, hd⟩ | hm | ⟨-, hf⟩ | ⟨-, hi⟩ | ⟨-, -, hc⟩
  · have := L4YAML.Proofs.ScannerCorrectness.scanDirective_preserves_flowLevel _ _ hd; omega
  · rcases hm with ⟨-, rfl⟩ | ⟨-, hm⟩
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentStart_preserves_flowLevel p'; omega
    · have := L4YAML.Proofs.ScannerCorrectness.scanDocumentEnd_preserves_flowLevel _ _ hm; omega
  · exact hf
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchBlockIndicators_preserves_flowLevel _ _ _ hi.2
    unfold adOf at hfa; omega
  · have := L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_flowLevel _ _ _ hc.2.2
    unfold adOf at hfa; omega

/-- The base open's result stands on no earlier line than its landing. -/
lemma open_line {input : String} {sc s' p : ScannerState} {c : Char} (path : ScanPrefix input sc)
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (p, c))) : p.line ≤ s'.line := by
  obtain ⟨a, ha⟩ := corr_of_prefix path
  obtain ⟨b, hb⟩ := corr_of_prefix (path.step h_ok)
  obtain ⟨a', hp'⟩ := L4YAML.Proofs.ScanStrictCoupling.scanNextToken_preprocess_corr sc a ha p c h_pre
  refine line_le_of_corr hp' hb
    ((scanNextToken_input ha h_ok).trans (L4YAML.Proofs.TabIndentBridge.preprocess_input h_pre).symm) ?_
  have h_hm := L4YAML.Proofs.ScannerCorrectness.preprocess_hasMore sc p c h_pre
  have := L4YAML.Proofs.ScannerCorrectness.dispatchFlowIndicators_offset_gt (adOf p) s' c
    (by unfold adOf; split <;> exact h_hm) (open_flow h_ok h0 h1 h_pre)
  have e : (adOf p).offset = p.offset := by unfold adOf; split <;> rfl
  omega

/-- `,` keeps the `---` line. -/
lemma flowEntry_doc {s s' : ScannerState} (h : scanFlowEntry s = .ok s') : s'.docStartLine = s.docStartLine := by
  unfold scanFlowEntry at h
  simp only [bind, Except.bind] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [L4YAML.Proofs.ScannerCorrectness.advance_preserves_docStartLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine]

/-- The flow-indicator dispatch keeps the `---` line. -/
lemma flowInd_doc {s s' : ScannerState} {c : Char}
    (h : scanNextToken_dispatchFlowIndicators s c = .ok (some s')) : s'.docStartLine = s.docStartLine := by
  unfold scanNextToken_dispatchFlowIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (try (simp only [Except.ok.injEq, Option.some.injEq] at h; subst h))
  all_goals first
    | rfl
    | (simp [scanFlowSequenceStart, scanFlowSequenceEnd, scanFlowMappingStart, scanFlowMappingEnd,
        L4YAML.Proofs.ScannerCorrectness.advance_preserves_docStartLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine]; done)
    | exact flowEntry_doc (by assumption)
    | simp_all

/-- A flow `?` keeps the `---` line. -/
lemma key_doc {s s' : ScannerState} (hf : s.inFlow = true) (h : scanKey s = .ok s') :
    s'.docStartLine = s.docStartLine := by
  unfold scanKey at h
  simp only [bind, Except.bind, hf, Bool.not_true, ite_eq_right Bool.false_ne_true] at h
  repeat (any_goals (split at h))
  all_goals (try contradiction)
  all_goals (simp only [Except.ok.injEq] at h; subst h)
  all_goals simp [L4YAML.Proofs.ScannerCorrectness.advance_preserves_docStartLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine]

lemma prepare_doc (s : ScannerState) : (scanValuePrepare s).docStartLine = s.docStartLine := by
  unfold scanValuePrepare
  repeat' split
  all_goals first | rfl | (simp [L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine]; done) | (simp [pushMappingIndent]; split <;> simp [L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine])

/-- `:` keeps the `---` line. -/
lemma value_doc {s s' : ScannerState} (h : scanValue s = .ok s') : s'.docStartLine = s.docStartLine := by
  have key : (((scanValuePrepare (scanValueClearKey s)).emit YamlToken.value).advance).docStartLine
      = s.docStartLine := by
    rw [L4YAML.Proofs.ScannerCorrectness.advance_preserves_docStartLine, L4YAML.Proofs.ScannerCorrectness.emit_preserves_docStartLine, prepare_doc]
    exact (L4YAML.Proofs.StreamAccum.scanValueClearKey_sameLine_reads s).2.2.2.2
  unfold scanValue at h
  simp only [bind, Except.bind] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq] at h; subst h; exact key)

/-- The block-indicator dispatch inside a flow collection keeps the `---` line. -/
lemma blockInd_doc {s s' : ScannerState} {c : Char} (hf : s.inFlow = true)
    (h : scanNextToken_dispatchBlockIndicators s c = .ok (some s')) : s'.docStartLine = s.docStartLine := by
  unfold scanNextToken_dispatchBlockIndicators at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals first
    | contradiction
    | (simp only [Except.ok.injEq, Option.some.injEq] at h
       subst h
       first
         | exact key_doc hf (by assumption)
         | exact value_doc (by assumption))
    | simp_all

/-- **A step inside a flow collection keeps the `---` line** (item 960's restatement): `docStartLine` has
one writer, `scanDocumentStart`, and no marker step succeeds there.  On the test tree: its callers are. -/
lemma flow_doc {sc s' : ScannerState} (h_ok : scanNextToken sc = .ok (some s'))
    (h1 : 1 ≤ sc.flowLevel) (h_ad : sc.allowDirectives = false) : s'.docStartLine = sc.docStartLine := by
  have hin : sc.inFlow = true :=
    L4YAML.Proofs.StreamAccum.inFlow_of_flowLevel_eq (by omega : sc.flowLevel = (sc.flowLevel - 1) + 1)
  obtain ⟨sp, c, h_pre, -, h_d⟩ := L4YAML.Proofs.FlowKeyRight.step_elim h_ok
  have hfl : sp.flowLevel = sc.flowLevel :=
    L4YAML.Proofs.EmitterScannability.preprocess_preserves_flowLevel sc sp c h_pre
  have hinp : sp.inFlow = true := by unfold ScannerState.inFlow at hin ⊢; rw [hfl]; exact hin
  have hadp : sp.allowDirectives = false := by
    rw [L4YAML.Proofs.ScannerAllowDirectives.preprocess_preserves_allowDirectives sc sp c h_pre]
    exact h_ad
  have hd := L4YAML.Proofs.StreamAccum.preprocess_preserves_docStartLine sc sp c h_pre
  rcases h_d with h_d | ⟨sa, hsa, h_d⟩
  · exact absurd h_d (L4YAML.Proofs.ScannerAllowDirectives.dispatchStructural_inFlow_no_success
      sp s' c hinp hadp)
  have h3 : sa.inFlow = true ∧ sa.docStartLine = sc.docStartLine := by
    rcases hsa with rfl | rfl
    · exact ⟨hinp, hd⟩
    · exact ⟨hinp, hd⟩
  rcases h_d with h_d | h_d | h_d
  · exact (flowInd_doc h_d).trans h3.2
  · exact (blockInd_doc h3.1 h_d).trans h3.2
  · exact (L4YAML.Proofs.ScannerCorrectness.dispatchContent_preserves_docStartLine _ _ _ h_d).trans h3.2

/-- The base open's result reads the `---` line its landing read. -/
lemma open_doc {sc s' p : ScannerState} {c : Char}
    (h_ok : scanNextToken sc = .ok (some s')) (h0 : sc.flowLevel = 0) (h1 : 1 ≤ s'.flowLevel)
    (h_pre : scanNextToken_preprocess sc = .ok (some (p, c))) : s'.docStartLine = p.docStartLine :=
  (flowInd_doc (open_flow h_ok h0 h1 h_pre)).trans (by unfold adOf; split <;> rfl)

/-- A step of the scan's path returns to no earlier line. -/
lemma step_line {input : String} {sc s' : ScannerState} (path : ScanPrefix input sc)
    (h_ok : scanNextToken sc = .ok (some s')) : sc.line ≤ s'.line := by
  obtain ⟨a, ha⟩ := corr_of_prefix path
  obtain ⟨b, hb⟩ := corr_of_prefix (path.step h_ok)
  exact line_le_of_corr ha hb (scanNextToken_input ha h_ok)
    (Nat.le_of_lt (L4YAML.Proofs.ScannerCorrectness.scanNextToken_progress sc s' h_ok))

/-- The path keeps what its open owed and that its landing is behind every later line. -/
lemma path_line {P : ScannerState → Prop} {input : String} {sc : ScannerState}
    (h : KeyOpenPathOn P input sc) (n : Nat) (hn : sc.line ≤ n)
    (d : Option Nat) (hd : sc.docStartLine = d) :
    KeyOpenPathOn (fun p => P p ∧ Owed input p ∧ p.line ≤ n ∧ p.docStartLine = d) input sc := by
  induction h with
  | opened path h_ok h0 h1 hp hr hP =>
    exact .opened path h_ok h0 h1 hp hr
      ⟨hP, ⟨_, _, path, h0, hp, hr, _, h_ok, h1⟩, Nat.le_trans (open_line path h_ok h0 h1 hp) hn,
        (open_doc h_ok h0 h1 hp).symm.trans hd⟩
  | step hprev h_ok h1 h1' ih =>
    obtain ⟨-, -, -, -, -, -, -, -, -, had, -⟩ := hprev.base
    exact (ih (Nat.le_trans (step_line hprev.base.1 h_ok) hn)
      ((flow_doc h_ok h1 had).symm.trans hd)).step h_ok h1 h1'

/-- **`CloseLine` holds** (item 960).  Proved here, on the test tree; the library gains no line. -/
lemma closeLine (input : String) : CloseLine input := by
  intro P sc s' C hk
  obtain ⟨-, -, -, -, -, -, -, -, -, had, -⟩ := hk.base
  obtain ⟨_, p, _, _, _, ⟨hP, hO, hl, hd⟩, he, hiv, hin⟩ :=
    (path_line hk s'.line (step_line C.2.2.2.1 C.1) s'.docStartLine
      (flow_doc C.1 C.2.1 had).symm).close C.1 C.2.2.1
  exact ⟨p, hO, hP, he, hiv, hin, hl, hd.symm⟩

/-! ## `SavedOff` and `UnsavedOff`, priced: each reduced to its opens with the `:` on the open's line

Route compiles, not a payment; `SavedOnLine` and `UnsavedOnLine` are OPEN. -/

/-- `RefusedOn` where the restored key and the `:` both stand on the open's landing line. -/
def RefusedOnLine (P : ScannerState → Prop) (input : String) : Prop :=
  ∀ p s' q s'', Owed input p → P p → ScanPrefix input s' → s'.flowLevel = 0 →
    s'.simpleKey = p.simpleKey → s'.implicitValueLine = p.implicitValueLine → s'.indents = p.indents →
    s'.docStartLine = p.docStartLine →
    scanNextToken_preprocess s' = .ok (some (q, ':')) → IndicatorStep q s'' ':' →
    q.simpleKey = s'.simpleKey → q.simpleKey.possible = true → q.line = p.line →
    p.simpleKey.pos.line = p.line → KeyKept q → False

/-- OPEN.  `SavedOff`'s opens with the `:` on the open's line (`--- [a]: b`, `⇥[a]: b`). -/
def SavedOnLine (input : String) : Prop :=
  RefusedOnLine (fun p => p.simpleKeyAllowed = true ∧ ¬ ValueLineOpen p ∧ ¬ SeqLevelOpen p) input

/-- OPEN.  `UnsavedOff`'s opens with the `:` on the open's line (`- &x b: &y⏎  !u [c]: d`). -/
def UnsavedOnLine (input : String) : Prop :=
  RefusedOnLine (fun p => p.simpleKeyAllowed = false ∧ p.implicitValueLine ≠ some p.line) input

/-- The key a base open stacks stands on no later line than its landing; `RefusedOn`'s `:` confirms
it on its own line, so the `:` stands on the open's line. -/
lemma refusedOn_of_line {P : ScannerState → Prop} {input : String} (h : RefusedOnLine P input) :
    RefusedOn P input := by
  intro p s' q s'' hO hP path' h0' he hiv hind hline hdoc hq hi hqk hposs h_cl h_kk
  obtain ⟨sc0, c, path0, h00, hp0, hr0⟩ := hO
  have h_kp : p.simpleKey.pos.line ≤ p.line := by
    rcases L4YAML.Proofs.StreamAccum.preprocess_some_savedKey_shape hp0 with h | h
    · rw [h.2]; exact Nat.le_refl _
    · have hb := (bundle_of_prefix path0).cf.key (by rw [← h, ← he, ← hqk]; exact hposs)
      unfold L4YAML.Proofs.ColFloor.Behind at hb
      have := preprocess_line_ge hp0
      rw [h]; omega
  have h_ql := preprocess_line_ge hq
  rw [hqk, he] at h_cl
  exact h p s' q s'' ⟨sc0, c, path0, h00, hp0, hr0⟩ hP path' h0' he hiv hind hdoc hq hi hqk hposs
    (by omega) (by omega) h_kk

lemma savedOff_of_line {input : String} (h : SavedOnLine input) : SavedOff input := refusedOn_of_line h
lemma unsavedOff_of_line {input : String} (h : UnsavedOnLine input) : UnsavedOff input := refusedOn_of_line h

/-- Route compiles, not a payment: `SideCloseKeyRest` off the two OPEN facts, `CloseLine` proved. -/
lemma sides_of_lines {input : String} (S : SavedOnLine input) (U : UnsavedOnLine input) :
    SideCloseKeyRest input :=
  sides_of_goals (closeLine input) (savedOff_of_line S) (unsavedOff_of_line U)

end Tests.AdversarialInstantiation.P960
