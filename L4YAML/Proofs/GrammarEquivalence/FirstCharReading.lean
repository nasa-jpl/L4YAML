module
public import L4YAML.Proofs.GrammarEquivalence.QuotedSites

@[expose] public section

/-!
# The cursor's reading at a landing, STATED once over an indicator table (item 916)

Where the preprocess of a state of a member's scan with `Owed` lands on a character, the grammar reads the production
that character opens, from the landing.  One statement, `FirstRead`, over a table of rows; a row is a guard on the
preprocessed state and the character and a reading of the landing.  Every index is the input, a state of the scan, a
projection of it, or a surface position: none over the scan's history.  OPEN: nothing here is proved, no lemma takes
`FirstRead` as a premise yet.  Capstone 7.7, the `scans` leaves behind the cursor of `Owed`; no leaf is paid.

Item 913's `QuoteReading` is `FirstRead quotes`: the two rows whose guard is the quote and whose reading leaves the state
unused.  Three rows need more than the character: `|` and `>` read with no flow collection open (a block scalar's text
can be read inside one, so the bare reading refutes nothing there), and `plain` is guarded by the scanner's route to the
content dispatch (`---`, `- `, `? `, `: ` and `%` land on characters a plain scalar may start with).
-/

namespace L4YAML.Tests.Guards.FirstCharReading
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.CouplingBridge
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf)
open L4YAML.Tests.Guards.OwedStatement (Owed)

/-- One row of the table: where it applies (the preprocessed state and the character it peeks) and what the grammar
reads from the landing. -/
structure Row where
  guard : ScannerState → Char → Prop
  reads : ScannerState → SurfPos → Prop

/-- **The first-character reading over a table: OPEN.**  At a state of a member's scan with `Owed`, every row of the
table whose guard holds at the preprocessed state reads its production from the landing. -/
def FirstRead (T : List Row) : Prop := ∀ (i : String) (s p : ScannerState) (c : Char) (q : SurfPos),
  (∃ ev, TraceOf i ev) → ScanPrefix i s → Owed i s → scanNextToken_preprocess s = .ok (some (p, c)) →
  ScannerSurfCorr p q → ∀ r ∈ T, r.guard p c → r.reads p q

/-- A context inside a flow collection. -/
def flowK : YamlContext → Bool
  | .flowIn | .flowKey => true
  | _ => false

/-- The characters the content dispatch reads before it tries a plain scalar. -/
def contentIndicators : List Char := ['&', '*', '!', '|', '>', '"', '\'']

def dq : Row := ⟨fun _ c => c = '"', fun _ q => ∃ n k y, SCDoubleQuoted n k q y⟩
def sq : Row := ⟨fun _ c => c = '\'', fun _ q => ∃ n k y, SCSingleQuoted n k q y⟩
def anchor : Row := ⟨fun _ c => c = '&', fun _ q => ∃ y, SCNsAnchorProperty q y⟩
def tag : Row := ⟨fun _ c => c = '!', fun _ q => ∃ y, SCNsTagProperty q y⟩
def alias : Row := ⟨fun _ c => c = '*', fun _ q => ∃ y, SCNsAliasNode q y⟩
def literal : Row := ⟨fun _ c => c = '|', fun p q => p.inFlow = false ∧ ∃ n y, SCLLiteral n q y⟩
def folded : Row := ⟨fun _ c => c = '>', fun p q => p.inFlow = false ∧ ∃ n y, SCLFolded n q y⟩
def seq : Row := ⟨fun _ c => c = '[', fun _ q => ∃ n k y ev, TFlowSequence n k q y ev⟩
def map : Row := ⟨fun _ c => c = '{', fun _ q => ∃ n k y ev, TFlowMapping n k q y ev⟩
/-- A plain scalar where the step reaches the content dispatch at none of its seven indicators, in a context of the
state's side of flow. -/
def plain : Row :=
  ⟨fun p c => scanNextToken_dispatchStructural p c = .ok none ∧
      scanNextToken_dispatchFlowIndicators (adOf p) c = .ok none ∧
      scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none ∧ c ∉ contentIndicators,
    fun p q => ∃ n k y, flowK k = p.inFlow ∧ SNsPlain n k q y⟩

/-- Item 913's table. -/
def quotes : List Row := [dq, sq]

/-- The indicator table. -/
def table : List Row := [dq, sq, anchor, tag, alias, literal, folded, seq, map, plain]

/-- Where a property or an alias ends: the end of the input, white space, a break, or a flow indicator inside flow. -/
def Ends (p : ScannerState) (y : SurfPos) : Prop :=
  match y.chars with
  | [] => True
  | d :: _ => d ∈ [' ', '\t', '\n', '\r'] ∨ (p.inFlow = true ∧ d ∈ [',', ']', '}'])

/-- The extent rows: the reading ends where a token of the scanner can.  `tag` is true without `Owed` (a lone `!` is a
tag) and refutes no site; `tagEnd` is the reading a tag's site needs. -/
def anchorEnd : Row := ⟨fun _ c => c = '&', fun p q => ∃ y, SCNsAnchorProperty q y ∧ Ends p y⟩
def tagEnd : Row := ⟨fun _ c => c = '!', fun p q => ∃ y, SCNsTagProperty q y ∧ Ends p y⟩
def aliasEnd : Row := ⟨fun _ c => c = '*', fun p q => ∃ y, SCNsAliasNode q y ∧ Ends p y⟩

/-- **The tag's extent reading: OPEN.** -/
def TagExtent : Prop := FirstRead [tagEnd]

/-- The three extent rows. -/
def extents : List Row := [anchorEnd, tagEnd, aliasEnd]

/-- `FirstRead quotes` by its text is item 913's `QuoteReading`, word for word. -/
example : FirstRead quotes ↔ QuotedSites.QuoteReading := by
  simp [FirstRead, quotes, dq, sq, QuotedSites.QuoteReading]

end L4YAML.Tests.Guards.FirstCharReading
