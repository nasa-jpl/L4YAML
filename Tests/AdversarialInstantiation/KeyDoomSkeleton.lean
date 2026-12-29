module

public import Tests.AdversarialInstantiation.KeyRestateRows
public import Tests.AdversarialInstantiation.KeyRestateScan
public meta import Tests.AdversarialInstantiation.KeyRestateRows

@[expose] public section

/-!
# The `key` side on a successful scan, a skeleton: `SideAll SideKey` from four stated pieces

No proof of a piece, no library edit.  `Doom` is a projection of the scanner state (tokens and indent
stack; no index).  The pieces are `Prop` constants; `sideKey_all_of_pieces` assembles them by build.
A row decides the stated constant at a state of a scan (`decide`), except `KeyClear`, whose conclusion
is a grammar existential: its rows are a search on item 1004's mirror.
-/

namespace Tests.AdversarialInstantiation.PKeyDoom
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- A token of the block structure or of a document's frame. -/
def blockish : YamlToken → Bool
  | .blockSequenceStart | .blockMappingStart | .blockEnd | .blockEntry
  | .documentStart | .documentEnd | .streamEnd => true
  | _ => false

/-- The column of the sequence level on top of the indent stack. -/
def seqTopCol (s : ScannerState) : Option Int :=
  match s.indents.back? with
  | some top => if top.isSequence then some top.column else none
  | none => none

/-- Token `i` is a property at the top sequence level's column, no block token behind it. -/
def doomAt (s : ScannerState) (i : Nat) : Bool :=
  s.tokens[i]!.val.isNodeProperty && seqTopCol s == some (s.tokens[i]!.pos.col : Int) &&
    (List.range (s.tokens.size - (i + 1))).all fun k => !blockish s.tokens[i + 1 + k]!.val

/-- **Doom**: a property stands at the top sequence level's column and no block token came since. -/
def Doom (s : ScannerState) : Prop := ∃ i, i < s.tokens.size ∧ doomAt s i = true

instance (s : ScannerState) : Decidable (Doom s) := by unfold Doom; infer_instance

/-- A property's step at depth 0 at the top sequence level's column. -/
def AtSeqProp (s_prep : ScannerState) (c : Char) : Prop :=
  (c = '&' ∨ c = '!') ∧ s_prep.flowLevel = 0 ∧ seqTopCol s_prep = some (s_prep.col : Int)

instance (s : ScannerState) (c : Char) : Decidable (AtSeqProp s c) := by unfold AtSeqProp; infer_instance

/-- Piece 1: the property's step at the sequence's column establishes doom. -/
def DoomEstablished (input : String) : Prop :=
  ∀ sc s' s_prep c, ScanPrefix input sc → scanNextToken sc = .ok (some s') →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → AtSeqProp s_prep c → Doom s'

/-- Piece 2: an accepted step keeps doom. -/
def DoomPreserved (input : String) : Prop :=
  ∀ s t, ScanPrefix input s → Doom s → scanNextToken s = .ok (some t) → Doom t

/-- Piece 3: the scan's last checks refuse a doomed state at the end of input. -/
def DoomEnds (input : String) : Prop :=
  ∀ s fuel tokens, ScanPrefix input s → Doom s → scanNextToken s = .ok none →
    scanLoop s (fuel + 1) ≠ .ok tokens

/-- Piece 4: `SideKey`'s text off doom and off the property's step at a sequence's column. -/
def KeyClear (input : String) : Prop :=
  ∀ sc s' s_prep c, BaseStep input sc s' → s'.flowLevel = 0 →
    scanNextToken_preprocess sc = .ok (some (s_prep, c)) → ContentStep s_prep s' c →
    s'.simpleKeyAllowed = false →
    KeyOwed ⟨input.toList, 0⟩ sc s_prep s' c → (PropLast sc → PropOwed sc s_prep s' c) →
    (c = '&' ∨ c = '!' → PropStepClear input sc → PropRunOwed sc s_prep c) →
    ¬ Doom sc → ¬ Doom s' → ¬ AtSeqProp s_prep c →
    PropColonKey ⟨input.toList, 0⟩ s'

/-- A doomed state has no successful scan behind it. -/
lemma scanLoop_ne_of_doom {input : String} (P : DoomPreserved input) (E : DoomEnds input) :
    ∀ (fuel : Nat) {s : ScannerState} {tokens : Array (Positioned YamlToken)},
      ScanPrefix input s → Doom s → scanLoop s fuel ≠ .ok tokens
  | 0, _, _, _, _ => by simp [scanLoop]
  | fuel + 1, s, tokens, path, hd => by
    cases h : scanNextToken s with
    | error e => simp [scanLoop, h]
    | ok o =>
      cases o with
      | none => exact E s fuel tokens path hd h
      | some t =>
        have := scanLoop_ne_of_doom P E fuel (tokens := tokens) (.step path h) (P s t path hd h)
        simpa only [scanLoop, h] using this

/-- No state of a successful scan is doomed. -/
lemma not_doom_of_scan {input : String} {tokens : Array (Positioned YamlToken)} {s : ScannerState}
    (P : DoomPreserved input) (E : DoomEnds input) (h : scan input = .ok tokens)
    (path : ScanPrefix input s) : ¬ Doom s := fun hd => by
  obtain ⟨fuel, hf⟩ := P1011.scanLoop_of_prefix h path
  exact scanLoop_ne_of_doom P E fuel path hd hf

/-- **The assembly**: the four pieces at every input give the `key` side on a successful scan (`SideAll`'s premise). -/
lemma sideKey_all_of_pieces (hE : ∀ input, DoomEstablished input) (hP : ∀ input, DoomPreserved input)
    (hN : ∀ input, DoomEnds input) (hK : ∀ input, KeyClear input) :
    ∀ input tokens, scan input = .ok tokens → SideKey input :=
  fun input _ h sc s' s_prep c B h0 hp hcs ha h1 h2 h3 =>
    hK input sc s' s_prep c B h0 hp hcs ha h1 h2 h3
      (not_doom_of_scan (hP input) (hN input) h B.2.2.1)
      (not_doom_of_scan (hP input) (hN input) h (.step B.2.2.1 B.1))
      (fun hs => not_doom_of_scan (hP input) (hN input) h (.step B.2.2.1 B.1)
        (hE input sc s' s_prep c B.2.2.1 B.1 hp hs))

end Tests.AdversarialInstantiation.PKeyDoom
