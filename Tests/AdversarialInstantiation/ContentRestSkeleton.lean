module

public import Tests.AdversarialInstantiation.ContentStayProp
public meta import Tests.AdversarialInstantiation.ContentStayProp

/-!
# Item 918: `SideContentRest` as a skeleton, and its stops behind a run that crossed a line

`sides_of_classes` reduces the side to ten classes of step; nothing here proves a class.  The
populations are a search, not a proof.
-/

@[expose] public section

namespace Tests.AdversarialInstantiation.P918
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- A content step of `SideContentRest`, behind no node. -/
def At (input : String) (sc s' p : ScannerState) (c : Char) : Prop :=
  BaseStep input sc s' ∧ s'.flowLevel = 0 ∧ scanNextToken_preprocess sc = .ok (some (p, c)) ∧
    BlockGate p c ∧ scanNextToken_dispatchBlockIndicators (adOf p) c = .ok none ∧ ContentStep p s' c ∧
    ¬ NodeLast sc

/-- Right of the level, behind none of the fold's four producers. -/
def Right (sc p : ScannerState) (c : Char) : Prop :=
  p.currentIndent < (p.col : Int) ∧ ¬ StayBody sc p c ∧ ¬ PropDup sc p c ∧
    ¬ (PropOpen p ∧ sc.allowDirectives = false) ∧ ¬ PropExcess sc p c

/-- The ten classes of step the side has left: each field says its class is at no step.  Two are
false at accepted inputs (`noRealPrev`, `alias`; the guards below), so `Classes` holds of no such
input.  `full` is not since item 929: `Right` excludes `PropExcess`, and no step of the populations has
`PropFull sc` at an anchor or tag without it (`P929`, a search); its alias is `alias`'s.  The other
seven are at no step of the populations, accepted or refused. -/
structure Classes (input : String) : Prop where
  stayProp : ∀ sc s' p c, At input sc s' p c → Right sc p c → StayProp sc → False
  underRun : ∀ sc s' p c, At input sc s' p c → Right sc p c →
    OpenUnderRun ⟨input.toList, 0⟩ sc p c → False
  alias : ∀ sc s' p, At input sc s' p '*' → Right sc p '*' → PropLast sc → False
  full : ∀ sc s' p c, At input sc s' p c → Right sc p c → (c = '&' ∨ c = '!') →
    PropFull sc → False
  anchor : ∀ sc s' p, At input sc s' p '&' → Right sc p '&' → AnchorLast sc → False
  tag : ∀ sc s' p, At input sc s' p '!' → Right sc p '!' → TagLast sc → False
  propUnderRun : ∀ sc s' p c, At input sc s' p c → Right sc p c → (c = '&' ∨ c = '!' ∨ c = '*') →
    PropLast sc → PropUnderRun sc p → False
  directives : ∀ sc s' p c, At input sc s' p c → (p.col : Int) ≤ p.currentIndent →
    sc.allowDirectives = true → False
  noRealPrev : ∀ sc s' p c, At input sc s' p c → (p.col : Int) ≤ p.currentIndent →
    ¬ RealPrev p → ¬ CrossedProp p → False
  noLevel : ∀ sc s' p c, At input sc s' p c → (p.col : Int) ≤ p.currentIndent →
    (p.indents.any fun e => e.column == (p.col : Int)) = false → False

/-- The skeleton: the side is its classes, a reduction whose hypotheses are not all true. -/
lemma sides_of_classes {input : String} (K : Classes input) : SideContentRest input := by
  intro sc s' p c B h0' h_pre hG hb h_c h_nl hO
  have A : At input sc s' p c := ⟨B, h0', h_pre, hG, hb, h_c, h_nl⟩
  rcases hO with ⟨h_right, hR, h_nsb, h_npd, h_npo, h_npe⟩ | ⟨h_left, h_dir | ⟨h_nr, h_ncp⟩ | h_no⟩
  · have R : Right sc p c := ⟨h_right, h_nsb, h_npd, h_npo, h_npe⟩
    rcases hR with ⟨_, _, _, _, _, _, hn | hsp⟩ | hU | ⟨hc, hpl, hx⟩
    · exact h_nl hn
    · exact K.stayProp _ _ _ _ A R hsp
    · exact K.underRun _ _ _ _ A R hU
    · rcases hx with rfl | hfull | ⟨rfl, ha⟩ | ⟨rfl, ht⟩ | hle | hpu
      · exact K.alias _ _ _ A R hpl
      · rcases hc with hc | hc | rfl
        · exact K.full _ _ _ _ A R (.inl hc) hfull
        · exact K.full _ _ _ _ A R (.inr hc) hfull
        · exact K.alias _ _ _ A R hpl
      · exact K.anchor _ _ _ A R ha
      · exact K.tag _ _ _ A R ht
      · exact absurd h_right (by omega)
      · exact K.propUnderRun _ _ _ _ A R hc hpl hpu
  · exact K.directives _ _ _ _ A h_left h_dir
  · exact K.noRealPrev _ _ _ _ A h_left h_nr h_ncp
  · exact K.noLevel _ _ _ _ A h_left h_no

def prefixes : List String :=
  ["a: &x !t\n  ", "a: &x\n  !t\n  ", "a: &x\n  ", "a: !t\n  ", "- &x !t\n  ", "- &x\n  !t\n  ",
   "&x !t\n", "&x\n!t\n", "? &x !t\n  ", "a:\n  &x !t\n    ", "a:\n  &x !t\n  ", "a: &x !t\n ",
   "--- &x !t\n", "a: b\n&x !t\n  ", "a: b\n&x\n  ", "a: &x\n\n  ", "a: &x # c\n  ", "a: &x\n\t"]
def pop (n : Nat) : List String := (P893.upTo P914.al n).flatMap fun r => prefixes.map (· ++ r)

/-- Accepted and parsed; the side stops left of the level, behind a run that crossed a line. -/
def crossed : List String :=
  ["a: &x\n  !t\nb: c", "? &x\n  !t\nb: c",
   "a:\n  b: &x\n    !t\n  c: d", "a: &x\n  !t\n&y b: c", "a: &x\n  !t\n*x : c", "a: &x\n  !t\n\"b\": c"]

#guard crossed.all fun r => P869.cls r == 0 &&
  (P914.rows r).map (·.2.2) == ["left: no-real-prev"]
-- One line, a single property, a flow key, a run crossing at the level: clear.
#guard ["a: &x !t\nb: c", "a: !t\nb: c", "a: &x\n  !t\n[b]: c", "a: &x\n!t b: c"].all fun r =>
  P869.cls r == 0 && (P914.rows r).isEmpty

#guard (pop 3).length == 19998
#guard (P914.hist (pop 3)).map (fun e => (e.1, e.2.1)) ==
  [(("left: no-real-prev", 2), 114), (("left: no-real-prev", 0), 4)]
-- Item 929: the 1022 and 135 refused `run-full` stops of the two populations clear (`PropExcess`).
-- Items 912 and 914's populations hold no stop.
#guard (P914.hist (P917.pop 3)).map (fun e => (e.1, e.2.1)) ==
  [(("left: no-real-prev", 2), 65)]
#guard (P914.hist (P914.pop2 3 ++ P914.pop 3)).isEmpty

/-- Accepted and parsed; the side stops right of the level at the key of the mapping that owns the
run: an alias key (`Classes.alias`). -/
def owned : List (String × String) :=
  [("a: &x\n  !t\n  *x : c", "right: alias-behind-run"), ("- &x\n  !t\n  *x : c", "right: alias-behind-run"),
   ("a: &x !t\n  *x : c", "right: alias-behind-run")]
#guard owned.all fun (r, w) => P869.cls r == 0 && (P914.rows r).map (·.2.2) == [w]
-- Item 929: a third property behind the run stopped the side (`run-full`); it is `PropExcess`'s, and clear.
#guard ["a: &x\n  !t\n  &y b: c", "- &x\n  !t\n  &y b: c", "a: &x !t\n  &y b: c"].all fun r =>
  P869.cls r == 0 && (P914.rows r).isEmpty

def sp (n : Nat) : String := String.ofList (List.replicate n ' ')
/-- (opener, the column right of its levels, the open levels' columns). -/
def openers : List (String × Nat × List Nat) :=
  [("a: ", 2, [0]), ("- ", 2, [0]), ("? ", 2, [0]), ("a:\n  b: ", 4, [0, 2]), ("- a: ", 4, [0, 2]),
   ("a:\n  - ", 4, [0, 2]), ("a:\n  b:\n    c: ", 6, [0, 2, 4]), ("- - ", 4, [0, 2]), ("a:\n  ? ", 4, [0, 2]),
   ("- ? ", 4, [0, 2]), ("a:\n  b:\n    - ", 6, [0, 2, 4])]
/-- Property runs of one to three, crossing no, one or two lines at column `i`. -/
def runs (i : Nat) : List String :=
  let nl := "\n" ++ sp i
  ["&x" ++ nl ++ "!t", "!t" ++ nl ++ "&x", "&x" ++ nl ++ "!t" ++ nl ++ "&y", "&x !t" ++ nl ++ "&y",
   "&x" ++ nl ++ "!t &y", "&x" ++ nl ++ nl ++ "!t", "&x # c" ++ nl ++ "!t", "!" ++ nl ++ "!", "&x" ++ nl ++ "&y",
   "&x", "&x !t", "&x" ++ nl ++ "!t ", "&x" ++ "\n" ++ sp (i + 1) ++ "!t", "&x" ++ "\n" ++ sp (i - 1) ++ "!t"]
def landings : List String :=
  ["b", "b: c", "*x : c", "*x", "\"b\": c", "'b'", "[b]: c", "[b]", "{b: c}", "&y b: c", "!u b", "&y", "!u",
   "- b", "? b", "|\n b", "b:\n  c", "&y\n!u b: c", ": c", "b c: d", "... ", "--- b", "# c\nb: d", "\nb: c"]
/-- Each landing at each open level's column and right of them, behind each run behind each opener. -/
def pop2 : List String :=
  openers.flatMap fun (o, i, ds) => (runs i).flatMap fun r =>
    (ds ++ [i]).flatMap fun d => landings.map fun l => o ++ r ++ "\n" ++ sp d ++ l

#guard pop2.length == 10752
#guard (pop2.filter (P869.cls · == 0)).length == 3307
#guard (P914.hist pop2).map (fun e => (e.1, e.2.1)) ==
  -- item 929: the 77 accepted and 2480 refused `run-full` stops clear (`PropExcess`)
  [(("left: no-real-prev", 2), 882), (("left: no-real-prev", 0), 315), (("right: alias-behind-run", 0), 99)]

end Tests.AdversarialInstantiation.P918
