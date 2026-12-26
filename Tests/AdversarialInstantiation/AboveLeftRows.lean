module

public import Tests.AdversarialInstantiation.StrictRightRows
public meta import Tests.AdversarialInstantiation.StrictRightRows
public meta import Tests.AdversarialInstantiation.AboveLeftPrice
public meta import Tests.AdversarialInstantiation.ContentRestClassesRows
public meta import Tests.AdversarialInstantiation.ContentRestClassesPrice

@[expose] public section

/-!
# Item 951 — `PropPark` at every state, rows before the proof

One row per state of a scan outside a flow collection whose last token is a property, the states
whose preprocess reads no character included.  A search, not a proof.
-/

namespace Tests.AdversarialInstantiation.P951
open L4YAML L4YAML.Scanner L4YAML.TokenParser L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge

/-- Per state: what the preprocess read (0 a character, 1 nothing, 2 a refusal), the token on the
cursor's line, the level left of the cursor. -/
def rows (r : String) : List (Nat × Bool × Bool) := Id.run do
  let mut s := StreamBridge.scanSeed r
  let mut out := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  while fuel > 0 do
    fuel := fuel - 1
    let t := s.tokens.back?
    if s.flowLevel == 0 && t.any (·.val.isNodeProperty) then
      let k := match scanNextToken_preprocess s with
        | .ok (some _) => 0
        | .ok none => 1
        | .error _ => 2
      out := out ++ [(k, t.any (·.pos.line == s.line), decide (s.currentIndent < (s.col : Int)))]
    match scanNextToken s with
    | .ok (some t) => s := t
    | _ => fuel := 0
  return out

/-- Reach by what the preprocess read; then the refuters of `PropPark`'s text in each. -/
def preds : List (Nat × Bool × Bool → Bool) :=
  [fun x => x.1 == 0, fun x => x.1 == 1, fun x => x.1 == 2,
   fun x => x.1 == 0 && !(x.2.1 && x.2.2), fun x => x.1 == 1 && !(x.2.1 && x.2.2),
   fun x => x.1 == 2 && !(x.2.1 && x.2.2)]

def tally (rs : List String) : List (Nat × Nat) :=
  rs.foldl (fun acc r =>
    let xs := rows r
    let ok := P869.cls r == 0
    (acc.zip preds).map fun (a, f) => let n := (xs.filter f).length
      if ok then (a.1 + n, a.2) else (a.1, a.2 + n)) (preds.map fun _ => (0, 0))

/-- Inputs that end in a property, or in one behind blanks, a comment or a break. -/
def ends : List String :=
  ["&x", "!t", "a: &x", "a: !t", "- &x", "a:\n  b: &x !t", "a: &x ", "a: &x\n", "a: &x\n\n", "a: &x # c",
   "a: &x\r", "a: &x\r\n", "a:\n  - &x\n", "? &x", "a: &x\n...", "a: &x\n---", "&x\n", "a: &x\n\t", "a: !t\n  # c\n"]

#guard [P918.pop2, P926.pop, P918.pop 3, P931.extra, P929.dedent, P928.flowPop, P945.extra, P948.deep, ends].map tally ==
  [[(6463, 17441), (11, 565), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(32480, 62695), (0, 2115), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(13931, 17750), (1137, 3103), (0, 1244), (0, 0), (0, 0), (0, 0)], [(46, 20), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(10, 5), (0, 0), (0, 5), (0, 0), (0, 0), (0, 0)], [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(38, 37), (5, 3), (0, 13), (0, 0), (0, 0), (0, 0)], [(915, 3903), (120, 6), (0, 0), (0, 0), (0, 0), (0, 0)],
  [(3, 0), (17, 0), (0, 0), (0, 0), (0, 0), (0, 0)]]

/-- `AboveLeft` off the library (item 951), no goal left open. -/
lemma aboveLeft (input : String) : P945.AboveLeft input := fun _ _ _ _ A h_left h_l h_nr =>
  L4YAML.Proofs.Serialization.TraceOf.ContentTransports.propAbove_of_left A.1.2.2.1 A.1.2.1 A.2.2.1 h_left h_l h_nr

/-- The side through items 947 and 951: route compiles, not a payment (the payer row is item 952's). -/
lemma sides (input : String) : SideContentRest input := P947.sides_of_aboveLeft (aboveLeft input)

end Tests.AdversarialInstantiation.P951
