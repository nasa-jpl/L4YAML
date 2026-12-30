import Tests.AdversarialInstantiation.PlainArmConclusions
import Tests.Guards.Proofs.BlockBareWalk
import Tests.Guards.Proofs.OwedAliasStep
import Lean
/-! Item 1030: the twelve statements the flip `CP`→`PlainP` restates, stated at `PlainP` and not proved, and the
exact refutations of those that are false there.  The grammar's mirror is not tied to its `Prop`, so no row is
swept over derivations here. -/
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix adOf)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedHere
open Tests.AdversarialInstantiation.P1023H (PlainP)
namespace Tests.AdversarialInstantiation.P1030

/-! ## The twelve, at `PlainP` (hypotheses and conclusions of the landed lemmas, `CP` replaced) -/

def EntryKeyP : Prop := ∀ (k : Nat) (x m : SurfPos) (ev : List Event), TBlockMapEntry k x m ev → Hd PlainP x →
  ∃ u e₁ e₂, TImplicitKey x u e₁ ∧ ev = e₁ ++ e₂ ∧ TSeq (Lift (GLit ':')) (Val k) u m e₂
def NodeLandP : Prop := ∀ (n : Nat) (c : YamlContext) (a b : SurfPos) (e : List Event), n ≤ a.col →
  TBlockNode n c a b e → Hd PlainP (skipSep a) → (SSLComments a b ∧ e = []) ∨ Land a b e
def IndentedLandP : Prop := ∀ (n : Nat) (c : YamlContext) (a b : SurfPos) (e : List Event), a.col = n + 1 →
  TBlockIndented n c a b e → Hd PlainP (skipSep a) → (SSLComments a b ∧ e = []) ∨ Land a b e
def OptAnyLandP : Prop := ∀ (a b : SurfPos) (e : List Event), TOpt TLAnyDocument a b e → Hd PlainP (skipSep a) →
  (skipSep b = skipSep a ∧ e = []) ∨ Land a b e
def ParkLandP : Prop := ∀ (i : String) (s : ScannerState) (a b : SurfPos) (e : List Event),
  (propsOf s).isEmpty = true → Node i s a b e → Hd PlainP (skipSep a) →
  (parkOf s = .value → explicitKey i s (topWidth s) = false → topWidth s + 1 ≤ a.col) →
  (parkOf s = .blockEntry ∨ parkOf s = .key ∨ (parkOf s = .value ∧ explicitKey i s (topWidth s) = true) →
    a.col = topWidth s + 1) →
  (skipSep b = skipSep a ∧ e = []) ∨ Land a b e
def IndClashP : Prop := ∀ (n : Nat) (d : Char) (a s₁ s₂ : SurfPos), SIndent n a s₁ → GLit d s₁ s₂ →
  d = '-' ∨ d = ':' → Hd PlainP (skipSep a) → False
def SuffixesLandP : Prop := ∀ (a b : SurfPos) (e : List Event), TStar TLDocumentSuffix a b e →
  Hd PlainP (skipSep a) → b = a ∧ e = []
def RestLandP : Prop := ∀ (a b : SurfPos) (e : List Event), Rest a b e → Hd PlainP (skipSep a) →
  skipSep b = skipSep a
def ColonValClashP : Prop := ∀ (k : Nat) (a b : SurfPos) (e : List Event), ColonVal k a b e →
  Hd PlainP (skipSep a) → False
def NodeColP : Prop := ∀ (n : Nat) (c : YamlContext) (a b : SurfPos) (e : List Event), n ≤ a.col →
  TBlockNode n c a b e → Hd PlainP (skipSep a) → (SSLComments a b ∧ e = []) ∨ n ≤ (skipSep a).col
def IndentedColP : Prop := ∀ (n : Nat) (c : YamlContext) (a b : SurfPos) (e : List Event), a.col = n + 1 →
  TBlockIndented n c a b e → Hd PlainP (skipSep a) → (SSLComments a b ∧ e = []) ∨ n ≤ (skipSep a).col
def ContentAllowedP : Prop := ∀ (c : Char) (i : String) (s p : ScannerState), ScanPrefix i s → s.flowLevel = 0 →
  (propsOf s).isEmpty = true → Cursor i s → scanNextToken_preprocess s = .ok (some (p, c)) →
  p.directivesPresent = false → surf i p = skipSep (surf i s) → (∀ r, PlainP c r) → p.simpleKeyAllowed = true

/-! ## Exact readings -/

/-- the one fact the eight indicator sites read off `PlainP`: its head is no block indicator -/
lemma plainP_ind {d ch : Char} {r : List Char} (hd : d = '-' ∨ d = ':' ∨ d = '?') (p : PlainP ch r)
    (q : IndP d ch r) : False := by
  have := p.1.2.2.2.2 (by rcases hd with rfl | rfl | rfl <;> simp [q.1])
  simp [q.2] at this

def dashA : SurfPos := ⟨['-', 'a'], 0⟩
def dots : SurfPos := ⟨['.', '.', '.'], 0⟩
def dotsEnd : SurfPos := ⟨[], 3⟩

lemma hd_dashA : Hd PlainP (skipSep dashA) := ⟨'-', ['a'], 0, rfl, by decide⟩
lemma hd_dots : Hd PlainP (skipSep dots) := ⟨'.', ['.', '.'], 0, rfl, by decide⟩
lemma suffix_dots : TLDocumentSuffix dots dotsEnd [.endDocument] :=
  .mk _ _ _ (.mk []) (.withComment _ _ _ (.noSep _ _ (.eof 3)) (.nil _))

/-- `ind_clash` is false at `-a`: an indentation of 0 and a `-` are all its grammar says -/
lemma not_indClashP : ¬ IndClashP := fun h =>
  h 0 '-' dashA dashA ⟨['a'], 1⟩ (.zero _) (.mk _ _) (.inl rfl) hd_dashA
/-- `suffixes_land` is false at `...` -/
lemma not_suffixesLandP : ¬ SuffixesLandP := fun h => by
  have := (h dots dotsEnd _ (.cons _ _ _ _ _ suffix_dots (.nil _)) hd_dots).1
  simp [dots, dotsEnd] at this
/-- `rest_land` is false at `...` -/
lemma not_restLandP : ¬ RestLandP := fun h => by
  have := h dots dotsEnd _ (.mk _ _ _ _ _ (.cons _ _ _ _ _ suffix_dots (.nil _)) (.nil _)) hd_dots
  simp [dots, dotsEnd, skipSep, skip] at this

def dashes : SurfPos := ⟨['-', '-', '-'], 0⟩
lemma hd_dashes : Hd PlainP (skipSep dashes) := ⟨'-', ['-', '-'], 0, rfl, by decide⟩
/-- `optAny_land`'s hypotheses fire at `---`, where its proof's explicit case no longer clashes; `Land` is not read -/
lemma optAny_asked : TOpt TLAnyDocument dashes dotsEnd [.beginDocument] :=
  have h : TSeq (Lift SENode) (Lift SSLComments) dotsEnd dotsEnd ([] ++ []) :=
    .mk _ _ _ _ _ ⟨.mk _, rfl⟩ ⟨.withComment _ _ _ (.noSep _ _ (.eof 3)) (.nil _), rfl⟩
  .some _ _ _ (.explicit _ _ _ (.withContent _ _ _ _ (.mk []) (.right _ _ _ h)))

/-! ## The saved key at the plain step (the fourth question) -/

/-- the plain arm keeps the saved key: the dispatcher's last branch is `scanPlainScalar`, which keeps it (landed) -/
lemma kept_plain {p s' : ScannerState} {c : Char} (hat : L4YAML.Tests.Guards.OwedStepSplit.Arm.plain.At p c s') : s'.simpleKey = p.simpleKey := by
  obtain ⟨-, ⟨h1, h2, h3, h4, h5, h6, h7⟩, hc⟩ := hat
  have had : (adOf p).simpleKey = p.simpleKey := by unfold adOf; split <;> rfl
  rw [← had]
  unfold scanNextToken_dispatchContent at hc
  simp only [beq_iff_eq, Bool.or_eq_true, h1, h2, h3, h4, h5, h6, h7, or_self, ↓reduceIte] at hc
  split at hc
  · exact L4YAML.Proofs.ScannerCorrectness.scanPlainScalar_preserves_simpleKey _ _ hc
  · simp at hc
/-- `PossiblePlain` at every step: the landed save `P1026L.atSave` cites (it takes no scan prefix), kept by the arm -/
lemma possiblePlain (s s' : ScannerState) : P1023R.PossiblePlain s s' := fun p c hpre hat ha hfl => by
  rw [kept_plain hat]; exact (StreamBridge.preprocess_saved_key_post ha hfl hpre).1

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let l ← [``plainP_ind, ``hd_dashA, ``hd_dots, ``suffix_dots, ``not_indClashP, ``not_suffixesLandP,
    ``not_restLandP, ``hd_dashes, ``optAny_asked, ``kept_plain, ``possiblePlain].mapM fun n => do return (n, (← Lean.collectAxioms n).toList)
  Lean.logInfo m!"ITEM-AXIOMS {l.map fun (n, ax) => (n, ax.length, ax.filter (!std.contains ·))}"
  unless l.all (fun (_, ax) => ax.all std.contains) do
    throwError "item 1030: a declaration depends on an axiom outside the standard three"
end Tests.AdversarialInstantiation.P1030
