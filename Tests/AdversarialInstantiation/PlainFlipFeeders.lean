import Tests.AdversarialInstantiation.PlainLeafReprice
import Tests.Guards.Proofs.DoubleQuotedBare
import Tests.Guards.Proofs.SingleQuotedBare
/-! Item 1048: the premise `¬ SCForbidden` the flip gives `cursor_node_stop`, supplied at its four users from the
quote character of the step they already hold; no user takes a new hypothesis. -/
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (ScanPrefix corr_of_prefix)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit L4YAML.Tests.Guards.OwedHere
open L4YAML.Tests.Guards.NodeWalkPrice L4YAML.Tests.Guards.QuoteReadingAt
namespace Tests.AdversarialInstantiation.P1048

/-- at a step that lands on a quote, no document marker stands where the separations end -/
lemma quote_markerFree {i : String} {s p : ScannerState} {c : Char} (path : ScanPrefix i s)
    (hpre : scanNextToken_preprocess s = .ok (some (p, c))) (hc : c = '"' ∨ c = '\'') :
    ¬ SCForbidden (skipSep (surf i s)) := by
  obtain ⟨_, hcorr⟩ := corr_of_prefix path
  obtain ⟨_, hsq, -⟩ := land_skip hcorr hpre
  obtain ⟨h1, h2⟩ := landing path hpre hsq hc
  exact h1 ▸ P1035.head_markerFree h2 (by rcases hc with rfl | rfl <;> decide) (by rcases hc with rfl | rfl <;> decide)

/-- what `cursor_node_stop` will ask of its caller at arm `a`: the premise at every bare step of the arm -/
def Fed (a : Arm) : Prop := ∀ i s s' p c, ScanPrefix i s → Front.bare.At s → Cursor i s →
  scanNextToken s = .ok (some s') → scanNextToken_preprocess s = .ok (some (p, c)) → a.At p c s' →
  ¬ SCForbidden (skipSep (surf i s))

/-- `walk_bare_of` with the premise as a hypothesis of its own: the shape each user calls -/
def WalkOfFed (a : Arm) : Prop := BareFacts a → BareRead a → Fed a → Walk .bare a

/-- user 1, `walk_bare_doubleQuoted`: its statement, no hypothesis added -/
example (h : WalkOfFed .doubleQuoted) : Walk .bare .doubleQuoted :=
  h L4YAML.Tests.Guards.DoubleQuotedBare.bareFacts_doubleQuoted L4YAML.Tests.Guards.DoubleQuotedBare.bareRead_doubleQuoted
    fun _ _ _ _ _ path _ _ _ hpre ha => quote_markerFree path hpre (.inl ha.1)

/-- user 2, `hereLeaf_doubleQuoted_of`: its five hypotheses and no other -/
example (h : WalkOfFed .doubleQuoted) (hF : BareFacts .doubleQuoted) (hR : BareRead .doubleQuoted)
    (hP : Walk .prop .doubleQuoted) (hFl : WalkM .flow .doubleQuoted) (hX : WalkM .flowKey .doubleQuoted) :
    L4YAML.Tests.Guards.PerSitePrice.HereLeaf .doubleQuoted :=
  hereLeaf_of_walks (h hF hR fun _ _ _ _ _ path _ _ _ hpre ha => quote_markerFree path hpre (.inl ha.1)).toM hP.toM hFl hX

/-- user 3, `walk_bare_singleQuoted` -/
example (h : WalkOfFed .singleQuoted) : Walk .bare .singleQuoted :=
  h L4YAML.Tests.Guards.SingleQuotedBare.bareFacts_singleQuoted L4YAML.Tests.Guards.SingleQuotedBare.bareRead_singleQuoted
    fun _ _ _ _ _ path _ _ _ hpre ha => quote_markerFree path hpre (.inr ha.1)

/-- user 4, `hereLeaf_singleQuoted_of` -/
example (h : WalkOfFed .singleQuoted) (hF : BareFacts .singleQuoted) (hR : BareRead .singleQuoted)
    (hP : Walk .prop .singleQuoted) (hFl : WalkM .flow .singleQuoted) (hX : WalkM .flowKey .singleQuoted) :
    L4YAML.Tests.Guards.PerSitePrice.HereLeaf .singleQuoted :=
  hereLeaf_of_walks (h hF hR fun _ _ _ _ _ path _ _ _ hpre ha => quote_markerFree path hpre (.inr ha.1)).toM hP.toM hFl hX

/-- the same premise off the `Hd CP` that `BareFacts` states, at any arm: `walk_bare_of` need take nothing more -/
example {a : Arm} (hF : BareFacts a) : Fed a := fun i s s' p c path hk hC hs hpre ha =>
  cp_markerFree (hF i s s' p c path hk.1 hk.2 hC hs hpre ha).1

run_cmd Lean.Elab.Command.liftCoreM do
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let ax ← Lean.collectAxioms ``quote_markerFree
  unless ax.all (std.contains ·) do throwError "item 1048: quote_markerFree depends on {ax}"

end Tests.AdversarialInstantiation.P1048
