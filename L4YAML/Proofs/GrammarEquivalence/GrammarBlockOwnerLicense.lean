module
public import L4YAML.Proofs.GrammarEquivalence.GrammarBlockCustody

@[expose] public section
open L4YAML L4YAML.Surface L4YAML.Scanner
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOuterTrailing
namespace L4YAML.Tests.Guards.GrammarBlockOwnerLicense

abbrev Warrant := Owner → Prop
def add (A : Warrant) (o : Owner) : Warrant := fun p => A p ∨ p=o

/-- A source scalar may consume only a producer warrant whose actual
earlier marker is in the plan.  The implicit-key grant retains the original
key derivation and colon together, rather than assigning the colon's column. -/
inductive Licensed : Warrant → Warrant → SurfPos → SurfPos → Prop where
  | nil {A q} : Licensed A A q q
  | trivia {A q r} : r.chars <:+ q.chars → skipSep q=skipSep r → Licensed A A q r
  | ordinary {A q r} : Ordinary q r → Licensed A A q r
  | keyPlain {A q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → Licensed A A q r
  | nodePlain {A o q r e} : A o → Custody o q → SNsPlainMultiLine o.floor .flowOut q r →
      SSLComments r e → OwnerFollow o.floor e → Licensed A A q r
  | literal {A o q r} : A o → Custody o q → SCLLiteral o.floor q r →
      BlockScalarEnd (SCLLiteral o.floor) o.floor q r → Licensed A A q r
  | folded {A o q r} : A o → Custody o q → SCLFolded o.floor q r →
      BlockScalarEnd (SCLFolded o.floor) o.floor q r → Licensed A A q r
  | dash {A q r} : GLit '-' q r → blankHead r.chars=true →
      Licensed A (add A (.sequence q)) q r
  | question {A q r} : GLit '?' q r → BlockQuestionAt r →
      Licensed A (add A (.explicitKey q)) q r
  | explicitColon {A q r} : GLit ':' q r → colonAt q=true →
      Licensed A (add A (.explicitValue q)) q r
  | implicitPair {A key q r ev} : TImplicitKey key q ev → colonAt q=true →
      Licensed A A key q → GLit ':' q r →
      Licensed A (add A (.implicitValue key q)) key r
  | emptyColon {A q r} : GLit ':' q r → colonAt q=true →
      Licensed A (add A (.emptyValue q)) q r
  | append {A B C q r f} : Licensed A B q r → Licensed B C r f → Licensed A C q f
  | release {A B C q r} : Licensed A B q r → (∀ o, C o → B o) → Licensed A C q r

abbrev LocalPlan (A : Warrant) := Licensed A A


lemma join {A : Warrant} {q r f : SurfPos} (h : LocalPlan A q r) (h' : LocalPlan A r f) : LocalPlan A q f :=
  .append h h'

lemma sep {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} (h : SSeparate n c q r) : LocalPlan A q r :=
  .trivia (sSeparate_suffix h) (sep_skip h)
lemma inline {A : Warrant} {q r : SurfPos} (h : GOpt SSeparateInLine q r) : LocalPlan A q r :=
  .trivia (gopt_suffix (fun _ _ => sSeparateInLine_suffix) h) (by
    cases h with
    | none => rfl
    | some _ h => exact sepInLine_skip h)

lemma plan_properties {A : Warrant} {n : Nat} {c : YamlContext} {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties n c q r ev) (he : SafeEnd r) : LocalPlan A q r := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => exact Licensed.ordinary (.tag ht.1 (safeTag ht.1 he))
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ha =>
        have htag := Licensed.ordinary (A:=A) (.tag ht.1 (safeTag ht.1 (safeSep hs.1)))
        have hank := Licensed.ordinary (A:=A) (.anchor ha.1)
        exact join htag (join (sep hs.1) hank)
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact Licensed.ordinary (A:=A) (.anchor ha.1)
    | some _ _ _ hh => cases hh with
      | mk _ _ _ _ _ hs ht =>
        have hank := Licensed.ordinary (A:=A) (.anchor ha.1)
        have htag := Licensed.ordinary (A:=A) (.tag ht.1 (safeTag ht.1 he))
        exact join hank (join (sep hs.1) htag)




lemma content_key {A : Warrant} {q r : SurfPos} {ev : List Event}
    (h : TFlowContent 0 .blockKey q r ev) (hf : KeyFollow r) : LocalPlan A q r := by
  have hs : SafeEnd r := by
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact safeOptInline hh (safeColon (.mk xs col))
  cases h with
  | plain _ _ _ _ h => exact Licensed.keyPlain h hf
  | flowSeq _ _ _ _ _ h => exact Licensed.ordinary (.flowSeq h rfl hs (keyfollow_trailing hf))
  | flowMap _ _ _ _ _ h => exact Licensed.ordinary (.flowMap h rfl hs (keyfollow_trailing hf))
  | singleQ _ _ _ _ h => exact Licensed.ordinary (.singleQuote h (safeSingle h hs) (keyfollow_trailing hf))
  | doubleQ _ _ _ _ h => exact Licensed.ordinary (.doubleQuote h (keyfollow_trailing hf))

lemma flow_key {A : Warrant} {q r : SurfPos} {ev : List Event}
    (h : TFlowNode 0 .blockKey q r ev) (hf : KeyFollow r) : LocalPlan A q r := by
  cases h with
  | alias _ _ _ _ _ h => exact Licensed.ordinary (.alias h.1 (keyfollow_trailing hf))
  | content _ _ _ _ _ h => exact content_key h hf
  | propsContent _ _ _ _ _ _ _ _ hp hs _ h =>
    exact join (plan_properties hp (safeSep hs)) (join (sep hs) (content_key h hf))
  | propsEmpty _ _ _ _ _ hp =>
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact plan_properties hp (safeOptInline hh (safeColon (.mk xs col)))

lemma implicit_key {A : Warrant} {q r : SurfPos} {ev : List Event} (h : TImplicitKey q r ev)
    (hc : colonAt r=true) : LocalPlan A q r := by
  cases h with
  | yamlKey _ _ _ hp hs => exact join (Licensed.keyPlain hp ⟨_,hs,hc⟩) (inline hs)
  | jsonKey _ _ _ _ hp hs => exact join (flow_key hp ⟨_,hs,hc⟩) (inline hs)







open L4YAML.CharPredicates
open L4YAML.Tests.Guards.OwedSeedPrice (behindMark)

inductive LicensedDocumentPiece : SurfPos → SurfPos → Prop where
  | trivia {q r} : r.chars <:+ q.chars → skipSep q=skipSep r → LicensedDocumentPiece q r
  | directive {q r} : SLDirective q r → LicensedDocumentPiece q r
  | start {q r} : SCDirectivesEnd q r → r.chars.head?.all isBlankBool=true → LicensedDocumentPiece q r
  | finish {q r} : SCDocumentEnd q r → r.chars.head?.all isBlankBool=true → LicensedDocumentPiece q r
  | body {q r ev} : TLBareDocument q r ev → DocFollow (skipSep r) →
      LocalPlan (fun o => o=.root q) q r → LicensedDocumentPiece q r



end L4YAML.Tests.Guards.GrammarBlockOwnerLicense
