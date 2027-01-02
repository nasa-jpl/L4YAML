module
public import L4YAML.Proofs.GrammarEquivalence.GrammarPropertyFollower
public import L4YAML.Proofs.GrammarEquivalence.GrammarLicensedKeyProgram
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutKeyProgram
public import L4YAML.Proofs.GrammarEquivalence.HashBoundarySource

@[expose] public section
open L4YAML.Tests.Guards.GrammarLicensedDispatch (SimpleOrdinary)
open L4YAML L4YAML.Surface L4YAML.Scanner L4YAML.CharPredicates
open L4YAML.Proofs.Serialization.TraceOf L4YAML.Proofs.Serialization.TraceOf.StreamBridge
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.CouplingBridge L4YAML.Proofs.SurfaceSpan
open L4YAML.Tests.Guards.GrammarBlockKeySource
open L4YAML.Tests.Guards.GrammarKeyLineWitness
open L4YAML.Proofs.StreamAccum
open L4YAML.Tests.Guards.GrammarBlockKeyOrigin
open L4YAML.Tests.Guards.GrammarBlockOwnerPlan
open L4YAML.Tests.Guards.GrammarOwnedColonGrammar
open L4YAML.Tests.Guards.GrammarOuterTrailing
open L4YAML.Tests.Guards.GrammarLicensedExecution
open L4YAML.Tests.Guards.GrammarBlockOwnerLicense (Warrant)
open L4YAML.Tests.Guards.RefusalLocal L4YAML.Tests.Guards.GrammarAtomicBoundary
open L4YAML.Tests.Guards.HashBoundarySource
open L4YAML.Tests.Guards.GrammarPropertyFollower
namespace L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram

inductive KeyLead (key q : SurfPos) : Char → Prop where
  | first {c} : skipSep key=skipSep q → KeyLead key q c
  | afterTag {r} : SCNsTagProperty key r → TagStop r → skipSep r=skipSep q → KeyLead key q '&'
  | afterAnchor {r} : SCNsAnchorProperty key r → skipSep r=skipSep q → KeyLead key q '!'

inductive KeyOrdinary (key : SurfPos) : SurfPos → SurfPos → Prop where
  | tag {q r} : SCNsTagProperty q r → TagStop r → SafePropertyEnd false r → KeyLead key q '!' → KeyOrdinary key q r
  | anchor {q r} : SCNsAnchorProperty q r → SafePropertyEnd false r → KeyLead key q '&' → KeyOrdinary key q r
  | alias {q r} : SCNsAliasNode q r → TrailingEnd r → SafePropertyEnd false r → skipSep key=skipSep q → KeyFollow r → KeyOrdinary key q r
  | single {q r} : SCSingleQuoted 0 .blockKey q r → NotQuote r → TrailingEnd r → KeyOrdinary key q r
  | double {q r} : SCDoubleQuoted 0 .blockKey q r → TrailingEnd r → KeyOrdinary key q r
  | seq {q r ev} : TFlowSequence 0 .blockKey q r ev → SafeEnd r → TrailingEnd r → KeyOrdinary key q r
  | map {q r ev} : TFlowMapping 0 .blockKey q r ev → SafeEnd r → TrailingEnd r → KeyOrdinary key q r

lemma KeyOrdinary.source {key q r : SurfPos} (h : KeyOrdinary key q r) : Ordinary q r := by
  cases h with
  | tag h hs _ _ => exact .tag h hs
  | anchor h _ _ => exact .anchor h
  | alias h ht _ _ _ => exact .alias h ht
  | single h hn ht => exact .singleQuote h hn ht
  | double h ht => exact .doubleQuote h ht
  | seq h hs ht => exact .flowSeq h rfl hs ht
  | map h hs ht => exact .flowMap h rfl hs ht

/-- The actual original implicit-key subprogram can contain only inline
    trivia, original key plain, properties/aliases/quotes or a genuine
    original flow collection. No block node/indicator or license grant can
    occur while the enclosing implicit key is open. -/
inductive KeyAtom (key : SurfPos) : SurfPos → SurfPos → Prop where
  | trivia {q r} : LineSpan q r → skipSep q=skipSep r → KeyAtom key q r
  | ordinary {q r} : KeyOrdinary key q r → LineSpan q r → HashBoundary r → KeyAtom key q r
  | plain {q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → KeyAtom key q r

abbrev KeyProgram (key : SurfPos) := GStar (KeyAtom key)
lemma key_single {key q r : SurfPos} (h : KeyAtom key q r) : KeyProgram key q r := .cons _ _ _ h (.nil _)
lemma key_join {key q r f : SurfPos} (h : KeyProgram key q r) (h' : KeyProgram key r f) : KeyProgram key q f :=
  L4YAML.Proofs.Serialization.TraceOf.gstar_append h h'
lemma key_sep {key q r : SurfPos} (h : SSeparate 0 .blockKey q r) : KeyProgram key q r :=
  key_single (.trivia (sep (.inl rfl) h) (sepInLine_skip h))
lemma key_inline {key q r : SurfPos} (h : GOpt SSeparateInLine q r) : KeyProgram key q r := by
  cases h with
  | none => exact .nil _
  | some _ hs => exact key_sep hs

lemma key_properties {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties 0 .blockKey q r ev) (he : SafeEnd r) (hb : HashBoundary r) (hend : SafePropertyEnd false r) : KeyProgram q q r := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => exact key_single (.ordinary (.tag ht.1 (safeTag ht.1 he) hend (.first rfl)) (tag ht.1) hb)
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ha =>
        exact key_join (key_single (.ordinary (.tag ht.1 (safeTag ht.1 (safeSep hs.1)) (property_sep hs.1) (.first rfl)) (tag ht.1) (hash_sep hs.1)))
          (key_join (key_sep hs.1) (key_single (.ordinary (.anchor ha.1 hend (.afterTag ht.1 (safeTag ht.1 (safeSep hs.1)) (sep_skip hs.1))) (anchor ha.1) hb)))
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => exact key_single (.ordinary (.anchor ha.1 hend (.first rfl)) (anchor ha.1) hb)
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ht =>
        exact key_join (key_single (.ordinary (.anchor ha.1 (property_sep hs.1) (.first rfl)) (anchor ha.1) (hash_sep hs.1)))
          (key_join (key_sep hs.1) (key_single (.ordinary (.tag ht.1 (safeTag ht.1 he) hend (.afterAnchor ha.1 (sep_skip hs.1))) (tag ht.1) hb)))

lemma key_content_program {key q r : SurfPos} {ev : List Event}
    (h : TFlowContent 0 .blockKey q r ev) (hf : KeyFollow r) : KeyProgram key q r := by
  have hs : SafeEnd r := by
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact safeOptInline hh (safeColon (.mk xs col))
  cases h with
  | plain _ _ _ _ h => exact key_single (.plain h hf)
  | flowSeq _ _ _ _ _ h =>
    exact key_single (.ordinary (.seq h hs (keyfollow_trailing hf)) (flowSequence_line h (.inl rfl)) (hash_keyFollow hf))
  | flowMap _ _ _ _ _ h =>
    exact key_single (.ordinary (.map h hs (keyfollow_trailing hf)) (flowMapping_line h (.inl rfl)) (hash_keyFollow hf))
  | singleQ _ _ _ _ h =>
    exact key_single (.ordinary (.single h (safeSingle h hs) (keyfollow_trailing hf)) (single (.inl rfl) h) (hash_keyFollow hf))
  | doubleQ _ _ _ _ h =>
    exact key_single (.ordinary (.double h (keyfollow_trailing hf)) (double (.inl rfl) h) (hash_keyFollow hf))

lemma key_flow_program {q r : SurfPos} {ev : List Event}
    (h : TFlowNode 0 .blockKey q r ev) (hf : KeyFollow r) : KeyProgram q q r := by
  cases h with
  | alias _ _ _ _ _ h =>
    exact key_single (.ordinary (.alias h.1 (keyfollow_trailing hf) (property_key_follow hf) rfl hf) (alias h.1) (hash_keyFollow hf))
  | content _ _ _ _ _ h => exact key_content_program h hf
  | propsContent _ _ _ _ _ _ _ _ hp hs _ h =>
    exact key_join (key_properties hp (safeSep hs) (hash_sep hs) (property_sep hs)) (key_join (key_sep hs) (key_content_program h hf))
  | propsEmpty _ _ _ _ _ hp =>
    have hpEnd := property_key_follow hf
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact key_properties hp (safeOptInline hh (safeColon (.mk xs col))) (hash_optInline hh (hash_safeColon (.mk xs col))) hpEnd

lemma original_key_program {q r : SurfPos} {ev : List Event}
    (h : TImplicitKey q r ev) (hc : colonAt r=true) : KeyProgram q q r := by
  cases h with
  | yamlKey _ _ _ hp hs => exact key_join (key_single (.plain hp ⟨_,hs,hc⟩)) (key_inline hs)
  | jsonKey _ _ _ _ hp hs => exact key_join (key_flow_program hp ⟨_,hs,hc⟩) (key_inline hs)

lemma key_atom_line {key q r : SurfPos} (h : KeyAtom key q r) : LineSpan q r := by
  cases h with
  | trivia hs _ => exact hs
  | ordinary _ hs _ => exact hs
  | plain h _ => exact plain_one h

lemma key_program_line {key q r : SurfPos} (h : KeyProgram key q r) : LineSpan q r :=
  star h (fun _ _ h => key_atom_line h)

inductive KeyProductive (key : SurfPos) : SurfPos → SurfPos → Prop where
  | ordinary {q r} : KeyOrdinary key q r → LineSpan q r → HashBoundary r → KeyProductive key q r
  | plain {q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → KeyProductive key q r

lemma KeyProductive.line {key q r : SurfPos} (h : KeyProductive key q r) : LineSpan q r := by
  cases h with | ordinary _ h _ => exact h | plain h _ => exact plain_one h

/-- A key's original line span and source-specific native license stay
    aligned while inline zero-token trivia is removed. -/
lemma key_next {i : String} {s : ScannerState} {A : Warrant} {key q f : SurfPos}
    (h : KeyProgram key q f) (hb : AtBoundary i s A q) (hl : LineSpan key q) :
    (AtBoundary i s A f ∧ LineSpan key f) ∨
      ∃ a b, AtBoundary i s A a ∧ LineSpan key a ∧ KeyProductive key a b ∧ KeyProgram key b f := by
  induction h with
  | nil => exact .inl ⟨hb,hl⟩
  | cons q r f h1 ht ih =>
    cases h1 with
    | trivia hs he => exact ih (hb.trivia he) (hl.trans hs)
    | ordinary ho hs hr => exact .inr ⟨q,r,hb,hl,.ordinary ho hs hr,ht⟩
    | plain hg hf => exact .inr ⟨q,r,hb,hl,.plain hg hf,ht⟩


lemma key_suffix {key q r : SurfPos} (h : KeyProgram key q r) : r.chars <:+ q.chars :=
  (key_program_line h).suffix

lemma KeyProductive.source {A : Warrant} {key q r : SurfPos} (h : KeyProductive key q r) :
    Productive A A q r := by
  cases h with
  | ordinary h _ _ => exact .ordinary h.source
  | plain h hf => exact .keyPlain h hf

/-- Only remove forward endpoint evidence when consuming the older stamp lemma. -/
def KeyOrdinary.erase {key q r : SurfPos} (h : KeyOrdinary key q r) :
    GrammarLayoutKeyProgram.KeyOrdinary q r := by
  cases h with
  | tag h hs _ _ => exact .tag h hs
  | anchor h _ _ => exact .anchor h
  | alias h ht _ _ _ => exact .alias h ht
  | single h hn ht => exact .single h hn ht
  | double h ht => exact .double h ht
  | seq h hs ht => exact .seq h hs ht
  | map h hs ht => exact .map h hs ht

def key_productive_erase {key q r : SurfPos} (h : KeyProductive key q r) :
    GrammarLayoutKeyProgram.KeyProductive q r := by
  cases h with
  | ordinary h hline hb => exact .ordinary h.erase hline hb
  | plain h hf => exact .plain h hf

end L4YAML.Tests.Guards.GrammarBlockPropertyKeyProgram
