module
public import L4YAML.Proofs.GrammarEquivalence.GrammarLayoutKeyProgram
public import L4YAML.Proofs.GrammarEquivalence.GrammarJournalSchedule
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
namespace L4YAML.Tests.Guards.GrammarJournalKeyProgram

inductive KeyOrdinary : SurfPos → SurfPos → List Event → Prop where
  | tag {q r} : SCNsTagProperty q r → TagStop r → KeyOrdinary q r (tagEvents (span q r))
  | anchor {q r} : SCNsAnchorProperty q r → KeyOrdinary q r (anchorEvents (span q r))
  | alias {q r} : SCNsAliasNode q r → TrailingEnd r → KeyOrdinary q r (aliasEvents (span q r))
  | single {q r} : SCSingleQuoted 0 .blockKey q r → NotQuote r → TrailingEnd r → KeyOrdinary q r []
  | double {q r} : SCDoubleQuoted 0 .blockKey q r → TrailingEnd r → KeyOrdinary q r []
  | seq {q r ev} : TFlowSequence 0 .blockKey q r ev → SafeEnd r → TrailingEnd r → KeyOrdinary q r ev
  | map {q r ev} : TFlowMapping 0 .blockKey q r ev → SafeEnd r → TrailingEnd r → KeyOrdinary q r ev

lemma KeyOrdinary.source {q r : SurfPos} {ev : List Event} (h : KeyOrdinary q r ev) : Ordinary q r := by
  cases h with
  | tag h hs => exact .tag h hs
  | anchor h => exact .anchor h
  | alias h ht => exact .alias h ht
  | single h hn ht => exact .singleQuote h hn ht
  | double h ht => exact .doubleQuote h ht
  | seq h hs ht => exact .flowSeq h rfl hs ht
  | map h hs ht => exact .flowMap h rfl hs ht

/-- The actual original implicit-key subprogram can contain only inline
    trivia, original key plain, properties/aliases/quotes or a genuine
    original flow collection. No block node/indicator or license grant can
    occur while the enclosing implicit key is open. -/
inductive KeyAtom : SurfPos → SurfPos → List Event → Prop where
  | trivia {q r} : LineSpan q r → skipSep q=skipSep r → KeyAtom q r []
  | ordinary {q r ev} : KeyOrdinary q r ev → LineSpan q r → HashBoundary r → KeyAtom q r ev
  | plain {q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → KeyAtom q r []

inductive KeyProgram : SurfPos → SurfPos → List Event → Prop where
  | nil (q : SurfPos) : KeyProgram q q []
  | cons {q r f : SurfPos} {ev ev2 : List Event} : KeyAtom q r ev → KeyProgram r f ev2 → KeyProgram q f (ev++ev2)

lemma key_single {q r : SurfPos} {ev : List Event} (h : KeyAtom q r ev) : KeyProgram q r ev := by
  simpa using KeyProgram.cons h (.nil r)
lemma key_join {q r f : SurfPos} {ev ev2 : List Event} (h : KeyProgram q r ev) (h' : KeyProgram r f ev2) : KeyProgram q f (ev++ev2) := by
  induction h with
  | nil => exact h'
  | cons h ht ih => simpa [List.append_assoc] using KeyProgram.cons h (ih h')
lemma key_join_quiet {q r f : SurfPos} {ev : List Event} (h : KeyProgram q r ev) (h' : KeyProgram r f []) : KeyProgram q f ev := by
  simpa using key_join h h'
lemma key_sep {q r : SurfPos} (h : SSeparate 0 .blockKey q r) : KeyProgram q r [] :=
  key_single (.trivia (sep (.inl rfl) h) (sepInLine_skip h))
lemma key_inline {q r : SurfPos} (h : GOpt SSeparateInLine q r) : KeyProgram q r [] := by
  cases h with
  | none => exact .nil _
  | some _ hs => exact key_sep hs

lemma key_properties {q r : SurfPos} {ev : List Event}
    (h : TCNsProperties 0 .blockKey q r ev) (he : SafeEnd r) (hb : HashBoundary r) : KeyProgram q r ev := by
  cases h with
  | tagFirst _ _ _ _ _ ht hh =>
    cases hh with
    | none => simp only [ht.2,List.append_nil]; exact key_single (.ordinary (.tag ht.1 (safeTag ht.1 he)) (tag ht.1) hb)
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ha =>
        simp only [ht.2,hs.2,ha.2,List.nil_append]; exact key_join (key_single (.ordinary (.tag ht.1 (safeTag ht.1 (safeSep hs.1))) (tag ht.1) (hash_sep hs.1)))
          (key_join (key_sep hs.1) (key_single (.ordinary (.anchor ha.1) (anchor ha.1) hb)))
  | anchorFirst _ _ _ _ _ ha hh =>
    cases hh with
    | none => simp only [ha.2,List.append_nil]; exact key_single (.ordinary (.anchor ha.1) (anchor ha.1) hb)
    | some _ _ _ hh =>
      cases hh with
      | mk _ _ _ _ _ hs ht =>
        simp only [ha.2,hs.2,ht.2,List.nil_append]; exact key_join (key_single (.ordinary (.anchor ha.1) (anchor ha.1) (hash_sep hs.1)))
          (key_join (key_sep hs.1) (key_single (.ordinary (.tag ht.1 (safeTag ht.1 he)) (tag ht.1) hb)))

lemma key_content_program {q r : SurfPos} {ev : List Event}
    (h : TFlowContent 0 .blockKey q r ev) (hf : KeyFollow r) : KeyProgram q r ev := by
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
    (h : TFlowNode 0 .blockKey q r ev) (hf : KeyFollow r) : KeyProgram q r ev := by
  cases h with
  | alias _ _ _ _ _ h =>
    rw [h.2]; exact key_single (.ordinary (.alias h.1 (keyfollow_trailing hf)) (alias h.1) (hash_keyFollow hf))
  | content _ _ _ _ _ h => exact key_content_program h hf
  | propsContent _ _ _ _ _ _ _ _ hp hs _ h =>
    exact key_join (key_properties hp (safeSep hs) (hash_sep hs)) (key_join (key_sep hs) (key_content_program h hf))
  | propsEmpty _ _ _ _ _ hp =>
    obtain ⟨land,hh,hc⟩ := hf
    obtain ⟨xs,col,rfl,_⟩ := colonAt_shape hc
    exact key_properties hp (safeOptInline hh (safeColon (.mk xs col))) (hash_optInline hh (hash_safeColon (.mk xs col)))

lemma original_key_program {q r : SurfPos} {ev : List Event}
    (h : TImplicitKey q r ev) (hc : colonAt r=true) : KeyProgram q r ev := by
  cases h with
  | yamlKey _ _ _ hp hs => exact key_join (key_single (.plain hp ⟨_,hs,hc⟩)) (key_inline hs)
  | jsonKey _ _ _ _ hp hs => exact key_join_quiet (key_flow_program hp ⟨_,hs,hc⟩) (key_inline hs)

lemma key_atom_line {q r : SurfPos} {ev : List Event} (h : KeyAtom q r ev) : LineSpan q r := by
  cases h with
  | trivia hs _ => exact hs
  | ordinary _ hs _ => exact hs
  | plain h _ => exact plain_one h

lemma key_program_line {q r : SurfPos} {ev : List Event} (h : KeyProgram q r ev) : LineSpan q r := by
  induction h with
  | nil => exact .refl _
  | cons h _ ih => exact (key_atom_line h).trans ih

inductive KeyProductive : SurfPos → SurfPos → List Event → Prop where
  | ordinary {q r ev} : KeyOrdinary q r ev → LineSpan q r → HashBoundary r → KeyProductive q r ev
  | plain {q r} : SNsPlainOneLine .blockKey q r → KeyFollow r → KeyProductive q r []

lemma KeyProductive.line {q r : SurfPos} {ev : List Event} (h : KeyProductive q r ev) : LineSpan q r := by
  cases h with | ordinary _ h _ => exact h | plain h _ => exact plain_one h

/-- A key's original line span and source-specific native license stay
    aligned while inline zero-token trivia is removed. -/
lemma key_next {i : String} {s : ScannerState} {A : Warrant} {key q f : SurfPos} {ev : List Event}
    (h : KeyProgram q f ev) (hb : AtBoundary i s A q) (hl : LineSpan key q) :
    (AtBoundary i s A f ∧ LineSpan key f ∧ ev=[]) ∨
      ∃ a b now later, AtBoundary i s A a ∧ LineSpan key a ∧ ev=now++later ∧ KeyProductive a b now ∧ KeyProgram b f later := by
  induction h with
  | nil => exact .inl ⟨hb,hl,rfl⟩
  | @cons q r f ev1 ev2 h1 ht ih =>
    cases h1 with
    | trivia hs he => exact ih (hb.trivia he) (hl.trans hs)
    | ordinary ho hs hr => exact .inr ⟨q,r,ev1,ev2,hb,hl,rfl,.ordinary ho hs hr,ht⟩
    | plain hg hf => exact .inr ⟨q,r,[],ev2,hb,hl,rfl,.plain hg hf,ht⟩


lemma key_suffix {q r : SurfPos} {ev : List Event} (h : KeyProgram q r ev) : r.chars <:+ q.chars :=
  (key_program_line h).suffix


lemma KeyProductive.source {q r : SurfPos} {ev : List Event} {A : Warrant} (h : KeyProductive q r ev) : Productive A A q r := by
  cases h with
  | ordinary h _ _ => exact .ordinary h.source
  | plain h hf => exact .keyPlain h hf

lemma key_productive_erase {q r : SurfPos} {ev : List Event} (h : KeyProductive q r ev) :
    GrammarLayoutKeyProgram.KeyProductive q r := by
  cases h with
  | plain h hf => exact .plain h hf
  | ordinary ho hline hb =>
    cases ho with
    | tag h hs => exact .ordinary (.tag h hs) hline hb
    | anchor h => exact .ordinary (.anchor h) hline hb
    | alias h ht => exact .ordinary (.alias h ht) hline hb
    | single h hn ht => exact .ordinary (.single h hn ht) hline hb
    | double h ht => exact .ordinary (.double h ht) hline hb
    | seq h hs ht => exact .ordinary (.seq h hs ht) hline hb
    | map h hs ht => exact .ordinary (.map h hs ht) hline hb

lemma key_program_erase {q r : SurfPos} {ev : List Event} (h : KeyProgram q r ev) :
    GrammarLayoutKeyProgram.KeyProgram q r := by
  induction h with
  | nil => exact .nil _
  | cons h _ ih =>
    cases h with
    | trivia hl hs => exact .cons _ _ _ (.trivia hl hs) ih
    | plain hg hf => exact .cons _ _ _ (.plain hg hf) ih
    | ordinary ho hline hb =>
      cases ho with
      | tag h hs => exact .cons _ _ _ (.ordinary (.tag h hs) hline hb) ih
      | anchor h => exact .cons _ _ _ (.ordinary (.anchor h) hline hb) ih
      | alias h ht => exact .cons _ _ _ (.ordinary (.alias h ht) hline hb) ih
      | single h hn ht => exact .cons _ _ _ (.ordinary (.single h hn ht) hline hb) ih
      | double h ht => exact .cons _ _ _ (.ordinary (.double h ht) hline hb) ih
      | seq h hs ht => exact .cons _ _ _ (.ordinary (.seq h hs ht) hline hb) ih
      | map h hs ht => exact .cons _ _ _ (.ordinary (.map h hs ht) hline hb) ih

end L4YAML.Tests.Guards.GrammarJournalKeyProgram
