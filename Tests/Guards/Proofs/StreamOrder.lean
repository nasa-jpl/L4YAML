import L4YAML.Parser.Composition
import L4YAML.Proofs.Serialization.TokenEvents

/-! Nine collisions, seven raw stream edits and a one-input separating set.
The order contract fixes the scanner, document reader and composition.
The fixtures use native evaluation. The general order proof does not. -/
namespace Tests.Guards.StreamOrder

open L4YAML L4YAML.TokenParser
namespace Content

abbrev Docs := Array YamlDocument
abbrev Result := Except ScanError Docs

/-- A trace of individual document recognitions, with no output accumulator.
The document recognizer remains a parameter, not a claim of grammar adequacy. -/
abbrev ReaderFn := ParseState → Except ScanError (YamlDocument × ParseState)

def readings (readDoc : ReaderFn) (p : ParseState) (s : StreamState) :
    Nat → Option (List YamlDocument)
  | 0 => some []
  | n+1 =>
    match p.peek? with
    | some .streamEnd => some []
    | none => some []
    | some .documentEnd =>
      readings readDoc (p.tryConsume .documentEnd).2 .afterDocumentEnd n
    | some t =>
      if !s.validNextToken t then none else
      match readDoc p with
      | .error _ => none
      | .ok (d, q) =>
        let (c, r) := ({ q with anchors := #[], anchorIndex := .empty, declaredAnchors := #[], declaredIndex := .empty, nodePositions := #[], currentPath := #[] } : ParseState).tryConsume .documentEnd
        if r.pos == p.pos then none else
        (readings readDoc r (if c then .afterDocumentEnd else .afterDocument) n).map (d :: ·)

/-- All suffixes, including exhausted fuel. This statement alone does not
rule out exhaustion or prove the per-document interpretation. -/
lemma order (n : Nat) (p : ParseState) (s : StreamState) (acc out : Docs)
    (h : parseStreamLoop p acc s n = .ok out) :
    ∃ ds, readings parseDocument p s n = some ds ∧ out.toList = acc.toList ++ ds := by
  induction n generalizing p s acc with
  | zero =>
    simp [parseStreamLoop] at h
    subst out
    exact ⟨[], rfl, by simp⟩
  | succ n ih =>
    rw [parseStreamLoop] at h
    rw [readings]
    split at h
    · simp_all
    · simp_all
    · rename_i he
      simp only [he]
      exact ih _ _ _ h
    · rename_i t hn hd he
      split
      · rename_i h1
        exact (hn (Option.some.inj (he.symm.trans h1))).elim
      · rename_i h1
        simp [he] at h1
      · rename_i h1
        exact (hd (Option.some.inj (he.symm.trans h1))).elim
      rename_i u _ _ hu
      have eq : u = t := Option.some.inj (hu.symm.trans he)
      subst u
      split at h
      · contradiction
      · rename_i hv
        rw [ite_eq_right hv]
        split at h
        · contradiction
        · rename_i d q hr
          simp only [hr]
          try dsimp only at h
          split at h
          · contradiction
          · rename_i hp
            obtain ⟨ds, hs, hout⟩ := ih _ _ _ h
            refine ⟨d :: ds, ?_, by simpa using hout⟩
            exact Eq.trans (ite_eq_right hp) (congrArg (Option.map (fun z => d :: z)) hs)

/-- All ordinary scalar tokens, for every fuel, style and property context. -/
lemma scalar_payload (p : ParseState) (fuel : Nat) (props : NodeProperties)
    (se : Bool) (c : String) (style : ScalarStyle)
    (h : p.peek? = some (.scalar c style)) :
    parseNodeContent p fuel props se =
      .ok (.scalar { content := c, style, tag := props.tag, anchor := props.anchor }, p.advance) := by
  rw [parseNodeContent, h] <;> rfl

def start (ts : Array (Positioned YamlToken)) : Except ScanError ParseState :=
  ({tokens := ts, trackPositions := false} : ParseState).expect
    .streamStart "STREAM-START"

/-- Exact public output from the ordered document readings. This is a
stream-layer theorem. Scanner, individual documents and compose are shared. -/
lemma public_order (x : String) (out : Docs) (h : parseYaml x = .ok out) :
    ∃ ts p ds, Scanner.scanFiltered x = .ok ts ∧ start ts = .ok p ∧
      readings parseDocument p .initial ts.size = some ds ∧
      out.toList = ds.map YamlDocument.compose := by
  cases hs : Scanner.scanFiltered x with
  | error e => simp [parseYaml, parseYamlRaw, hs] at h
  | ok ts =>
    cases hr : parseStream ts with
    | error e => simp [parseYaml, parseYamlRaw, hs, hr] at h
    | ok raw =>
      simp [parseYaml, parseYamlRaw, hs, hr] at h
      subst out
      change (start ts >>= fun p => parseStreamLoop p #[] .initial ts.size) = .ok raw at hr
      cases hp : start ts with
      | error e => rw [hp] at hr; contradiction
      | ok p =>
        rw [hp] at hr
        change parseStreamLoop p #[] .initial ts.size = .ok raw at hr
        obtain ⟨ds,hd,ho⟩ := order _ _ _ _ _ hr
        exact ⟨ts,p,ds,rfl,hp,hd,by simp [ho]⟩

end Content

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.Serialization.TokenEvents
open L4YAML.Proofs.Serialization.SerializationWellFormed
namespace Probe
abbrev Docs := Array YamlDocument
abbrev Result := Except ScanError Docs
def events (x : String) : Option (List Event) :=
  match scanFiltered x with
  | .error _ => none
  | .ok ts => some (tokenEvents ts)

def roots (r : Result) : Option (List YamlValue) :=
  match r with
  | .error _ => none
  | .ok ds => some (ds.toList.map YamlDocument.value)

def collision (x y : String) : Bool :=
  (events x).isSome && events x == events y &&
  (roots (parseYaml x)).isSome && (roots (parseYaml y)).isSome &&
  roots (parseYaml x) != roots (parseYaml y)

def pairs := [
  ("a","b"), ("[]","{}"), ("[a,b]","[b,a]"),
  ("[[a],b]","[a,[b]]"), ("{a: b}","{b: a}"),
  ("!red a","!blue a"), ("[&a x,*a]","[&a y,*a]"),
  ("a","'a'"), ("--- a\n--- b","--- b\n--- a")]

#guard pairs.all fun (x,y) => collision x y

/-- Mutate within the successful stream reader, before composition.
Only select, reorder or repeat existing documents. -/
def alter (f : Docs → Docs) (ds : Docs) : Docs :=
  if ds.size ≤ 1 then ds else f ds

def changed (f : Docs → Docs) (r : Result) : Result :=
  match r with
  | .error e => .error e
  | .ok ds => .ok ((alter f ds).map YamlDocument.compose)

lemma success (f : Docs → Docs) (x : String) :
    (∃ ds, changed f (parseYamlRaw x) = .ok ds) ↔ (∃ ds, parseYaml x = .ok ds) := by
  cases h : parseYamlRaw x <;> simp [parseYaml, h, changed]

lemma singleton (f : Docs → Docs) (x : String) (ds : Docs)
    (h : parseYaml x = .ok ds) (hs : ds.size = 1) :
    changed f (parseYamlRaw x) = .ok ds := by
  cases hr : parseYamlRaw x with
  | error e => simp [parseYaml, hr] at h
  | ok raw =>
    simp [parseYaml, hr] at h
    subst ds
    simp only [Array.size_map] at hs
    simp [changed, alter, hs]

/-- The six nonidentity selections of length 0, 1 or 2 from
two documents, plus duplication of the whole stream in place of
the identity. No comparison or equality on documents is required. -/
inductive Edit where
  | erase | first | second | swap | twice | repeatFirst | repeatSecond

def select (e : Edit) (ds : Docs) : Docs :=
  match ds.toList with
  | [a,b] =>
    match e with
    | .erase => #[]
    | .first => #[a]
    | .second => #[b]
    | .swap => #[b,a]
    | .twice => #[a,b,a,b]
    | .repeatFirst => #[a,a]
    | .repeatSecond => #[b,b]
  | _ => ds

def edits : List (Docs → Docs) :=
  [select .erase, select .first, select .second, select .swap,
   select .twice, select .repeatFirst, select .repeatSecond]

/-- Transfers every per-document postcondition, before or after
composition, including predicates depending on the original input. -/
lemma per_document (e : Edit) (ds : Docs) (P : YamlDocument → Prop)
    (h : ∀ d ∈ ds.toList, P d) :
    ∀ d ∈ (alter (select e) ds).toList, P d := by
  unfold alter
  split
  · exact h
  · unfold select
    split
    · rename_i a b hab
      rw [hab] at h
      simp at h
      cases e <;> simp [h.1, h.2]
    · exact h

def sample := "--- a\n--- b"
def expected := some [YamlValue.plainScalar "a", YamlValue.plainScalar "b"]
#guard roots (parseYaml sample) == expected
#guard edits.all fun f => roots (changed f (parseYamlRaw sample)) != expected

/-- A single content requirement, independent of the parser, for the
two-document fixture. The test of each edit here uses native evaluation.
The universal rejection step below uses only list membership. -/
def agrees (r : Result) : Bool := roots r == expected

lemma all_rejected
    (checked : edits.all (fun f => !(agrees (changed f (parseYamlRaw sample)))) = true)
    (f : Docs → Docs) (hf : f ∈ edits) :
    ¬ agrees (changed f (parseYamlRaw sample)) = true := by
  have h := List.all_eq_true.mp checked f hf
  simpa using h

/-- The two literal documents are specified by hand. This regression
certificate is intentionally outside the upstream library axiom budget. -/
lemma fixture : agrees (parseYaml sample) = true ∧
    ∀ f ∈ edits, ¬ agrees (changed f (parseYamlRaw sample)) = true := by
  have checked : agrees (parseYaml sample) = true ∧
      edits.all (fun f => !(agrees (changed f (parseYamlRaw sample)))) = true := by
    native_decide
  exact ⟨checked.1, all_rejected checked.2⟩

/-- Seven edits and the unmodified parser. Project only the ordered strings
of a scalar-only output on the selected test. -/
def trial (i : Fin 8) (x : String) : Result :=
  match i.val with
  | 0 => parseYaml x
  | 1 => changed (select .erase) (parseYamlRaw x)
  | 2 => changed (select .first) (parseYamlRaw x)
  | 3 => changed (select .second) (parseYamlRaw x)
  | 4 => changed (select .swap) (parseYamlRaw x)
  | 5 => changed (select .twice) (parseYamlRaw x)
  | 6 => changed (select .repeatFirst) (parseYamlRaw x)
  | _ => changed (select .repeatSecond) (parseYamlRaw x)

def view (r : Result) : Option (List String) :=
  (roots r).bind fun vs => vs.mapM fun
    | .scalar s => some s.content
    | _ => none

lemma identify : ∀ i j : Fin 8, view (trial i sample) = view (trial j sample) → i = j := by
  native_decide

/-- An exact test basis relative to this finite population, even though
the comparison on the right ranges over all strings and full results. -/
lemma terminal (i j : Fin 8) :
    view (trial i sample) = view (trial j sample) ↔ ∀ x, trial i x = trial j x := by
  constructor
  · intro h
    rw [identify i j h]
    exact fun _ => rfl
  · intro h
    rw [h sample]

lemma empty_not_exact :
    ¬ ∀ i j : Fin 8, (∀ x ∈ ([] : List String), view (trial i x) = view (trial j x)) →
      ∀ x, trial i x = trial j x := by
  intro h
  have e := (terminal 0 1).mpr (h 0 1 (by simp))
  exact (by decide : (0 : Fin 8) ≠ 1) (identify _ _ e)

def accepts (x : String) := (parseYaml x).isOk
end Probe

namespace Census
open L4YAML L4YAML.TokenParser Probe

/-- This independently checks stream assembly, holding the lower layers fixed. -/
def Ordered (candidate : String → Result) : Prop :=
  ∀ x out, candidate x = .ok out →
    ∃ ts p ds, Scanner.scanFiltered x = .ok ts ∧ Content.start ts = .ok p ∧
      Content.readings parseDocument p .initial ts.size = some ds ∧
      out.toList = ds.map YamlDocument.compose

lemma original : Ordered parseYaml := Content.public_order

lemma separates (candidate : String → Result) (hc : Ordered candidate)
    (x : String) (a b : Docs) (ha : parseYaml x = .ok a) (hb : candidate x = .ok b) :
    a.toList = b.toList := by
  obtain ⟨t,p,d,ht,hp,hd,ea⟩ := original x a ha
  obtain ⟨u,q,e,hu,hq,he,eb⟩ := hc x b hb
  have tu := Except.ok.inj (ht.symm.trans hu)
  subst u
  have pq := Except.ok.inj (hp.symm.trans hq)
  subst q
  have de := Option.some.inj (hd.symm.trans he)
  subst e
  exact ea.trans eb.symm

lemma rejects_all (f : Docs → Docs) (hf : f ∈ edits) :
    ¬ Ordered (fun x => changed f (parseYamlRaw x)) := by
  intro hc
  have good := fixture.1
  cases ha : parseYaml sample with
  | error err => simp [agrees, ha, roots, expected] at good
  | ok a =>
    obtain ⟨b,hb⟩ := (success f sample).mpr ⟨a,ha⟩
    have eq := separates _ hc sample a b ha hb
    apply fixture.2 f hf
    unfold agrees roots at good ⊢
    rw [ha] at good
    rw [hb]
    simp only [eq] at good
    exact good

end Census
end Tests.Guards.StreamOrder
