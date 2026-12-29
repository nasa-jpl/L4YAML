module

public import Tests.AdversarialInstantiation.OwedSideRows
public meta import Tests.AdversarialInstantiation.OwedSideRows

/-! Item 1025, pricing: what `Tests.TraceEnum.tImplicitKey` lists where the stated `KeySavedE` and `KeyStop` ask for
an implicit key, and the first completeness statement on the mirror's own names.  `Candidate` is stated, not
proved.  The rows evaluate the candidate's own conclusion constant; no lemma ties the mirror to the grammar. -/
@[expose] public section

namespace Tests.AdversarialInstantiation.P1025R
open L4YAML L4YAML.Scanner L4YAML.Surface L4YAML.CharPredicates L4YAML.Proofs.Serialization.TraceOf Tests.TraceEnum
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Tests.Guards.OwedStatement L4YAML.Tests.Guards.OwedStepSplit
open Tests.AdversarialInstantiation.P930 (steps)
open Tests.AdversarialInstantiation.P1021R (sel at_)
open Tests.AdversarialInstantiation

/-- the first slice as it compiles: the mirror lists every implicit key the grammar reads -/
def Candidate : Prop := ∀ q u e, TImplicitKey q u e → (u, e) ∈ tImplicitKey q
/-- the part of it the plain steps ask: a key that is a one-line plain scalar, on functions that are not `partial`
but for `gstar` -/
def CandidatePlain : Prop := ∀ q u, SNsPlainOneLine .blockKey q u → u ∈ sPlainOneLine .blockKey q

/-- the conclusion of `Candidate` at one triple, by propositional equality of the position's two fields -/
def lists (q u : SurfPos) (e : List Event) : Bool :=
  (tImplicitKey q).any fun (u', e') => u'.chars == u.chars && u'.col == u.col && e' == e

lemma safe_a : isNsPlainSafe .blockKey 'a' := by
  simp [isNsPlainSafe, isNsChar, isLineBreakProp, isWhiteSpaceProp, isPrintableProp, isLineFeedProp,
    isCarriageReturnProp, isSpaceProp, isTabProp]
lemma safe_colon : isNsPlainSafe .blockKey ':' := by
  simp [isNsPlainSafe, isNsChar, isLineBreakProp, isWhiteSpaceProp, isPrintableProp, isLineFeedProp,
    isCarriageReturnProp, isSpaceProp, isTabProp]
/-- the key `a` in front of anything -/
lemma key_a (r : List Char) : TImplicitKey ⟨'a' :: r, 0⟩ ⟨r, 1⟩ [] :=
  .yamlKey _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'a' _ 0 safe_a (by simp [isIndicatorProp])) (.nil _)) (.none _)
/-- the key `a` and the blank behind it -/
lemma key_a_blank (r : List Char) : TImplicitKey ⟨'a' :: ' ' :: r, 0⟩ ⟨r, 2⟩ [] :=
  .yamlKey _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'a' _ 0 safe_a (by simp [isIndicatorProp])) (.nil _))
    (.some _ _ (.whites _ _ (.mk _ _ _ (.space _ _) (.nil _))))
/-- the key `a a` -/
lemma key_a_a (r : List Char) : TImplicitKey ⟨'a' :: ' ' :: 'a' :: r, 0⟩ ⟨r, 3⟩ [] :=
  .yamlKey _ _ _ (.mk _ _ _ _ (.nonIndicator _ 'a' _ 0 safe_a (by simp [isIndicatorProp]))
    (.cons _ _ _ (.mk _ _ _ _ (.cons _ _ _ (.space _ _) (.nil _)) (.safe _ 'a' _ _ safe_a (by decide) (by decide))) (.nil _)))
    (.none _)
/-- the key `:` of `::` -/
lemma key_colon (r : List Char) : TImplicitKey ⟨':' :: ':' :: r, 0⟩ ⟨':' :: r, 1⟩ [] :=
  .yamlKey _ _ _ (.mk _ _ _ _ (.colonSafe _ ':' _ 0 safe_colon) (.nil _)) (.none _)

/-- the nine inputs the candidate is read on from their start: `P1021.pairs` and the empty input -/
def inputs : List String := [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::", ""]
/-- per input, what the mirror lists from its start: `(characters left, column, events)` -/
def listed (i : String) : List (Nat × Nat × Nat) :=
  (tImplicitKey ⟨i.toList, 0⟩).map fun (u, e) => (u.chars.length, u.col, e.length)
/-- the eight derivations above, each asked of the mirror's list -/
def held : List Bool :=
  [lists ⟨"::".toList, 0⟩ ⟨[':'], 1⟩ [], lists ⟨"a\na".toList, 0⟩ ⟨"\na".toList, 1⟩ [],
   lists ⟨"a a".toList, 0⟩ ⟨" a".toList, 1⟩ [], lists ⟨"a a".toList, 0⟩ ⟨['a'], 2⟩ [], lists ⟨"a a".toList, 0⟩ ⟨[], 3⟩ [],
   lists ⟨"a".toList, 0⟩ ⟨[], 1⟩ [], lists ⟨"a ".toList, 0⟩ ⟨[' '], 1⟩ [], lists ⟨"a ".toList, 0⟩ ⟨[], 2⟩ []]

/-- a key the mirror lists from `q` that stands in front of a `:` with a blank, a break or the end behind it: what
`KeySavedE` and `KeyStop` quantify over -/
def keysE (q : SurfPos) : List SurfPos :=
  ((tImplicitKey q).map (·.1)).filter fun u => u.chars.head? == some ':' && P1015R.ends (u.chars.drop 1)
/-- the list the plain half alone gives -/
def plainKeys (q : SurfPos) : List (SurfPos × List Event) := bindT (lift (sPlain 0 .blockKey) q) (lift (gopt sSepInLine))
def same (a b : List (SurfPos × List Event)) : Bool := a.all b.contains && b.all a.contains

def cols : Nat := 8
/-- rows members then non-members, at the steps `plain: KeySavedE` is asked.  Columns: 0 steps asked; 1 the column
false; 2 the column false and no such key listed (completeness alone gives the stated `KeySavedE` there); 3 the
column false and such a key listed (a refutation, if the listed key is the grammar's: the soundness half);
4 no such key listed (the same for `KeyStop`); 5 such a key listed and the scanner's stop not in front of it, blanks
aside (`KeyStop` false, with soundness); 6 the content character opens a property, an alias or a quoted or flow
node; 7 the mirror's list is not its plain half's. -/
def row (rows : List String) : List (List Nat) × List String := Id.run do
  let mut t : Array (Array Nat) := Array.replicate 2 (Array.replicate cols 0)
  let mut w : Array String := Array.replicate cols ""
  for i in rows do
    let mem := !(traces i).isEmpty
    for (s, s') in (steps i).1 do
      if let .ok (some (p, c)) := scanNextToken_preprocess s then
        if s.flowLevel == 0 && (propsOf s).isEmpty && sel .plain p c s' then
          let q := at_ i s
          let ks := keysE q
          let saved := P1019R.savedB i s s'
          let fs := [true, !saved, !saved && ks.isEmpty, !saved && !ks.isEmpty, ks.isEmpty,
            ks.any fun u => !(gopt sSepInLine (surf i s')).contains u,
            q.chars.head?.any fun h => "&*!\"'[{".toList.contains h, !same (tImplicitKey q) (plainKeys q)]
          t := t.modify (if mem then 0 else 1) fun x => x.zipWith (fun n (b : Bool) => n + b.toNat) fs.toArray
          for (b, k) in fs.zip (List.range cols) do
            if b && k ≥ 1 && (w[k]! == "" || i.length < (w[k]!).length) then w := w.set! k i
  return (t.toList.map (·.toList), w.toList)

/-- `mirrortiesweep POP K POP K …`: one table per population, in one process -/
def main (args : List String) : IO Unit := do
  for j in List.range (args.length / 2) do
    let pop := P1015R.popOf (args.getD (2 * j + 1) "0").toNat! (args.getD (2 * j) "new")
    let rs := ((P941.parts pop 64).map fun x => Task.spawn fun _ => row x).map (·.get)
    let r := (rs.map (·.1)).foldl (List.zipWith (List.zipWith (· + ·))) (List.replicate 2 (List.replicate cols 0))
    let w := (rs.map (·.2)).foldl (List.zipWith fun a b => if a == "" || (b != "" && b.length < a.length) then b else a)
      (List.replicate cols "")
    IO.println s!"mirrortie {(args.drop (2 * j)).take 2} {pop.length} inputs: members {r.getD 0 []}, non-members {r.getD 1 []}; shortest {w.map String.quote}"
end Tests.AdversarialInstantiation.P1025R
