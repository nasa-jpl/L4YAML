/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import L4YAML

/-!
# Trace enumerator (Rule 2 instrument for the `verdict` leg)

`traces input` lists every `ev` the annotated grammar `TLYamlStream` admits on
`input`, by brute force: each production of `L4YAML/Surface/*` and
`L4YAML/Proofs/Serialization/TraceOf/*` is mirrored as a function from a
position to the list of all its end positions (with the events, where the
production carries any).

It is a SEARCH instrument and proves nothing: the mirror is hand-written and
no soundness or completeness lemma ties it to `TraceOf`.  A trace it reports is
a candidate to confirm in Lean (`Tests/Guards/Proofs/TraceOfBlockAmbiguity.lean`
is where confirmed ones live); an empty search is not a proof of uniqueness.
The side conditions (`TopTabOk`, `BlockQuestionAt`, `BlockExplicitValueAt`, `NoTabAt`, `LaterColonOk`,
`SForbiddenFree`) and the leaf events (`tagEvents`, `anchorEvents`,
`aliasEvents`, `declaredHandle`) are the library's own definitions, not copies.

Existential indentations (`m` of `[183]`, `[187]`, `[185]`, `[170]`, `[174]`)
range over `0 … input length + 1`: an `s-indent(k)` needs `k` spaces, and
`[173]` at an index past the input's length reads the same at every index.
-/

set_option autoImplicit false

namespace Tests.TraceEnum

public section

open L4YAML L4YAML.Surface L4YAML.CharPredicates
open L4YAML.Proofs.Serialization
open L4YAML.Proofs.Serialization.SerializationWellFormed
open L4YAML.Proofs.Serialization.TraceOf
open L4YAML.Proofs.Serialization.EventsOf (declaredHandle)

/-- Positions of one input are suffixes of it, so length and column identify one. -/
instance : BEq SurfPos := ⟨fun a b => a.chars.length == b.chars.length && a.col == b.col⟩

abbrev R := SurfPos → List SurfPos
abbrev T := SurfPos → List (SurfPos × List Event)

instance (c : Char) : Decidable (isNbChar c) := by unfold isNbChar; infer_instance
instance (c : Char) : Decidable (isNsChar c) := by unfold isNsChar; infer_instance
instance (c : Char) : Decidable (isNsDecDigit c) := by unfold isNsDecDigit; infer_instance
instance (c : Char) : Decidable (isNsHexDigit c) := by unfold isNsHexDigit; infer_instance
instance (c : Char) : Decidable (isNsAnchorChar c) := by unfold isNsAnchorChar; infer_instance
instance (c : Char) : Decidable (isCommentTextChar c) := by
  unfold isCommentTextChar; infer_instance
instance (c : YamlContext) (ch : Char) : Decidable (isNsPlainSafe c ch) := by
  unfold isNsPlainSafe; cases c <;> infer_instance

/-! ## Combinators -/

def gseq (p q : R) : R := fun s => ((p s).flatMap q).eraseDups
def galt (p q : R) : R := fun s => (p s ++ q s).eraseDups
def gopt (p : R) : R := fun s => (s :: p s).eraseDups

partial def gstarGo (p : R) (frontier seen : List SurfPos) : List SurfPos :=
  let next := ((frontier.flatMap p).eraseDups).filter (fun x => !seen.contains x)
  if next.isEmpty then seen else gstarGo p next (seen ++ next)

def gstar (p : R) : R := fun s => gstarGo p [s] [s]
def gplus (p : R) : R := gseq p (gstar p)
def gnot (p : R) (s : SurfPos) : Bool := (p s).isEmpty

def gchar (f : Char → Bool) : R
  | ⟨c :: rest, col⟩ => if f c then [⟨rest, col + 1⟩] else []
  | _ => []

def glit (ch : Char) : R := gchar (· == ch)

def lift (p : R) : T := fun s => (p s).map (·, [])
def tseq (p q : T) : T := fun s =>
  ((p s).flatMap fun (s₁, e₁) => (q s₁).map fun (s₂, e₂) => (s₂, e₁ ++ e₂)).eraseDups
def talt (p q : T) : T := fun s => (p s ++ q s).eraseDups
def topt (p : T) : T := fun s => ((s, []) :: p s).eraseDups

partial def tstarGo (p : T) (frontier seen : List (SurfPos × List Event)) :
    List (SurfPos × List Event) :=
  let step := frontier.flatMap fun (s₁, e₁) => (p s₁).map fun (s₂, e₂) => (s₂, e₁ ++ e₂)
  let next := step.eraseDups.filter (fun x => !seen.contains x)
  if next.isEmpty then seen else tstarGo p next (seen ++ next)

def tstar (p : T) : T := fun s => tstarGo p [(s, [])] [(s, [])]
def tplus (p : T) : T := tseq p (tstar p)

/-! ## `Surface/Basic.lean` -/

def sBreak : R
  | ⟨'\r' :: '\n' :: rest, _⟩ => [⟨rest, 0⟩, ⟨'\n' :: rest, 0⟩]
  | ⟨'\r' :: rest, _⟩ => [⟨rest, 0⟩]
  | ⟨'\n' :: rest, _⟩ => [⟨rest, 0⟩]
  | _ => []

def sBComment : R := fun s => sBreak s ++ (if s.chars.isEmpty then [s] else [])
def sWhite : R := gchar (fun c => c == ' ' || c == '\t')
def sNbChar : R := gchar (fun c => decide (isNbChar c))
def sNsChar : R := gchar (fun c => decide (isNsChar c))
def sCommentChar : R := gchar (fun c => decide (isCommentTextChar c))

def sIndent : Nat → R
  | 0, s => [s]
  | n + 1, ⟨' ' :: rest, col⟩ => sIndent n ⟨rest, col + 1⟩
  | _ + 1, _ => []

def sIndentLt (n : Nat) : R := fun s => ((List.range n).flatMap (sIndent · s)).eraseDups
def sIndentLe (n : Nat) : R := sIndentLt (n + 1)

def sSepInLine : R := fun s => gplus sWhite s ++ (if s.col == 0 then [s] else [])
def sFlowLinePrefix (n : Nat) : R := gseq (sIndent n) (gopt sSepInLine)

def blockCtx : YamlContext → Bool
  | .blockOut | .blockIn => true
  | _ => false

def flowCtx : YamlContext → Bool
  | .flowOut | .flowIn => true
  | _ => false

def sLEmpty (n : Nat) (c : YamlContext) : R := fun s =>
  ((if blockCtx c then gseq (gopt (sIndentLe n)) sBreak s else []) ++
   (if flowCtx c then gseq (gopt (sFlowLinePrefix n)) sBreak s ++ gseq (sIndentLt n) sBreak s
    else [])).eraseDups

def sCommentText : R
  | ⟨'#' :: rest, col⟩ => gstar sCommentChar ⟨rest, col + 1⟩
  | _ => []

def sLComment : R := gseq sSepInLine (gseq (gopt sCommentText) sBComment)
def sSBComment : R := galt sLComment sBComment

def sSLComments : R := fun s =>
  (gseq sSBComment (gstar sLComment) s ++
    (if s.col == 0 then gstar sLComment s else [])).eraseDups

def sSepLines (n : Nat) : R := galt (gseq sSLComments (sFlowLinePrefix n)) sSepInLine

def sSeparate (n : Nat) : YamlContext → R
  | .blockKey | .flowKey => sSepInLine
  | _ => sSepLines n

def sDirective : R := fun s =>
  let yaml : List SurfPos := match s with
    | ⟨'%' :: 'Y' :: 'A' :: 'M' :: 'L' :: rest, col⟩ =>
      let s₀ : SurfPos := ⟨rest, col + 5⟩
      if gnot sNsChar s₀ then
        gseq (gstar sWhite) (gseq (gplus (gchar (fun c => decide (isNsDecDigit c))))
          (gseq (glit '.') (gseq (gplus (gchar (fun c => decide (isNsDecDigit c))))
            sSLComments))) s₀
      else []
    | _ => []
  let tag : List SurfPos := match s with
    | ⟨'%' :: 'T' :: 'A' :: 'G' :: rest, col⟩ =>
      let s₀ : SurfPos := ⟨rest, col + 4⟩
      let hc : Char → Bool := fun c => decide (isWordCharProp c ∨ c = '!')
      if gnot sNsChar s₀ then
        (gstar sWhite s₀).flatMap fun s₁ =>
          ((gstar (gchar hc) s₁).filter (gnot (gchar hc))).flatMap fun s₂ =>
            let run := span s₁ s₂
            let okRun := run == ['!'] || run == ['!', '!'] ||
              (match run with
               | '!' :: w => w.length ≥ 2 && w.getLast? == some '!' &&
                   w.dropLast.all (fun c => decide (isWordCharProp c))
               | _ => false)
            if okRun then
              let uc : Char → Bool := fun c => decide (isUriCharProp c)
              ((gstar sWhite s₂).filter (gnot sWhite)).flatMap fun s₃ =>
                ((gstar (gchar uc) s₃).filter (gnot (gchar uc))).flatMap fun s₄ =>
                  if uriEscapesOk (span s₃ s₄) then sSLComments s₄ else []
            else []
      else []
    | _ => []
  let reserved : List SurfPos := match s with
    | ⟨'%' :: rest, col⟩ =>
      ((gstar sNsChar ⟨rest, col + 1⟩).filter (gnot sNsChar)).flatMap fun s₀ =>
        if rest != 'Y' :: 'A' :: 'M' :: 'L' :: s₀.chars && rest != 'T' :: 'A' :: 'G' :: s₀.chars
        then gseq (gstar sCommentChar) sSLComments s₀ else []
    | _ => []
  (yaml ++ tag ++ reserved).eraseDups

def tagCh : Char → Bool := fun c => decide (isTagCharProp c)
def anchorCh : Char → Bool := fun c => decide (isNsAnchorChar c)

def sTagProperty : R := fun s =>
  match s with
  | ⟨'!' :: rest, col⟩ =>
    let s₀ : SurfPos := ⟨rest, col + 1⟩
    let verbatim := (glit '<' s₀).flatMap fun s₁ =>
      (gplus (gchar (fun c => decide (isUriCharProp c))) s₁).flatMap fun s₂ =>
        if uriEscapesOk (span s₁ s₂) then glit '>' s₂ else []
    let secondary := match rest with
      | '!' :: srest =>
        let a : SurfPos := ⟨srest, col + 2⟩
        (gstar (gchar tagCh) a).filter fun s' => gnot (gchar tagCh) s' && uriEscapesOk (span a s')
      | _ => []
    let named := (gplus (gchar (fun c => decide (isWordCharProp c))) s₀).flatMap fun s₁ =>
      (glit '!' s₁).flatMap fun s₂ =>
        (gstar (gchar tagCh) s₂).filter fun s' => gnot (gchar tagCh) s' && uriEscapesOk (span s₂ s')
    let nonSpecific := if gnot (gchar tagCh) s₀ then [s₀] else []
    let primary := (gplus (gchar tagCh) s₀).filter fun s' =>
      gnot (gchar tagCh) s' && uriEscapesOk (span s₀ s')
    (verbatim ++ secondary ++ named ++ nonSpecific ++ primary).eraseDups
  | _ => []

def sAnchorProperty : R
  | ⟨'&' :: rest, col⟩ => (gplus (gchar anchorCh) ⟨rest, col + 1⟩).filter (gnot (gchar anchorCh))
  | _ => []

def sAliasNode : R
  | ⟨'*' :: rest, col⟩ => (gplus (gchar anchorCh) ⟨rest, col + 1⟩).filter (gnot (gchar anchorCh))
  | _ => []

def tTag : T := fun s => (sTagProperty s).map fun s' => (s', tagEvents (span s s'))
def tAnchor : T := fun s => (sAnchorProperty s).map fun s' => (s', anchorEvents (span s s'))
def tAlias : T := fun s => (sAliasNode s).map fun s' => (s', aliasEvents (span s s'))

def tProperties (n : Nat) (c : YamlContext) : T :=
  talt (tseq tTag (topt (tseq (lift (sSeparate n c)) tAnchor)))
       (tseq tAnchor (topt (tseq (lift (sSeparate n c)) tTag)))

/-! ## `Surface/Scalars.lean` -/

def hexB (c : Char) : Bool := decide (isNsHexDigit c)

def sNbDoubleChar : R := fun s =>
  let plain := gchar (fun c => decide (isNbJsonProp c) && c != '\\' && c != '"') s
  let esc : List SurfPos := match s with
    | ⟨'\\' :: ec :: rest, col⟩ =>
      (if decide (L4YAML.Grammar.isNamedEscapeChar ec) then [(⟨rest, col + 2⟩ : SurfPos)] else []) ++
      (match ec, rest with
       | 'x', h1 :: h2 :: r => if hexB h1 && hexB h2 then [⟨r, col + 4⟩] else []
       | 'u', h1 :: h2 :: h3 :: h4 :: r =>
         if [h1, h2, h3, h4].all hexB && (L4YAML.Grammar.hexVal [h1, h2, h3, h4]).isValidChar
         then [⟨r, col + 6⟩] else []
       | 'U', h1 :: h2 :: h3 :: h4 :: h5 :: h6 :: h7 :: h8 :: r =>
         if [h1, h2, h3, h4, h5, h6, h7, h8].all hexB &&
            (L4YAML.Grammar.hexVal [h1, h2, h3, h4, h5, h6, h7, h8]).isValidChar
         then [⟨r, col + 10⟩] else []
       | _, _ => [])
    | _ => []
  (plain ++ esc).eraseDups

def sFold (n : Nat) : R := gseq (gstar (sLEmpty n .flowIn)) (sFlowLinePrefix n)

def sDoubleBreak (n : Nat) : R :=
  galt (gseq (gstar sWhite) (gseq (glit '\\') (gseq sBreak (sFold n)))) (gseq sBreak (sFold n))

/-- `one (brk one)*` — `[116]`/`[125]`; `brk` consumes a line break, so the walk ends. -/
partial def multiLine (one brk : R) (s : SurfPos) : List SurfPos :=
  let a := one s
  (a ++ a.flatMap fun s₁ => (brk s₁).flatMap (multiLine one brk)).eraseDups

def keyCtx : YamlContext → Bool
  | .blockKey | .flowKey => true
  | _ => false

def sDoubleQuoted (n : Nat) (c : YamlContext) : R :=
  gseq (glit '"')
    (gseq (if keyCtx c then gstar sNbDoubleChar else multiLine (gstar sNbDoubleChar) (sDoubleBreak n))
      (glit '"'))

def sNbSingleChar : R := fun s =>
  (gchar (fun c => decide (isNbJsonProp c) && c != '\'') s ++
    (match s with
     | ⟨'\'' :: '\'' :: rest, col⟩ => [(⟨rest, col + 2⟩ : SurfPos)]
     | _ => [])).eraseDups

def sSingleQuoted (n : Nat) (c : YamlContext) : R :=
  gseq (glit '\'')
    (gseq (if keyCtx c then gstar sNbSingleChar
           else multiLine (gstar sNbSingleChar) (gseq sBreak (sFold n)))
      (glit '\''))

def safeB (c : YamlContext) (ch : Char) : Bool := decide (isNsPlainSafe c ch)

def sPlainFirst (c : YamlContext) : R := fun s =>
  (gchar (fun ch => safeB c ch && !decide (isIndicatorProp ch)) s ++
    (match s with
     | ⟨ch :: next :: rest, col⟩ =>
       if (ch == '-' || ch == ':' || ch == '?') && safeB c next
       then [(⟨next :: rest, col + 1⟩ : SurfPos)] else []
     | _ => [])).eraseDups

def sPlainChar (c : YamlContext) : R := fun s =>
  (gchar (fun ch => safeB c ch && ch != ':' && ch != '#') s ++
    (match s with
     | ⟨':' :: next :: rest, col⟩ =>
       if safeB c next then [(⟨next :: rest, col + 1⟩ : SurfPos)] else []
     | _ => [])).eraseDups

def sInLineEntry (c : YamlContext) : R := galt (gseq (gstar sWhite) (sPlainChar c)) (glit '#')
def sPlainOneLine (c : YamlContext) : R := gseq (sPlainFirst c) (gstar (sInLineEntry c))

def sPlainNextLine (n : Nat) (c : YamlContext) : R :=
  gseq (gstar sWhite) (gseq sBreak (gseq (sFold n) (gseq (sPlainChar c) (gstar (sInLineEntry c)))))

def sPlain (n : Nat) (c : YamlContext) : R :=
  if keyCtx c then sPlainOneLine c else gseq (sPlainOneLine c) (gstar (sPlainNextLine n c))

def sIndentInd : R := gopt (gchar (fun c => decide ('1' ≤ c ∧ c ≤ '9')))
def sChompInd : R := gopt (galt (glit '-') (glit '+'))

def sBlockHeader : R :=
  gseq (galt (gseq sIndentInd sChompInd) (gseq sChompInd sIndentInd)) sSBComment

def sLiteralText (n : Nat) : R := fun s =>
  (gseq (gstar (sLEmpty n .blockIn)) (gseq (sIndent n) (gplus sNbChar)) s).filter (gnot sNbChar)

def sLiteralNext (n : Nat) : R := gseq sBreak (sLiteralText n)

def sTrailComments (n : Nat) : R :=
  gseq (sIndentLt n) (gseq sCommentText (gseq sBComment (gstar sLComment)))

def sLiteralContent (n : Nat) : R :=
  gseq (gopt (gseq (sLiteralText n) (gstar (sLiteralNext n))))
    (gseq (gopt sBreak) (gseq (gstar (sLEmpty n .blockIn)) (gseq (gopt (sTrailComments n))
      (gopt (fun s => (sIndentLe n s).filter (·.chars.isEmpty))))))

/-- `[170]`/`[174]` at every indentation the input can tell apart. -/
def sBlockScalar (ind : Char) (n : Nat) : R
  | ⟨c :: rest, col⟩ =>
    if c == ind then
      ((sBlockHeader ⟨rest, col + 1⟩).flatMap fun s₁ =>
        (List.range (rest.length + 2)).flatMap fun m => sLiteralContent (n + m) s₁).eraseDups
    else []
  | _ => []

/-! ## `TraceOf/Node.lean` -/

def stopAt (s : SurfPos) : Bool := decide (BlockScalarStopAt s)

def topTab (n : Nat) (s s' : SurfPos) : Bool := decide (TopTabOk n s s')

def laterColonAt (n : Nat) (s : SurfPos) : Bool :=
  (sIndent n s).all fun s₁ => decide (LaterColonOk s₁)

/-- Run `p`, then `f` on each result, concatenating events. -/
def bindT (xs : List (SurfPos × List Event)) (f : SurfPos → List (SurfPos × List Event)) :
    List (SurfPos × List Event) :=
  xs.flatMap fun (s₁, e₁) => (f s₁).map fun (s₂, e₂) => (s₂, e₁ ++ e₂)

def bindR (xs : List SurfPos) (f : SurfPos → List (SurfPos × List Event)) :
    List (SurfPos × List Event) := xs.flatMap f

mutual

  partial def tBlockNode (n : Nat) (c : YamlContext) (s : SurfPos) : List (SurfPos × List Event) :=
    let len := s.chars.length
    let scalar :=
      bindR (sSeparate n c s) fun s₁ =>
        (topt (tseq (tProperties n c) (lift (sSeparate n c))) s₁).flatMap fun (s₂, e) =>
          if topTab n s s₂ then
            ((['|', '>'].flatMap fun i =>
              let ends := sBlockScalar i n s₂
              ends.filter fun s' => (blockScalarStop n s₂).any fun p =>
                ends.contains p && (sSLComments p).contains s').map (·, e))
          else []
    let pre := topt (tseq (lift (sSeparate n c)) (tProperties n c)) s
    let coll := bindT pre fun s₁ =>
      bindR (sSLComments s₁) fun s₂ =>
        (List.range (len + 1)).flatMap fun m =>
          tBlockSeqEntries (seqSpaces n c + m) s₂ ++ tBlockMapEntries (n + m) s₂
    let flow := bindR (sSeparate n .flowOut s) fun s₁ =>
      if topTab n s s₁ then
        bindT (tFlowNode n .flowOut s₁) fun s₂ => lift sSLComments s₂
      else []
    (scalar ++ coll ++ flow ++ lift sSLComments s).eraseDups

  partial def tBlockIndented (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) :=
    let compact := (List.range (s.chars.length + 1)).flatMap fun m =>
      bindR (sIndent m s) fun s₁ => tCompactSeq (n + 1 + m) s₁ ++ tCompactMap (n + 1 + m) s₁
    (compact ++ tBlockNode (n + 1) c s ++ lift sSLComments s).eraseDups

  partial def tSeqEntry (n : Nat) (s : SurfPos) : List (SurfPos × List Event) :=
    bindR (glit '-' s) fun s₂ =>
      if gnot sNsChar s₂ then tBlockIndented n .blockIn s₂ else []

  partial def tBlockSeqEntries (n : Nat) (s : SurfPos) : List (SurfPos × List Event) :=
    let one := bindR (sIndent n s) (tSeqEntry n)
    (one ++ bindT one (tBlockSeqEntries n)).eraseDups

  partial def tBlockMapEntry (n : Nat) (s : SurfPos) : List (SurfPos × List Event) :=
    let explicitKey := bindR (glit '?' s) fun s₁ =>
      if decide (BlockQuestionAt s₁) then tBlockIndented n .blockOut s₁ else []
    let explicit := bindT explicitKey fun s₂ =>
      bindR (sIndent n s₂) fun s₃ => bindR (glit ':' s₃) fun s₄ =>
        if decide (BlockExplicitValueAt s₄) then tBlockIndented n .blockOut s₄ else []
    let implicit := bindT (tImplicitKey s) fun s₁ =>
      bindR (glit ':' s₁) fun s₂ => tBlockNode (n + 1) .blockOut s₂ ++ lift sSLComments s₂
    let emptyKey := bindR (glit ':' s) fun s₁ =>
      tBlockNode (n + 1) .blockOut s₁ ++ lift sSLComments s₁
    (explicit ++ explicitKey ++ implicit ++ emptyKey).eraseDups

  partial def tBlockMapEntries (n : Nat) (s : SurfPos) : List (SurfPos × List Event) :=
    let one := bindR (sIndent n s) (tBlockMapEntry n)
    (one ++ bindT one fun s₂ => if laterColonAt n s₂ then tBlockMapEntries n s₂ else []).eraseDups

  partial def tCompactSeq (n : Nat) (s : SurfPos) : List (SurfPos × List Event) :=
    (bindT (tSeqEntry n s) (tCompactSeqTail n)).eraseDups

  partial def tCompactSeqTail (n : Nat) (s : SurfPos) : List (SurfPos × List Event) :=
    ((s, []) :: bindT (bindR (sIndent n s) (tSeqEntry n)) (tCompactSeqTail n)).eraseDups

  partial def tCompactMap (n : Nat) (s : SurfPos) : List (SurfPos × List Event) :=
    (bindT (tBlockMapEntry n s) (tCompactMapTail n)).eraseDups

  partial def tCompactMapTail (n : Nat) (s : SurfPos) : List (SurfPos × List Event) :=
    ((s, []) :: bindT (bindR (sIndent n s) fun s₁ =>
      if decide (LaterColonOk s₁) then tBlockMapEntry n s₁ else []) (tCompactMapTail n)).eraseDups

  partial def tImplicitKey (s : SurfPos) : List (SurfPos × List Event) :=
    (bindT (tFlowNode 0 .blockKey s ++ lift (sPlain 0 .blockKey) s)
      (lift (gopt sSepInLine))).eraseDups

  partial def tFlowNode (n : Nat) (c : YamlContext) (s : SurfPos) : List (SurfPos × List Event) :=
    let props := tProperties n c s
    let propsContent := props.flatMap fun (s₁, e₁) =>
      bindR (sSeparate n c s₁) fun s₂ =>
        if c != .flowOut || topTab n s₁ s₂ then
          (tFlowContent n c s₂).map fun (s', e₂) => (s', e₁ ++ e₂)
        else []
    (tAlias s ++ tFlowContent n c s ++ propsContent ++ props).eraseDups

  partial def tJsonContent (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) :=
    (tFlowSequence n c s ++ tFlowMapping n c s ++ lift (sSingleQuoted n c) s ++
      lift (sDoubleQuoted n c) s).eraseDups

  partial def tFlowContent (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) :=
    (lift (sPlain n c) s ++ tJsonContent n c s).eraseDups

  partial def tJsonNode (n : Nat) (c : YamlContext) (s : SurfPos) : List (SurfPos × List Event) :=
    (tJsonContent n c s ++
      bindT (tProperties n c s) fun s₁ => bindR (sSeparate n c s₁) (tJsonContent n c)).eraseDups

  partial def tFlowSequence (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) :=
    bindR (gseq (glit '[') (gopt (sSeparate n c)) s) fun s₂ =>
      (lift (glit ']') s₂ ++ bindT (tFlowSeqEntries n (inFlowCtx c) s₂) (lift (glit ']'))).eraseDups

  partial def tFlowMapping (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) :=
    bindR (gseq (glit '{') (gopt (sSeparate n c)) s) fun s₂ =>
      (lift (glit '}') s₂ ++ bindT (tFlowMapEntries n (inFlowCtx c) s₂) (lift (glit '}'))).eraseDups

  /-- `[138]`/`[141]`: `entry sep? ("," sep? (entries)?)?`. -/
  partial def tFlowEntries (entry : SurfPos → List (SurfPos × List Event)) (n : Nat)
      (c : YamlContext) (s : SurfPos) : List (SurfPos × List Event) :=
    let sep := gopt (sSeparate n c)
    let first := entry s
    let single := bindT first (lift sep)
    let afterComma := bindT first (lift (gseq sep (gseq (glit ',') sep)))
    (single ++ afterComma ++ bindT afterComma (tFlowEntries entry n c)).eraseDups

  partial def tFlowSeqEntries (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) := tFlowEntries (tFlowSeqEntry n c) n c s

  partial def tFlowMapEntries (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) := tFlowEntries (tFlowMapEntry n c) n c s

  /-- The arms `[139]` and `[142]` share (every arm of `TFlowSeqEntry`; `TFlowMapEntry` has the
  same thirteen under other names: `node` = `bareKey`, `pair…` = `implicit…`/`jsonKey…`). -/
  partial def tFlowEntry (oneLine : Bool) (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) :=
    let sep := sSeparate n c
    let osep := gopt sep
    let node := tFlowNode n c
    let colon := lift (gseq osep (glit ':'))
    let line := fun (r : List (SurfPos × List Event)) => r.filter fun (s', _) =>
      !oneLine || (s.chars.take (s.chars.length - s'.chars.length)).all (!isLineBreakBool ·)
    let key := node s
    let pairValue := bindT (line (bindT key colon)) fun s₃ => bindR (sep s₃) node
    let pairEmpty := line (bindT key colon)
    let jsonAdj := bindT (line (bindT (tJsonNode n c s) colon)) fun s₃ => bindR (osep s₃) node
    let q := gseq (glit '?') sep s
    let qKey := bindR q node
    let qJson := bindT (bindT (bindR q (tJsonNode n c)) colon) fun s₅ => bindR (osep s₅) node
    let qValue := bindT (bindT qKey colon) fun s₅ => bindR (sep s₅) node
    let qEmpty := bindT qKey colon
    let qNodes := q.map (·, ([] : List Event))
    let emptyKeyValue := bindR (gseq (glit ':') sep s) node
    let emptyKeyEmpty := lift (glit ':') s
    let qColon := gseq (glit ':') sep
    let qEmptyKeyValue := bindR (q.flatMap qColon) node
    let qEmptyKeyEmpty := (q.flatMap (glit ':')).map (·, ([] : List Event))
    (key ++ pairValue ++ pairEmpty ++ jsonAdj ++ qJson ++ qValue ++ qEmpty ++ qKey ++ qNodes ++
      emptyKeyValue ++ emptyKeyEmpty ++ qEmptyKeyValue ++ qEmptyKeyEmpty).eraseDups

  partial def tFlowSeqEntry (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) := tFlowEntry true n c s

  partial def tFlowMapEntry (n : Nat) (c : YamlContext) (s : SurfPos) :
      List (SurfPos × List Event) := tFlowEntry false n c s

end

/-! ## `TraceOf/Document.lean` -/

def forbiddenAt : List Char → Bool
  | c :: d :: e :: rest =>
    ((c == '-' && d == '-' && e == '-') || (c == '.' && d == '.' && e == '.')) &&
      (match rest with
       | [] => true
       | f :: _ => decide (isWhiteSpaceProp f ∨ isLineBreakProp f))
  | _ => false

/-- `SForbiddenFree s s'`, read off its definition: no line start strictly inside the span begins
`[206]`. -/
def forbiddenFree (s s' : SurfPos) : Bool :=
  let k := s.chars.length - s'.chars.length
  (List.range k).all fun i =>
    let pre := s.chars.take i
    let lineStart := (i == 0 && s.col == 0) ||
      (match pre.getLast? with
       | some b => decide (isLineBreakProp b)
       | none => false)
    !(lineStart && forbiddenAt (s.chars.drop i))

def tDirective : T := fun s =>
  (sDirective s).map fun s' => (s', (declaredHandle (span s s')).toList.map Event.declareTag)

def yamlHead (s : SurfPos) : Bool :=
  match s.chars with
  | '%' :: 'Y' :: 'A' :: 'M' :: 'L' :: rest => rest.head?.all fun c => !decide (isNsChar c)
  | _ => false

def tOtherDirective : T := fun s => if yamlHead s then [] else tDirective s
def tYamlDirective : T := fun s => if yamlHead s then tDirective s else []

def tDirectiveRun : T :=
  talt (tplus tOtherDirective) (tseq (tstar tOtherDirective) (tseq tYamlDirective (tstar tOtherDirective)))

def sDirectivesEnd : R
  | ⟨'-' :: '-' :: '-' :: rest, 0⟩ => [⟨rest, 3⟩]
  | _ => []

def sDocumentEnd : R
  | ⟨'.' :: '.' :: '.' :: rest, 0⟩ => [⟨rest, 3⟩]
  | _ => []

def tBareDocument : T := fun s =>
  (tBlockNode 0 .blockIn s).filter fun (s', _) => forbiddenFree s s'

def tExplicitBody : T := talt tBareDocument (lift sSLComments)

def tExplicitDocument : T := fun s =>
  (bindR (sDirectivesEnd s) tExplicitBody).map fun (s', e) => (s', Event.beginDocument :: e)

def tDirectiveDocument : T := fun s =>
  (tDirectiveRun s).flatMap fun (s₁, eD) =>
    (bindR (sDirectivesEnd s₁) tExplicitBody).map fun (s', e) =>
      (s', Event.beginDocument :: eD ++ e)

def tAnyDocument : T := fun s =>
  (tDirectiveDocument s ++ tExplicitDocument s ++ tBareDocument s).eraseDups

def tDocumentSuffix : T := fun s =>
  (gseq sDocumentEnd sSLComments s).map (·, [Event.endDocument])

def sDocumentPrefix : R := fun s =>
  (gstar sLComment s ++
    (match s with
     | ⟨'\uFEFF' :: rest, col⟩ => gstar sLComment ⟨rest, col⟩
     | _ => [])).eraseDups

def streamStep : T :=
  talt (tseq (tplus tDocumentSuffix) (tseq (lift (gstar sLComment))
          (tseq (topt tAnyDocument) (tstar tDocumentSuffix))))
       (tseq (lift (gstar sLComment)) (tseq (topt tExplicitDocument) (tstar tDocumentSuffix)))

/-- Every `(end, events)` of `TLYamlStream` from `s`: `single`, closed under the two continues. -/
def tStream : T :=
  tseq (tseq (lift sDocumentPrefix) (tseq (topt tAnyDocument) (tstar tDocumentSuffix)))
    (tstar streamStep)

/-- Every trace of `input`: the mirror of `TraceOf input`. -/
def traces (input : String) : List (List Event) :=
  (((tStream ⟨input.toList, 0⟩).filter fun (s', _) => s'.chars.isEmpty).map (·.2)).eraseDups

def wf (ev : List Event) : Bool := checkFrom {} ev

end

end Tests.TraceEnum
