/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.TraceEnum
public import L4YAML
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import L4YAML.Proofs.GrammarEquivalence.OwedStatement

/-!
# The Bool twin of `OwedStatement.Owed` (item 868)

Moved out of `Tests/TraceEnum/ScanSweep.lean` unchanged (item 913), so that a module with no `main` holds it and the
adversarial rows can evaluate it.  A SEARCH over the grammar's mirror (`Tests.TraceEnum`): no soundness or completeness
lemma relates `owedB` to `Owed`.
-/

set_option autoImplicit false

@[expose] public section

open Tests.TraceEnum L4YAML L4YAML.Scanner L4YAML.Surface

/-! ## Item 868: the Bool twin of `OwedStatement.Owed`, on its own projections -/
namespace P868B
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (levelsOf)

def here : T := fun s => [(s, [])]
def nope : T := fun _ => []
def gd (b : Bool) (p : T) : T := if b then p else nope
def optT (p : T) : T := talt here p
def val (n : Nat) : T := talt (tBlockNode (n + 1) .blockOut) (lift sSLComments)
def colonVal (k : Nat) : T :=
  tseq (lift (gseq (gopt sSepInLine) (glit ':'))) (tseq (val k) (tCompactMapTail k))
def propKey (k : Nat) : T :=
  tseq (lift sSepInLine) (tseq (tFlowNode 0 .blockKey) (tseq (lift (gopt sSepInLine))
    (tseq (lift (glit ':')) (tseq (val k) (tCompactMapTail k)))))
def done (blank : Bool) : T := fun a =>
  ((a, []) :: lift sSLComments a ++
    (if blank then lift (gseq sCommentText (gseq sBComment (gstar sLComment))) a else [])).filter
    fun (b, _) => b != a || a.chars.isEmpty || a.col == 0
def explicitValue (w : Nat) : T := fun a =>
  bindR (sIndent w a) fun a₁ => bindR (glit ':' a₁) fun a₂ =>
    if decide (L4YAML.Proofs.Serialization.TraceOf.BlockExplicitValueAt a₂) then tBlockIndented w .blockOut a₂ else []

def node (i : String) (s : ScannerState) : T :=
  let w := L4YAML.Tests.Guards.OwedStatement.topWidth s
  match L4YAML.Tests.Guards.OwedStatement.parkOf s with
  | .streamStart =>
    if (L4YAML.Tests.Guards.OwedStatement.propsOf s).isEmpty then tseq (lift sDocumentPrefix) (topt tAnyDocument) else tBareDocument
  | .documentStart => tExplicitBody
  | .documentEnd =>
    if (L4YAML.Tests.Guards.OwedStatement.propsOf s).isEmpty then tseq (lift sSLComments) (tseq (lift (gstar sLComment)) (topt tAnyDocument))
    else tBareDocument
  | .directive =>
    tseq (lift fun a => (gstar sLComment a ++ sSLComments a).eraseDups) (tseq (tstar tDirective)
      (tseq (lift sDirectivesEnd) tExplicitBody))
  | .value => if L4YAML.Tests.Guards.OwedStatement.explicitKey i s w then tBlockIndented w .blockOut else val w
  | .blockEntry => tBlockIndented w .blockIn
  | .key => tBlockIndented w .blockOut
  | .finished | .other => nope

/-- behind a property: no compact collection -/
def propNode (i : String) (s : ScannerState) : T :=
  let w := L4YAML.Tests.Guards.OwedStatement.topWidth s
  match L4YAML.Tests.Guards.OwedStatement.parkOf s with
  | .blockEntry => talt (tBlockNode (w + 1) .blockIn) (lift sSLComments)
  | .value | .key => val w
  | _ => node i s

def blockHead (i : String) (s : ScannerState) : T :=
  let w := L4YAML.Tests.Guards.OwedStatement.topWidth s
  let k := s.simpleKey.pos.col
  let blank := (L4YAML.Tests.Guards.OwedStatement.charBefore i s.offset).any fun c => c == ' ' || c == '\t'
  let key : T := gd (L4YAML.Tests.Guards.OwedStatement.keyOk s) (colonVal k)
  if (L4YAML.Tests.Guards.OwedStatement.propsOf s).isEmpty then
    if L4YAML.Tests.Guards.OwedStatement.parkOf s == .finished then talt (done blank) key else node i s
  else
    let n := if (levelsOf s).isEmpty then 0 else w + 1
    let content : T := fun a => bindR (sSeparate n .flowOut a) fun a₁ =>
      if topTab n a a₁ then bindT (tFlowNode n .flowOut a₁) (lift sSLComments) else []
    let n₀ := if L4YAML.Tests.Guards.OwedStatement.parkOf s == .streamStart || L4YAML.Tests.Guards.OwedStatement.parkOf s == .documentStart then 0 else w + 1
    let nSeq := if L4YAML.Tests.Guards.OwedStatement.parkOf s == .value || L4YAML.Tests.Guards.OwedStatement.parkOf s == .key then n₀ - 1 else n₀
    let coll : T := fun a => bindR (sSLComments a) fun a₁ => (List.range (i.length + 1)).flatMap fun m =>
      tBlockSeqEntries (nSeq + m) a₁ ++ tBlockMapEntries (n₀ + m) a₁
    let next := ((L4YAML.Tests.Guards.OwedStatement.surf i s).chars.dropWhile fun c => c == ' ' || c == '\t').head?
    gd (next != some '*')
      (talt (done blank) (talt content (talt coll (talt (propNode i s)
        (talt (gd (L4YAML.Tests.Guards.OwedStatement.keyOk s) (propKey k)) key)))))

section Flow
variable (n : Nat) (c : YamlContext)
def oSep : T := lift (gopt (sSeparate n c))
def flowColonVal : T := tseq (oSep n c) (tseq (lift (glit ':')) (optT (tseq (oSep n c) (tFlowNode n c))))
def close (isSeq : Bool) : T := lift (glit (if isSeq then ']' else '}'))
def flowTail (isSeq : Bool) : T :=
  let entries := if isSeq then tFlowSeqEntries n c else tFlowMapEntries n c
  tseq (oSep n c) (talt (close isSeq) (tseq (lift (glit ',')) (tseq (oSep n c)
    (talt (close isSeq) (tseq entries (close isSeq))))))
def flowOuter : List Bool → T
  | [] => here
  | b :: r => tseq (optT (flowColonVal n c)) (tseq (flowTail n c b) (flowOuter r))
def flowEntry (i : String) (s : ScannerState) (top : Bool) : T × T :=
  let node := tFlowNode n c
  let whole := tseq (oSep n c) (if top then tFlowSeqEntry n c else tFlowMapEntry n c)
  let val : T := optT (tseq (if L4YAML.Tests.Guards.OwedStatement.jsonLast i s then oSep n c else lift (sSeparate n c)) node)
  let colonHere : T :=
    if top && !L4YAML.Tests.Guards.OwedStatement.flowExplicitOpen i s then gd (L4YAML.Tests.Guards.OwedStatement.keyOk s) (tseq (lift (gseq (gopt sSepInLine) (glit ':'))) val)
    else tseq (oSep n c) (tseq (lift (glit ':')) val)
  let open_ := talt here (talt (tseq (oSep n c) (tseq node (optT (flowColonVal n c)))) (flowColonVal n c))
  let lead : T :=
    if (L4YAML.Tests.Guards.OwedStatement.charBefore i s.offset).any fun c => c == ' ' || c == '\t' then
      optT (lift (gseq sCommentText (gseq sBComment (gstar sLComment))))
    else here
  match (((L4YAML.Tests.Guards.OwedStatement.realToks s).head?.map (·.val)) : Option YamlToken) with
  | some YamlToken.flowSequenceStart | some YamlToken.flowMappingStart | some YamlToken.flowEntry =>
    (whole, tseq (oSep n c) (close top))
  | some YamlToken.value => (optT (tseq (oSep n c) node), nope)
  | some v => if L4YAML.Tests.Guards.OwedStatement.finished v then (tseq lead (optT colonHere), nope) else (open_, nope)
  | none => (open_, nope)
def flowInner (i : String) (s : ScannerState) : List Bool → T
  | [] => nope
  | top :: rest =>
    tseq (talt (tseq (flowEntry n c i s top).1 (flowTail n c top)) (flowEntry n c i s top).2)
      (flowOuter n c rest)
end Flow

def flowHead (i : String) (s : ScannerState) : T :=
  let n := if (levelsOf s).isEmpty then 0 else L4YAML.Tests.Guards.OwedStatement.topWidth s + 1
  let stack := s.flowStack.toList.reverse
  let k := (L4YAML.Tests.Guards.OwedStatement.flowStart s).col
  talt
    (tseq (flowInner n .flowIn i s stack) fun a =>
      lift sSLComments a ++ (if a.chars.isEmpty || a.col == 0 then [(a, [])] else []))
    (tseq (flowInner n .flowKey i s stack) (colonVal k))

def head (i : String) (s : ScannerState) : T := if s.flowLevel == 0 then blockHead i s else flowHead i s

def levelTail (i : String) (s : ScannerState) (e : L4YAML.Proofs.IndentStackCover.FrameLevel) : T :=
  if e.isSeq then tCompactSeqTail e.width
  else if L4YAML.Tests.Guards.OwedStatement.explicitOpen i s e.width then tseq (optT (explicitValue e.width)) (tCompactMapTail e.width)
  else tCompactMapTail e.width

def tails (i : String) (s : ScannerState) : List L4YAML.Proofs.IndentStackCover.FrameLevel → T
  | [] => here
  | e :: r => tseq (levelTail i s e) (tails i s r)

def rest : T := tseq (tstar tDocumentSuffix) (tstar streamStep)

/-- the twin of `OwedStatement.Cursor` -/
def cursorB (i : String) (s : ScannerState) : Bool :=
  (tseq (head i s) (tseq (tails i s (levelsOf s)) rest) (L4YAML.Tests.Guards.OwedStatement.surf i s)).any fun (fin, _) => fin.chars.isEmpty

/-- the twin of `OwedStatement.Owed.start` -/
def startB (i : String) (s : ScannerState) : Bool :=
  !decide (L4YAML.Tests.Guards.OwedStatement.Pending s) || ((L4YAML.Tests.Guards.OwedStatement.rewind i s).map (cursorB i ·)).getD false

/-- the twin of `OwedStatement.Owed` -/
def owedB (i : String) (s : ScannerState) : Bool :=
  decide (L4YAML.Tests.Guards.OwedStatement.IndentReplay s) && decide (L4YAML.Proofs.FlowReplay.FlowReplay s) && cursorB i s && startB i s


end P868B
