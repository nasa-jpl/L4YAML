/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.TraceEnum
public import L4YAML
public import L4YAML.Proofs.Serialization.TokenEvents
public import L4YAML.Proofs.Serialization.TraceOf.StreamBridge
public import Tests.Guards.Proofs.OwedStatement
public import Tests.Guards.Proofs.OwedStepSplit

/-!
# `lake exe scansweep` (item 828)

The refused side of `scans`: for a string `scan` refuses, the refusal's constructor and whether the
hand-written mirror of the trace grammar (`Tests.TraceEnum`) reads the string as a member, i.e. finds
a trace and finds every trace well formed.  A SEARCH: the mirror has no soundness or completeness
lemma, so `member` is a candidate to confirm in Lean and `no member` is not a proof.

* `scansweep` — the named inputs, one or more per constructor the scanner raises (none found for 43,
  `sameLineExplicitValue`): each is refused with its constructor.  Exit 1 otherwise.
* `scansweep --at INPUT…` — the scan's verdict and the mirror's traces (`\n`, `\t`, `\r` unescaped).
* `scansweep --sweep N ALPHABET [LIMIT]` — every string of length ≤ `N`: per constructor, the refused
  strings and the members among them (the first `LIMIT` printed).
* `scansweep --fingerprint [N ALPHABET]` — item 889: per constructor, the strings `scan` refuses, the
  members among them (each printed), the strings `scanIx` refuses with it, and those both refuse with
  it; one hash over every row, so a reading is repeatable.  No set given: `named` and its
  one-character edits.  Exit 1 on a member.  Item 890: `tagdir` for the set is a `%TAG` / `%YAML` head, every
  string of length ≤ 4 over `#%z4 !a⇥` and three line ends; `--members` first also counts and hashes the
  mirror's members among ALL the inputs.
* `scansweep --here-stop [N ALPHABET]` — item 895, the twin of `HereStop k`: per constructor, the refused
  strings and those whose cursor twin holds at the refused state.  Exit 1 if one of the eleven
  constructors item 889 leaves to `here` alone holds one.  No set given: as `--fingerprint`.
* `scansweep --cursor-local [N ALPHABET]` — item 895: per arm of the step, over members and non-members, the
  steps from a state whose cursor twin holds and those behind which it fails: an arm with none can be
  paid off the cursor in front of it, one with some asks for the input's membership.
* `scansweep --ahead N ALPHABET [LIMIT]` — the events twin of `P828.Fwd.ahead`: on every string with
  exactly one trace by the mirror, at every state of the scan's walk the events of the tokens so far
  are a prefix of that trace.  Exit 1 on a state where they are not.
* `scansweep --key N ALPHABET [LIMIT]` — item 836: the strings refused with constructor 43 by `scan` and by
  `scanIx`, and the states of the walk that break `KeyUp` (`keyUp`).  Exit 1 if there is one of either.
* `scansweep --owed-split N ALPHABET [rebuilt]` — item 847, the candidate `Owed` as two instances of one
  relation (`owedCursor`): the park's production, then the open levels' tails, read the rest of the
  input; at a state and at the state its pending node started from (`rebuilt`: that state rebuilt from
  the current one, `owedStart`).  Members with one trace: the states off either.  Refused non-members,
  per constructor: off at the refused state, off only at the node's start, off at neither.
* `scansweep --owed-rewind N ALPHABET` — which fields of the state at the pending node's start are read
  off the current state (`rewind`), and whether `owedCursor` agrees on the rebuilt and the actual one.
* `scansweep --owed N ALPHABET [LIMIT] [wide] [park]`, `--owed-safe`, `--owed-cases`, `--owed-at INPUT…`,
  `--park-at INPUT…`, `--dump INPUT…` — the earlier forms of the table and the per-state readings.

The `--owed*` modes are searches over a Bool twin; no `Owed` proposition is stated in Lean.
-/

open Tests.TraceEnum L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)
open L4YAML.Proofs.Serialization.TokenEvents (goOut)
open L4YAML.Proofs.Serialization.TraceOf.StreamBridge (scanSeed)

def unescape (a : String) : String :=
  a.replace "\\n" "\n" |>.replace "\\t" "\t" |>.replace "\\r" "\r"

def strs (alpha : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => (strs alpha n).flatMap fun s => alpha.map (· :: s)

def ctorName (e : ScanError) : String := (((toString (repr e)).splitOn " ").headD "").replace "L4YAML.ScanError." ""

/-- the refusal of `scan`: constructor index and name -/
def refusal (i : String) : Option (Nat × String) :=
  match scan i with
  | .error e => some (e.ctorIdx, ctorName e)
  | .ok _ => none

/-- a member by the mirror: a trace, and every trace well formed -/
def member (i : String) : Bool := let ts := traces i; !ts.isEmpty && ts.all wf

/-- the states of the scan's loop from the seed -/
def walk (i : String) : List ScannerState := Id.run do
  let mut s := scanSeed i; let mut acc := [s]
  for _ in [0 : 4 * (i.utf8ByteSize + 1)] do
    match scanNextToken s with
    | .ok (some s') => s := s'; acc := s' :: acc
    | _ => return acc.reverse
  return acc.reverse

/-- the refusal of the indexed twin `scanIx`: constructor index -/
def refusalIx (i : String) : Option Nat :=
  match L4YAML.Scanner.Indexed.ScannerStateIx.scanIx i with
  | .error e => some e.ctorIdx
  | .ok _ => none

/-- item 836's `KeyUp`, the Bool twin: outside flow a key is allowed or saved; inside, the bottom of the stack is a saved key -/
def keyUp (s : ScannerState) : Bool :=
  if s.flowLevel == 0 then s.simpleKeyAllowed || s.simpleKey.possible
  else (s.simpleKeyStack[0]?.map (·.possible)).getD false

/-- the constructors the scanner raises (`ScanRaised.Raised`), each with inputs written to reach it -/
def named : List (Nat × List String) :=
  [(0, ["\ta: b", "- a\n\t- b", "|\n a\n\t"]), (1, ["@a", "`a"]), (2, ["\"a", "'a"]), (3, ["\"\\"]),
   (4, ["\"\\q\""]), (5, ["\"\\xZZ\""]), (6, ["\"\\UFFFFFFFF\""]), (7, ["| a", "|x"]),
   (9, ["%YAML 1.2 x\n---"]), (10, ["%YAML 1.2\n%YAML 1.2\n---"]), (12, ["a: 1\n%YAML 1.2\n---\nb: 2", "[a,\n%b]"]),
   (13, ["%YAML 1.2\n"]), (14, ["\"a\n---\n\""]), (15, ["... a"]), (16, ["]"]), (17, ["[}"]),
   (18, ["[|]"]), (19, ["&a &b c", "&a *b", "!<a>:b"]), (20, ["a:\n \"b\nc\""]), (21, ["[\n---\n]"]),
   (22, ["a:\n [\nb]"]), (23, ["\"\x01\""]), (24, ["\"a\":b", "[a]:b"]), (25, ["a: - b"]),
   (26, ["a: b: c"]), (30, ["'a' b"]), (32, ["--- a: b"]), (33, ["["]), (34, ["[,]"]),
   (35, ["[a\n:]"]), (36, ["&a\n&b", ">\n #\n-"]), (37, ["%TAG\n---"]), (38, ["%TAG ! %zz\n---"]),
   (40, ["|\n \nx"]), (41, ["*a"]), (42, ["? a\n b: c"]), (43, []), (44, ["&"]), (45, ["!<>"]),
   (46, ["!<a"])]

/-- the inputs of a sweep: `tagdir` (item 890) a directive head, every string of length ≤ 4 over `#%z4 !a⇥` and three
line ends; every string up to a length over an alphabet; with none given, `named` and every one-character insertion,
deletion and replacement in it -/
def sweepInputs : List String → List String
  | ["tagdir"] =>
    ["%TAG !", "%TAG ! ", "%TAG !e! ", "%TAG !! ", "%TAG ! a", "%YAML 1.2"].flatMap fun h =>
      (List.range 5).flatMap fun len => (strs "#%z4 !a\t".toList len).flatMap fun t =>
        ["\n---", "\r\n---", ""].map fun e => h ++ String.ofList t ++ e
  | [n, alpha] =>
    let alpha := (unescape alpha).toList.eraseDups
    (List.range (n.toNat! + 1)).flatMap fun len => (strs alpha len).map String.ofList
  | _ =>
    let edit := "[]{},:?-#&*!|>'\"%.\\ \n\ta1<".toList
    (named.flatMap fun (_, is) => is.flatMap fun i =>
      let cs := i.toList
      i :: (List.range (cs.length + 1)).flatMap fun k =>
        String.ofList (cs.eraseIdx k) ::
          edit.flatMap fun c =>
            [String.ofList (cs.take k ++ c :: cs.drop k),
             String.ofList (cs.take k ++ c :: cs.drop (k + 1))]).eraseDups

/-- the surface position at byte offset `off`, at the scanner's column -/
def posAt (i : String) (off col : Nat) : SurfPos := Id.run do
  let mut cs := i.toList; let mut b := 0
  while b < off do
    match cs with
    | c :: r => b := b + c.utf8Size; cs := r
    | [] => b := off
  return ⟨cs, col⟩

/-- item 847, the twin of `Owed`'s existential, one row per case: its name, its indentation when it
has one, and every (end, events) it reads at `sp` -/
def owedRoutes (sp : SurfPos) (ns : List Nat) : List (String × Option Nat × List (SurfPos × List Event)) :=
  let value (n : Nat) (s₁ : SurfPos) := tBlockNode (n + 1) .blockOut s₁ ++ lift sSLComments s₁
  [("here", none, [(sp, [])]), ("comments", none, lift sSLComments sp),
   -- behind the blanks in front of a comment: its text, its break, the comment lines after it
   ("commentText", none, lift (gseq sCommentText (gseq sBComment (gstar sLComment))) sp),
   ("document", none, tseq (lift sDocumentPrefix) (topt tAnyDocument) sp), ("body", none, tExplicitBody sp)] ++
  ns.flatMap fun n =>
    [("nodeIn", some n, tBlockNode n .blockIn sp), ("nodeOut", some n, tBlockNode n .blockOut sp),
     ("indentedIn", some n, tBlockIndented n .blockIn sp), ("indentedOut", some n, tBlockIndented n .blockOut sp),
     -- behind an implicit key not yet opened: the blanks in front of its `:`, the `:`, the value, the other entries
     ("key", some n, bindT (bindR (gseq (gopt sSepInLine) (glit ':') sp) (value n)) (tCompactMapTail n)),
     -- behind an implicit key's properties: the key's other properties and content, its `:`, the value
     ("propKey", some n, bindT (bindT (bindR (sSepInLine sp) fun s₁ =>
        bindT (tFlowNode 0 .blockKey s₁) (lift (gopt sSepInLine))) fun s₂ => bindR (glit ':' s₂) (value n))
        (tCompactMapTail n)),
     -- behind a `?`: the key's node, then the entry's `:` and value
     ("question", some n, bindT (tBlockIndented n .blockOut sp) fun s₂ =>
        bindR (sIndent n s₂) fun s₃ => bindR (glit ':' s₃) fun s₄ =>
          if decide (L4YAML.Proofs.Serialization.TraceOf.BlockExplicitValueAt s₄) then tBlockIndented n .blockOut s₄
          else [])]

/-- the innermost open level's width, 0 with none open -/
def topWidth (s : ScannerState) : Nat :=
  ((L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf s).head?.map (·.width)).getD 0

/-- the indentations a case is read at: every one (`wide`), or the innermost level's width and the next -/
def owedNs (i : String) (s : ScannerState) (wide : Bool) : List Nat :=
  if wide then List.range (i.length + 2) else [topWidth s, topWidth s + 1]

/-- inside flow collections, innermost first (`true` a sequence): the rest of the entry at `sp`, then
per collection the rest of its entries, its close, and a `:` and value when it was a key -/
def flowRoutes (n : Nat) (c : YamlContext) (stack : List Bool) (sp : SurfPos) : List (SurfPos × List Event) :=
  let osep := gopt (sSeparate n c)
  let node := tFlowNode n c
  let opt (f : T) : T := fun s => (s, []) :: f s
  let colonVal : T := fun s => bindR (gseq osep (glit ':') s) (opt fun s₁ => bindR (osep s₁) node)
  -- a whole entry of the innermost collection (it may open with `?`), or the rest of one
  let whole := match stack.head? with
    | some true => bindR (osep sp) (tFlowSeqEntry n c) | some false => bindR (osep sp) (tFlowMapEntry n c) | none => []
  let entry := ((sp, []) :: whole ++ bindT (bindR (osep sp) node) (opt colonVal) ++ colonVal sp).eraseDups
  stack.foldl (fun acc isSeq =>
    let close := lift (glit (if isSeq then ']' else '}'))
    let entries := if isSeq then tFlowSeqEntries n c else tFlowMapEntries n c
    (bindT (bindT acc fun s => bindR (osep s) fun s₁ =>
      close s₁ ++ bindR (gseq (glit ',') osep s₁) fun s₂ => close s₂ ++ bindT (entries s₂) close)
      (opt colonVal)).eraseDups) entry

/-- the cases at a state: outside flow `owedRoutes`; inside, `flowRoutes` in both flow contexts, then what
follows a finished node -/
def owedRoutesAt (i : String) (s : ScannerState) (wide : Bool) :
    List (String × Option Nat × List (SurfPos × List Event)) :=
  let sp := posAt i s.offset s.col
  let ns := owedNs i s wide
  if s.flowLevel == 0 then owedRoutes sp ns
  else
    (0 :: ns).eraseDups.flatMap fun n => [(YamlContext.flowIn, "flowIn"), (.flowKey, "flowKey")].flatMap fun (c, cn) =>
      let inner := flowRoutes n c s.flowStack.toList.reverse sp
      ((owedRoutes sp ns).filter fun (name, _, _) => ["here", "comments", "commentText", "key"].contains name).map
        fun (name, m, _) => (s!"{cn}.{name}", some n,
          (bindT inner fun s₁ => ((owedRoutes s₁ ns).filter (fun r => r.1 == name && r.2.1 == m)).flatMap (·.2.2)).eraseDups)

/-- the tails of the scanner's open levels behind a head, innermost first, then the rest of the stream -/
def owedRest (s : ScannerState) (heads : List (SurfPos × List Event)) : List (SurfPos × List Event) :=
  let tails := (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf s).foldl (fun acc e =>
    (bindT acc (if e.isSeq then tCompactSeqTail e.width else tCompactMapTail e.width)).eraseDups) heads
  (bindT tails (tseq (tstar tDocumentSuffix) (tstar streamStep))).filter fun (e, _) => e.chars.isEmpty

def tokName (tk : Positioned YamlToken) : String :=
  ((toString (repr tk.val)).splitOn " ").headD "" |>.replace "L4YAML.YamlToken." ""

/-- the innermost mapping's pending entry was opened by a `?`: its last key token at the level's
column sits on a `?` and is not the start of the token behind it -/
def pendingExplicit (i : String) (s : ScannerState) : Bool :=
  let w := topWidth s
  let ts := s.tokens.toList
  let rec go : List (Positioned YamlToken) → Option Bool
    | a :: b :: r => match go (b :: r) with
      | some x => some x
      | none => if tokName a == "key" && a.pos.col == w then
          some ((posAt i a.pos.offset 0).chars.head? == some '?' && b.pos.offset != a.pos.offset) else none
    | [a] => if tokName a == "key" && a.pos.col == w then
          some ((posAt i a.pos.offset 0).chars.head? == some '?') else none
    | [] => none
  (go ts).getD false

/-- the tokens in front of the last node of a reversed token list (a scalar, an alias, a closed flow collection) -/
def afterNode : List (Positioned YamlToken) → Nat → List (Positioned YamlToken)
  | tk :: r, d =>
    let nm := tokName tk
    let d := if nm == "flowSequenceEnd" || nm == "flowMappingEnd" then d + 1
      else if nm == "flowSequenceStart" || nm == "flowMappingStart" then d - 1 else d
    if d == 0 then r else afterNode r d
  | [], _ => []

/-- item 847, the per-park table: the last token that is not a property, the innermost level and the
saved simple key name the one production owed at the cursor (a scalar or a closed flow collection
leaves two: the node is over, or it is the implicit key saved at its column) -/
def owedPark (i : String) (s : ScannerState) : List (SurfPos × List Event) :=
  let sp := posAt i s.offset s.col
  let w := topWidth s
  let toks := s.tokens.toList.reverse
  let isProp := fun (tk : Positioned YamlToken) => tokName tk == "anchor" || tokName tk == "tag"
  let props := (toks.takeWhile fun tk => isProp tk || tokName tk == "placeholder").filter isProp
  let behind := toks.dropWhile fun tk => isProp tk || (tokName tk == "placeholder" && !props.isEmpty)
  let noLevel := (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf s).isEmpty
  -- a lone `%` and the scanner's zero-width placeholders are not parks
  let park := (((behind.filter fun tk => tokName tk != "placeholder").head?.map tokName).getD "none")
  let park := if (park == "streamStart" || park == "documentEnd") && props.isEmpty &&
    (toks.head?.map (tokName · == "placeholder")).getD false then "directive" else park
  let value (n : Nat) (s₁ : SurfPos) := tBlockNode (n + 1) .blockOut s₁ ++ lift sSLComments s₁
  -- a comment's text is behind a blank
  let blank := ((i.toList.take s.offset).getLast?.map fun c => c == ' ' || c == '\t').getD false
  let done := (sp, []) :: lift sSLComments sp ++
    (if blank then lift (gseq sCommentText (gseq sBComment (gstar sLComment))) sp else [])
  let done := done.filter fun (e, _) => e != sp || sp.chars.isEmpty || sp.col == 0
  -- a key is on one line
  let keyOk := s.simpleKey.possible && s.simpleKey.pos.line == s.line
  let k := s.simpleKey.pos.col
  let key := if keyOk then
      bindT (bindR (gseq (gopt sSepInLine) (glit ':') sp) (value k)) (tCompactMapTail k) else []
  let propKey := if keyOk then
      bindT (bindT (bindR (sSepInLine sp) fun s₁ => bindT (tFlowNode 0 .blockKey s₁) (lift (gopt sSepInLine)))
        fun s₂ => bindR (glit ':' s₂) (value k)) (tCompactMapTail k) else []
  let node : List (SurfPos × List Event) := match park with
    | "streamStart" => if props.isEmpty then tseq (lift sDocumentPrefix) (topt tAnyDocument) sp else tBareDocument sp
    | "documentStart" => tExplicitBody sp
    | "documentEnd" => tseq (lift sSLComments) (tseq (lift (gstar sLComment)) (topt tAnyDocument)) sp
    | "directive" | "placeholder" => bindT (tseq (lift (fun s => (gstar sLComment s ++ sSLComments s).eraseDups)) (tstar tDirective) sp) fun s₁ =>
        (bindR (sDirectivesEnd s₁) tExplicitBody).map fun (s', e) => (s', Event.beginDocument :: e)
    | "value" => if pendingExplicit i s then tBlockIndented w .blockOut sp else value w sp
    | "blockEntry" => tBlockIndented w .blockIn sp
    | "key" => tBlockIndented w .blockOut sp
    | _ => []
  if props.isEmpty then
    match park with
    | "scalar" | "alias" | "flowSequenceEnd" | "flowMappingEnd" => (done ++ key).eraseDups
    | _ => node.eraseDups
  else
    -- behind properties: the node's content on a later line
    let content := [if noLevel then 0 else w + 1].flatMap fun n => bindR (sSeparate n .flowOut sp) fun s₁ =>
      if topTab n sp s₁ then bindT (tFlowNode n .flowOut s₁) (lift sSLComments) else []
    -- behind properties: the collection they belong to, on the later lines
    let n₀ := if park == "streamStart" || park == "documentStart" then 0 else w + 1
    let coll := bindR (sSLComments sp) fun s₂ => (List.range (i.length + 1)).flatMap fun m =>
      tBlockSeqEntries ((if park == "value" || park == "key" then n₀ - 1 else n₀) + m) s₂ ++ tBlockMapEntries (n₀ + m) s₂
    -- behind the properties of an empty implicit key: its `:` and value, at the properties' column
    let k' := (props.getLast?.map (·.pos.col)).getD 0
    let emptyKey := bindT (bindR (gseq (gopt sSepInLine) (glit ':') sp) (value k')) (tCompactMapTail k')
    let next := (sp.chars.dropWhile fun c => c == ' ' || c == '\t').head?
    let other := done ++ content ++ coll ++ node
    let keys := propKey ++ emptyKey
    -- an alias has no properties
    if next == some '*' then [] else (other ++ keys).eraseDups

/-- item 847, the table inside flow: the innermost entry's rest by the last token, each open
collection's tail, then what follows a node read from the outermost opener's start -/
def owedFlow (i : String) (s : ScannerState) : List (SurfPos × List Event) :=
  let sp := posAt i s.offset s.col
  let w := topWidth s
  let levels := L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf s
  let isProp := fun (tk : Positioned YamlToken) => tokName tk == "anchor" || tokName tk == "tag"
  let real := s.tokens.toList.reverse.filter fun tk => tokName tk != "placeholder" && tokName tk != "blockEnd"
  let last := (real.head?.map tokName).getD "none"
  let stack := s.flowStack.toList.reverse
  -- the tokens in front of the outermost open collection, its start and the token in front of it
  let rec outer : List (Positioned YamlToken) → Nat → List (Positioned YamlToken) → List (Positioned YamlToken)
    | tk :: r, d, acc =>
      let nm := tokName tk
      if nm == "flowSequenceStart" || nm == "flowMappingStart" then outer r (d + 1) (if d == 0 then tk :: r else acc)
      else if nm == "flowSequenceEnd" || nm == "flowMappingEnd" then outer r (d - 1) acc
      else outer r d acc
    | [], _, acc => acc
  -- `outer` reads forward: reverse back
  let fwd := real.reverse
  let fromOpen := outer fwd 0 []
  let before := (fwd.take (fwd.length - fromOpen.length)).reverse
  let line₀ := (fromOpen.head?.map (·.pos.line)).getD 0
  let front := before.dropWhile fun tk => isProp tk && tk.pos.line == line₀
  let start := (((before.take (before.length - front.length)).getLast?.map (·.pos)).getD
    ((fromOpen.head?.map (·.pos)).getD default))
  let n := if levels.isEmpty then 0 else w + 1
  let value (m : Nat) (s₁ : SurfPos) := tBlockNode (m + 1) .blockOut s₁ ++ lift sSLComments s₁
  let opt (f : T) : T := fun s => (s, []) :: f s
  [(YamlContext.flowIn, false), (.flowKey, true)].flatMap fun (c, isKey) =>
    let osep := gopt (sSeparate n c)
    let node := tFlowNode n c
    let colonVal : T := fun s => bindR (gseq osep (glit ':') s) (opt fun s₁ => bindR (osep s₁) node)
    -- in a sequence the pair's key and `:` are on one line
    let colonHere (json : Bool) : T := fun s₀ =>
      let val : T := opt fun s₁ => bindR ((if json then osep else sSeparate n c) s₁) node
      if stack.head? == some true then
        if s.simpleKey.possible && s.simpleKey.pos.line == s.line then
          bindR (gseq (gopt sSepInLine) (glit ':') s₀) val else []
      else bindR (gseq osep (glit ':') s₀) val
    -- a quoted scalar or a closed collection takes its value unseparated
    let json := last == "flowSequenceEnd" || last == "flowMappingEnd" ||
      (last == "scalar" && ((real.head?.map fun tk => (posAt i tk.pos.offset 0).chars.head?).getD none).any
        fun ch => ch == '"' || ch == '\'')
    let close₀ := lift (glit (if stack.head? == some true then ']' else '}'))
    let whole := match stack.head? with
      | some true => bindR (osep sp) (tFlowSeqEntry n c) | some false => bindR (osep sp) (tFlowMapEntry n c) | none => []
    -- `(the entry's rest, the collection closed with no entry)`
    let (entry, closed) : List (SurfPos × List Event) × List (SurfPos × List Event) := match last with
      | "flowSequenceStart" | "flowMappingStart" | "flowEntry" => (whole, bindR (osep sp) close₀)
      | "value" => ((sp, []) :: bindR (osep sp) node, [])
      | "scalar" | "alias" | "flowSequenceEnd" | "flowMappingEnd" =>
        ((sp, []) :: (colonHere json sp), [])
      | _ => ((sp, []) :: bindT (bindR (osep sp) node) (opt colonVal) ++ colonVal sp, [])
    let tail (isSeq : Bool) (acc : List (SurfPos × List Event)) :=
      let close := lift (glit (if isSeq then ']' else '}'))
      let entries := if isSeq then tFlowSeqEntries n c else tFlowMapEntries n c
      bindT acc fun s => bindR (osep s) fun s₁ =>
        close s₁ ++ bindR (gseq (glit ',') osep s₁) fun s₂ => close s₂ ++ bindT (entries s₂) close
    let inner := match stack with
      | [] => []
      | top :: rest =>
        rest.foldl (fun acc isSeq => (tail isSeq (bindT acc (opt colonVal))).eraseDups)
          ((tail top entry ++ closed).eraseDups)
    bindT inner fun s₁ =>
      if isKey then
        bindT (bindR (gseq (gopt sSepInLine) (glit ':') s₁) (value start.col)) (tCompactMapTail start.col)
      else
        lift sSLComments s₁ ++
          (if s₁.chars.isEmpty || s₁.col == 0 then [(s₁, [])] else [])

/-- the mapping level of width `w` holds a `?` entry with no `:` yet -/
def explicitOpen (i : String) (s : ScannerState) (w : Nat) : Bool :=
  let after := s.tokens.toList.reverse.takeWhile fun tk => !(tokName tk == "key" && tk.pos.col == w)
  let key := (s.tokens.toList.reverse.drop after.length).head?
  (key.map fun k => (posAt i k.pos.offset 0).chars.head? == some '?' &&
    (after.getLast?.map (·.pos.offset != k.pos.offset)).getD true).getD false &&
  !after.any fun tk => tokName tk == "value" && tk.pos.col == w

/-- `owedRest`, where a level with a `?` entry and no `:` yet may take its `:` and value first -/
def owedRestX (i : String) (s : ScannerState) (heads : List (SurfPos × List Event)) : List (SurfPos × List Event) :=
  let tails := (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf s).foldl (fun acc e =>
    let acc := if !e.isSeq && explicitOpen i s e.width then
        (acc ++ bindT acc fun s₂ => bindR (sIndent e.width s₂) fun s₃ => bindR (glit ':' s₃) fun s₄ =>
          if decide (L4YAML.Proofs.Serialization.TraceOf.BlockExplicitValueAt s₄) then tBlockIndented e.width .blockOut s₄
          else []).eraseDups
      else acc
    (bindT acc (if e.isSeq then tCompactSeqTail e.width else tCompactMapTail e.width)).eraseDups) heads
  (bindT tails (tseq (tstar tDocumentSuffix) (tstar streamStep))).filter fun (e, _) => e.chars.isEmpty

/-- the cursor part: the park's production, then the open levels' tails, read the rest of the input -/
def owedCursor (i : String) (s : ScannerState) : Bool :=
  !(owedRestX i s (if s.flowLevel == 0 then owedPark i s else (owedFlow i s).eraseDups)).isEmpty

def realToks (s : ScannerState) : List (Positioned YamlToken) :=
  s.tokens.toList.reverse.filter fun tk => tokName tk != "placeholder" && tokName tk != "blockEnd"

/-- how many states back the pending node (its properties, then a scalar, an alias or a closed flow
collection) started, along a reversed walk whose head is the state -/
def nodeBack : List ScannerState → Nat
  | s :: earlier =>
    let isProp := fun (tk : Positioned YamlToken) => tokName tk == "anchor" || tokName tk == "tag"
    let real := realToks s
    let nm := (real.head?.map tokName).getD ""
    let body := if ["scalar", "alias", "flowSequenceEnd", "flowMappingEnd"].contains nm then afterNode real 0 else real
    let target := (body.dropWhile isProp).length
    if target == real.length then 0
    else (earlier.takeWhile fun s₀ => (realToks s₀).length > target).length + 1
  | [] => 0

/-- the open block collections read off a token list alone, innermost first -/
def tokLevels (toks : List (Positioned YamlToken)) : List (Nat × Bool) :=
  toks.foldl (fun acc tk =>
    let nm := tokName tk
    if nm == "blockSequenceStart" then (tk.pos.col, true) :: acc
    else if nm == "blockMappingStart" then (tk.pos.col, false) :: acc
    else if nm == "blockEnd" then acc.drop 1 else acc) []

/-- the state at the pending node's start, rebuilt from the current state and the input alone: the tokens
in front of the node, the levels they leave open, the cursor behind the last of them when it is an
indicator or a marker (`none` otherwise), no simple key -/
def rewind (i : String) (s : ScannerState) : Option ScannerState :=
  let isProp := fun (tk : Positioned YamlToken) => tokName tk == "anchor" || tokName tk == "tag"
  let isReal := fun (tk : Positioned YamlToken) => tokName tk != "placeholder" && tokName tk != "blockEnd"
  let real := realToks s
  let nm := (real.head?.map tokName).getD ""
  let body := if ["scalar", "alias", "flowSequenceEnd", "flowMappingEnd"].contains nm then afterNode real 0 else real
  let target := (body.dropWhile isProp).length
  if target == real.length then none else
  -- the prefix through the `target`-th real token
  let rec cutAt : List (Positioned YamlToken) → Nat → List (Positioned YamlToken)
    | _, 0 => []
    | tk :: r, k + 1 => tk :: cutAt r (if isReal tk then k else k + 1)
    | [], _ => []
  let pre := cutAt s.tokens.toList target
  match pre.getLast? with
  | none => none
  | some last =>
    let width : Option Nat := match tokName last with
      | "value" | "blockEntry" | "key" | "flowEntry" | "flowSequenceStart" | "flowMappingStart"
      | "flowSequenceEnd" | "flowMappingEnd" => some 1
      | "documentStart" | "documentEnd" => some 3
      | "streamStart" => some 0
      | _ => none
    -- behind a scalar or an alias the cursor is not kept: the start of the node's line, when it is a later one
    let node := (s.tokens.toList.drop pre.length).find? isReal
    let lineStart : Option Nat := node.bind fun (tk : Positioned YamlToken) =>
      if tk.pos.line > last.pos.line then some (tk.pos.offset - tk.pos.col) else none
    (match width with | some wd => some (last.pos.offset + wd) | none => lineStart).map fun off =>
      let before := i.toList.take off
      let isBreak := fun (c : Char) => c == '\n' || c == '\r'
      let line := match width with
        | some _ => (before.filter (· == '\n')).length + ((before.zip (before.drop 1 ++ [' '])).filter fun (a, b) => a == '\r' && b != '\n').length
        | none => (node.map fun (tk : Positioned YamlToken) => tk.pos.line).getD 0
      let col := (before.reverse.takeWhile (!isBreak ·)).length
      let indents := (tokLevels pre).reverse.map fun (cq : Nat × Bool) => ({ column := Int.ofNat cq.1, isSequence := cq.2 } : IndentEntry)
      { s with tokens := pre.toArray, offset := off, line := line, col := col,
               indents := (#[{ column := -1, isSequence := false }] : Array IndentEntry) ++ indents.toArray,
               simpleKey := { s.simpleKey with possible := false } }

/-- the second instance, read off the current state alone: the cursor part at the rebuilt start state;
behind a scalar or an alias with the node on its line there is none to hold -/
def owedStart (i : String) (s : ScannerState) : Bool :=
  let isProp := fun (tk : Positioned YamlToken) => tokName tk == "anchor" || tokName tk == "tag"
  let real := realToks s
  let nm := (real.head?.map tokName).getD ""
  let body := if ["scalar", "alias", "flowSequenceEnd", "flowMappingEnd"].contains nm then afterNode real 0 else real
  if (body.dropWhile isProp).length == real.length then true
  else ((rewind i s).map (owedCursor i ·)).getD false

/-- `(reaches the end, with the trace's events)` at a state of a scan whose one trace is `t` -/
def owedAt (i : String) (t : List Event) (s : ScannerState) (wide : Bool) (park : Bool := false) : Bool × Bool :=
  let heads := if park then (if s.flowLevel == 0 then owedPark i s else (owedFlow i s).eraseDups)
    else ((owedRoutesAt i s wide).flatMap (·.2.2)).eraseDups
  let r := if park then owedRestX i s heads else owedRest s heads
  let ev := (goOut s.tokens.toList []).1
  (!r.isEmpty, r.any fun (_, e) => ev ++ e == t)

def lastTok (s : ScannerState) : String :=
  match s.tokens.back? with
  | some tk => ((toString (repr tk.val)).splitOn " ").headD "" |>.replace "L4YAML.YamlToken." ""
  | none => "none"

/-- the cases that read the trace at a state, each named with its indentation less the innermost open level's width -/
def owedCases (i : String) (t : List Event) (s : ScannerState) : List String :=
  let ev := (goOut s.tokens.toList []).1
  let w : Int := topWidth s
  ((owedRoutesAt i s true).filterMap fun (name, n, hs) =>
    if (owedRest s hs).any fun (_, e) => ev ++ e == t then
      some (match n with | some n => s!"{name}{(n : Int) - w}" | none => name)
    else none).eraseDups

/-- what a case may be read off: the last token and the innermost open level's kind -/
def owedKey (s : ScannerState) : String :=
  let top := match (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf s).head? with
    | some e => if e.isSeq then "seq" else "map" | none => "none"
  s!"{lastTok s}/{top}"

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
  | .documentEnd => tseq (lift sSLComments) (tseq (lift (gstar sLComment)) (topt tAnyDocument))
  | .directive =>
    tseq (lift fun a => (gstar sLComment a ++ sSLComments a).eraseDups) (tseq (tstar tDirective)
      (tseq (lift sDirectivesEnd) tExplicitBody))
  | .value => if L4YAML.Tests.Guards.OwedStatement.explicitKey i s w then tBlockIndented w .blockOut else val w
  | .blockEntry => tBlockIndented w .blockIn
  | .key => tBlockIndented w .blockOut
  | .finished | .other => nope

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
    let k' := ((L4YAML.Tests.Guards.OwedStatement.propsOf s).getLast?.map (·.pos.col)).getD 0
    let next := ((L4YAML.Tests.Guards.OwedStatement.surf i s).chars.dropWhile fun c => c == ' ' || c == '\t').head?
    gd (next != some '*')
      (talt (done blank) (talt content (talt coll (talt (node i s)
        (talt (gd (L4YAML.Tests.Guards.OwedStatement.keyOk s) (propKey k)) (colonVal k'))))))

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
  match (((L4YAML.Tests.Guards.OwedStatement.realToks s).head?.map (·.val)) : Option YamlToken) with
  | some YamlToken.flowSequenceStart | some YamlToken.flowMappingStart | some YamlToken.flowEntry =>
    (whole, tseq (oSep n c) (close top))
  | some YamlToken.value => (optT (tseq (oSep n c) node), nope)
  | some v => if L4YAML.Tests.Guards.OwedStatement.finished v then (optT colonHere, nope) else (open_, nope)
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

/-- the fields the two rebuilds of the pending node's start differ on -/
def rewindDiff (i : String) (s : ScannerState) : List String :=
  match rewind i s, L4YAML.Tests.Guards.OwedStatement.rewind i s with
  | none, none => []
  | some a, some b =>
    (if a.tokens.toList.map (fun t => (t.val, t.pos.offset)) != b.tokens.toList.map (fun t => (t.val, t.pos.offset)) then ["tokens"] else []) ++
    (if a.offset != b.offset then ["offset"] else []) ++ (if a.line != b.line then ["line"] else []) ++
    (if a.col != b.col then ["col"] else []) ++
    (if a.indents.toList.map (fun e => (e.column, e.isSequence)) != b.indents.toList.map (fun e => (e.column, e.isSequence)) then ["indents"] else []) ++
    (if a.flowStack != b.flowStack then ["flowStack"] else [])
  | _, _ => ["defined"]
end P868B

/-- Item 885: the directed inputs for the arms the sweeps reach thinly (directives, document markers, aliases,
block scalars, tags, quoted scalars) and for the explicit `?` in flow, item 884's forms among them. -/
def owedDirected : List String :=
  ["%YAML 1.2\n---\na", "%TAG !e! tag:e,2000:\n---\n!e!x a\n...\n", "%YAML 1.2\n---\n",
   "%YAML 1.2\n%TAG !e! tag:e,2000:\n---\na", "%YAML 1.2 # c\n---\na", "%YAML 1.2\n# c\n---\na",
   "a\n...\n%YAML 1.2\n---\nb", "--- !t &x a\n...\n%YAML 1.2\n---\n*x", "--- a\n...\n--- b\n...\n",
   "---\n- a\n...\n", "a\n...\n", "--- |\n a\n...\n", "--- >\n a\n", "- |\n a\n- >-\n b\n", "a: |+\n b\n",
   "&a b\n", "- &a b\n- *a\n", "&a x: *a\n", "a: &b c\nd: *b\n", "[&a b, *a]", "{&a b: *a}", "- &a\n  - b\n- *a\n",
   "!t a", "- !t a\n- !!str b\n", "!t\n- a\n", "a: !t b\n", "\"a\"", "- \"a\"\n- 'b'\n", "\"a\": 'b'\n",
   "['a', \"b\"]", "{\"a\": 'b'}", "'a': b\n", "[a, b]", "[[a], [b]]", "{a: b, c: d}", "{a: [b, c]}",
   "[{a: b}, {c: d}]", "[a: b, c: d]", "[]", "{}", "? a\n: b\n", "? - a\n: - b\n", "- ? a\n  : b\n",
   "? |\n a\n: b\n", "[? a]", "{? a: b}", "{? a}", "[? : b]", "[? &x : b]", "[? !t : b]", "[a, ? b]", "[? a: b]",
   "[?\na: b]", "[? \"a\": b]", "[? 'a': b]", "[? [a]: b]", "[? {a: b}: c]", "[? &x a: b]", "[? !t a: b]",
   "[&a b, ? *a : c]", "[a, ? b: c]", "{a: [? b: c]}", "[? []:a]", "{? []:a}", "{? \"a\"\n:b}", "[? \"a\":b]",
   "[? {}:a]",
   -- item 888: a reserved directive, `?` entries on two lines and nested, and the members of `P887`'s rows
   "%FOO x\n---\na", "%YAML 1.2\n--- [? a: b]", "[? a\n: b]", "[? a]", "[? a, b]", "[a, ? b: c, d]", "[[? a: b]]",
   "[? [? a: b]: c]", "{a: {? b: c}}", "[? a: [b]]", "[? a : b]", "[&x ,]", "{\"a\"\n:b}", "{\"a\"\n: b}", "[\"a\" :b]",
   "{\"a\" :b}", "{[a]\n:b}", "[\"a\":b]", "{\"a\":b}",
   -- item 889's `%TAG` forms that scan
   "%TAG ! a #%\n---", "%TAG ! a # a\n---", "%TAG !\n---", "%TAG ! #a\n---", "%TAG ! #%41\n---"]

/-- Item 885: the leaves of the premise-free step, one field behind one arm, on every step of an input
with a trace: the steps from a state in `Owed`'s twin, the fields that fail behind them, and the steps
from a state off it. -/
def owedArms (ins : List String) (limit : Nat) : IO Unit := do
  let arms := L4YAML.Tests.Guards.OwedStepSplit.Arm.all
  let mut cnt : Array (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := Array.replicate arms.length (0, 0, 0, 0, 0, 0, 0)
  let mut wit : Array (List String) := Array.replicate arms.length []
  let mut inputs := 0
  let mut noArm := 0
  for i in ins do
    if !(traces i).isEmpty then
      inputs := inputs + 1
      let w := walk i
      for (s, s') in w.zip (w.drop 1) do
        match (L4YAML.Tests.Guards.OwedStepSplit.armOf s).bind fun a => arms.idxOf? a with
        | some k =>
          if P868B.owedB i s then
            let f1 := !decide (L4YAML.Tests.Guards.OwedStatement.IndentReplay s')
            let f2 := !decide (L4YAML.Proofs.FlowReplay.FlowReplay s')
            let f3 := !P868B.cursorB i s'
            let f4 := !P868B.startB i s'
            let pend := decide (L4YAML.Tests.Guards.OwedStatement.Pending s')
            let B := fun (b : Bool) => if b then 1 else 0
            cnt := cnt.modify k fun (st, a, b, c, d, e, o) => (st + 1, a + B f1, b + B f2, c + B f3, d + B f4, e + B pend, o)
            if (f1 || f2 || f3 || f4) && wit[k]!.length < limit && !wit[k]!.contains (repr i).pretty then
              wit := wit.modify k (· ++ [(repr i).pretty])
          else cnt := cnt.modify k fun (st, a, b, c, d, e, o) => (st, a, b, c, d, e, o + 1)
        | none => noArm := noArm + 1
  IO.println s!"swept {inputs} inputs with a trace; steps with no arm: {noArm}"
  for (a, k) in arms.zip (List.range arms.length) do
    let (st, f1, f2, f3, f4, pend, o) := cnt[k]!
    IO.println s!"  {L4YAML.Tests.Guards.OwedStepSplit.short (repr a)}: steps {st}, off indents {f1} flow {f2} here {f3} start {f4}; into a pending state {pend}; steps from a state off Owed {o} {wit[k]!}"

def showAt (i : String) : String :=
  let ts := traces i
  let v := match refusal i with | some (k, n) => s!"refused {k} {n}" | none => "scans"
  s!"{repr i}: {v}, {ts.length} trace(s), member={member i}"

public def main (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    let mut bad := 0
    for (k, ins) in named do
      for i in ins do
        let hit := (refusal i).map (·.1) == some k
        if !hit then bad := bad + 1
        IO.println s!"{if hit then "ok " else "BAD"} {k} {showAt i}"
      if ins.isEmpty then IO.println s!"--  {k} no input found that is refused with it"
    IO.println s!"{named.length} constructors, {bad} input(s) not refused with their constructor"
    return if bad == 0 then 0 else 1
  | "--at" :: rest =>
    for a in rest do
      let i := unescape a
      IO.println (showAt i)
      for t in traces i do IO.println s!"  wf={wf t} {repr t}"
    return 0
  | "--sweep" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 3
    let alpha := (unescape alpha).toList.eraseDups
    let mut raised : Array Nat := Array.replicate 47 0
    let mut mem : Array Nat := Array.replicate 47 0
    let mut names : Array String := Array.replicate 47 ""
    let mut total := 0
    let mut scans := 0
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        total := total + 1
        let i := String.ofList cs
        match refusal i with
        | none => scans := scans + 1
        | some (k, nm) =>
          raised := raised.modify k (· + 1)
          names := names.set! k nm
          if member i then
            if mem[k]! < limit then IO.println s!"MEMBER {k} {nm} {repr i}"
            mem := mem.modify k (· + 1)
    IO.println s!"swept {total} inputs, {scans} scan"
    for k in List.range 47 do
      if raised[k]! > 0 then IO.println s!"  {k} {names[k]!}: refused {raised[k]!}, members {mem[k]!}"
    return 0
  | "--fingerprint" :: rest =>
    -- Item 890: `--members` also reads the mirror on the inputs `scan` accepts (a second hash).
    let (all, rest) := match rest with | "--members" :: r => (true, r) | r => (false, r)
    -- Item 889: per constructor, the inputs `scan` refuses, the mirror's members among them, and the
    -- inputs `scanIx` refuses with the same constructor; one hash over every (input, verdicts) row.
    let inputs := sweepInputs rest
    let mut raised : Array Nat := Array.replicate 47 0
    let mut raisedIx : Array Nat := Array.replicate 47 0
    let mut same : Array Nat := Array.replicate 47 0
    let mut mem : Array Nat := Array.replicate 47 0
    let mut names : Array String := Array.replicate 47 ""
    let mut total := 0
    let mut fp : UInt64 := 7
    let mut members := 0
    let mut fpm : UInt64 := 7
    for i in inputs do
      total := total + 1
      if all then
        let m := member i
        if m then members := members + 1
        fpm := mixHash fpm (hash (i, m))
      let ix := refusalIx i
      if let some k := ix then raisedIx := raisedIx.modify k (· + 1)
      let mut m := false
      let r := refusal i
      if let some (k, nm) := r then
        raised := raised.modify k (· + 1)
        names := names.set! k nm
        if ix == some k then same := same.modify k (· + 1)
        m := member i
        if m then
          IO.println s!"MEMBER {k} {nm} {repr i}"
          mem := mem.modify k (· + 1)
      fp := mixHash fp (hash (i, r.map (·.1), ix, m))
    IO.println s!"swept {total} inputs, fingerprint {fp}"
    if all then IO.println s!"mirror members {members}, fingerprint {fpm}"
    for k in List.range 47 do
      if raised[k]! + raisedIx[k]! > 0 then
        IO.println s!"  {k} {names[k]!}: refused {raised[k]!}, members {mem[k]!}, \
          indexed {raisedIx[k]!}, both {same[k]!}"
    return if mem.any (· > 0) then 1 else 0
  | "--ahead" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 10
    let alpha := (unescape alpha).toList.eraseDups
    let mut total := 0
    let mut one := 0
    let mut states := 0
    let mut bad := 0
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        total := total + 1
        let i := String.ofList cs
        match traces i with
        | [t] =>
          one := one + 1
          for s in walk i do
            states := states + 1
            let ev := (goOut s.tokens.toList []).1
            if !ev.isPrefixOf t then
              bad := bad + 1
              if bad ≤ limit then IO.println s!"AHEAD {repr i} at offset {s.offset}: {repr ev} not a prefix of {repr t}"
        | _ => pure ()
    IO.println s!"swept {total} inputs, {one} with one trace, {states} states, {bad} not a prefix"
    return if bad == 0 then 0 else 1
  | "--key" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 10
    let alpha := (unescape alpha).toList.eraseDups
    let mut total := 0
    let mut r43 := 0
    let mut r43ix := 0
    let mut states := 0
    let mut onLine := 0
    let mut bad := 0
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        total := total + 1
        let i := String.ofList cs
        if (refusal i).map (·.1) == some 43 then
          r43 := r43 + 1
          if r43 ≤ limit then IO.println s!"RAISED 43 {repr i}"
        if refusalIx i == some 43 then
          r43ix := r43ix + 1
          if r43ix ≤ limit then IO.println s!"RAISED 43 (indexed) {repr i}"
        for s in walk i do
          states := states + 1
          if !s.inFlow && s.explicitKeyLine == some s.line then onLine := onLine + 1
          if !keyUp s then
            bad := bad + 1
            if bad ≤ limit then IO.println s!"KEYUP {repr i} at offset {s.offset}"
    IO.println s!"swept {total} inputs: {r43} refused with 43, {r43ix} by the indexed scanner; {states} states, {onLine} on a pending `?`'s line in block context, {bad} break KeyUp"
    return if r43 + r43ix + bad == 0 then 0 else 1
  | "--owed-safe" :: n :: alpha :: _ =>
    -- at the state a scan is refused from: does the twin still read the rest of the input to its end?
    let alpha := (unescape alpha).toList.eraseDups
    let mut by_ : Std.HashMap Nat (Nat × Nat × Nat × List String) := {}
    let mut depth : Std.HashMap (Nat × String) Nat := {}
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        let i := String.ofList cs
        match refusal i, (walk i).getLast? with
        | some (k, _), some s =>
          let (r, h, hm, w) := by_.getD k (0, 0, 0, [])
          let holds := (owedAt i [] s false true).1
          -- how many states back from the refused one the table last fails (0 = at it)
          let back := ((walk i).reverse.map fun s' => (owedAt i [] s' false true).1).takeWhile id |>.length
          let mem := member i
          if !mem then
            let d := if back < (walk i).length then toString back else "never"
            by_ := by_.insert k (r + 1, h + (if holds then 1 else 0), hm,
              if w.any (·.startsWith s!"{d}:") then w else w ++ [s!"{d}: {repr i}"])
            depth := depth.insert (k, d) (depth.getD (k, d) 0 + 1)
        | _, _ => pure ()
    for (k, r, h, hm, w) in by_.toList.mergeSort (·.1 ≤ ·.1) do
      let _ := hm
      let ds := (depth.toList.filter (·.1.1 == k)).map fun ((_, d), c) => s!"{d}×{c}"
      IO.println s!"  {k}: {r} refused non-members, {h} hold at the refused state; states back to the last failure {ds} {w}"
    return 0
  | "--owed-split" :: n :: alpha :: more =>
    let rebuilt := more.contains "rebuilt"
    -- the cursor part at a state and at the state its pending node started from: members, then refusals
    let alpha := (unescape alpha).toList.eraseDups
    let mut mStates := 0
    let mut mBad : List String := []
    let mut by_ : Std.HashMap Nat (Nat × Nat × Nat × Nat × List String) := {}
    let mut backs : Std.HashMap Nat Nat := {}
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        let i := String.ofList cs
        let rw := (walk i).reverse
        let mem := member i
        if mem && (traces i).length == 1 then
          for s in rw do
            mStates := mStates + 1
            if !owedCursor i s || (rebuilt && !owedStart i s) then mBad := mBad ++ [s!"{repr i} at {s.offset}"]
        match refusal i, rw with
        | some (k, _), s :: _ =>
          if !mem then
            let (r, c, st, both, w) := by_.getD k (0, 0, 0, 0, [])
            let here := owedCursor i s
            let b := nodeBack rw
            let atStart := if rebuilt then owedStart i s
              else (rw[b]?.map (owedCursor i ·)).getD true
            if here && !atStart then backs := backs.insert b (backs.getD b 0 + 1)
            by_ := by_.insert k (r + 1, c + (if !here then 1 else 0), st + (if here && !atStart then 1 else 0),
              both + (if here && atStart then 1 else 0),
              if here && atStart && w.length < 3 then w ++ [s!"{repr i}"] else w)
        | _, _ => pure ()
    IO.println s!"member states {mStates}, cursor part fails at {mBad.length} {mBad.take 5}"
    for (k, r, c, st, both, w) in by_.toList.mergeSort (·.1 ≤ ·.1) do
      IO.println s!"  {k}: {r} refused non-members; cursor part fails at the refused state {c}, only at the node's start {st}, at neither {both} {w}"
    IO.println s!"  states back to the node's start [back×count]: {backs.toList.mergeSort (·.1 ≤ ·.1)}"
    return 0
  | "--owed-prop-at" :: rest =>
    -- item 868: the four fields of `P868B.owedB` at every state of each input's walk
    let O := fun (b : Bool) => if b then "1" else "0"
    for a in rest do
      let i := unescape a
      IO.println (showAt i)
      for s in walk i do
        IO.println s!"  offset {s.offset} indents={O (decide (L4YAML.Tests.Guards.OwedStatement.IndentReplay s))} flow={O (decide (L4YAML.Proofs.FlowReplay.FlowReplay s))} cursor={O (P868B.cursorB i s)} pending={O (decide (L4YAML.Tests.Guards.OwedStatement.Pending s))} start={O (P868B.startB i s)} start847={O (owedStart i s)}"
    return 0
  | "--owed-prop" :: n :: alpha :: rest =>
    -- item 868: the twin of `OwedStatement.Owed` (`P868B.owedB`) on every state of every scan's walk
    let limit := (rest.head?.map String.toNat!).getD 5
    let alpha := (unescape alpha).toList.eraseDups
    let names := ["indents replay", "flow replay", "cursor twin ≠ item 847's", "start twin ≠ item 847's",
      "rewind ≠ item 847's", "rewind's flow stack ≠ the replay of its tokens", "rewind's cursor not the input's",
      "member state off Owed", "step off Owed, member", "step off Owed, non-member",
      "seed in Owed, non-member"]
    let mut cnt : Array Nat := Array.replicate names.length 0
    let mut wit : Array (List String) := Array.replicate names.length []
    let mut inputs := 0
    let mut states := 0
    let mut mStates := 0
    let mut steps := 0
    let mut refusedAt : Std.HashMap Nat (Nat × Nat × List String) := {}
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        let i := String.ofList cs
        inputs := inputs + 1
        let w := walk i
        let mem := member i
        let os := w.map fun s => P868B.owedB i s
        let mut hits : List Nat := []
        let mut idx := 0
        for s in w do
          states := states + 1
          if mem then mStates := mStates + 1
          if !decide (L4YAML.Tests.Guards.OwedStatement.IndentReplay s) then hits := 0 :: hits
          if !decide (L4YAML.Proofs.FlowReplay.FlowReplay s) then hits := 1 :: hits
          if P868B.cursorB i s != owedCursor i s then hits := 2 :: hits
          if P868B.startB i s != owedStart i s then hits := 3 :: hits
          if !(P868B.rewindDiff i s).isEmpty then hits := 4 :: hits
          match L4YAML.Tests.Guards.OwedStatement.rewind i s with
          | some s₀ =>
            if s₀.flowStack.toList != L4YAML.Proofs.FlowReplay.flowReplay s₀.tokens then hits := 5 :: hits
            if L4YAML.Tests.Guards.PositionalStepFacts.cursorOf i s₀.offset != (s₀.line, s₀.col) then hits := 6 :: hits
          | none => pure ()
          if mem && !os[idx]! then hits := 7 :: hits
          if idx > 0 && os[idx - 1]! && !os[idx]! then
            steps := steps + 0
            hits := (if mem then 8 else 9) :: hits
          if idx > 0 then steps := steps + 1
          if idx == 0 && !mem && os[idx]! then hits := 10 :: hits
          idx := idx + 1
        for h in hits do
          cnt := cnt.modify h (· + 1)
          if wit[h]!.length < limit && !wit[h]!.contains (repr i).pretty then wit := wit.modify h (· ++ [(repr i).pretty])
        match refusal i, w.getLast? with
        | some (k, _), some s =>
          if !mem then
            let (r, h, ws) := refusedAt.getD k (0, 0, [])
            let holds := P868B.owedB i s
            refusedAt := refusedAt.insert k (r + 1, h + (if holds then 1 else 0),
              if holds && ws.length < limit then ws ++ [(repr i).pretty] else ws)
        | _, _ => pure ()
    IO.println s!"swept {inputs} inputs, {states} states ({mStates} of members), {steps} steps"
    for (nm, k) in names.zip (List.range names.length) do
      IO.println s!"  {nm}: {cnt[k]!} {wit[k]!}"
    for (k, r, h, ws) in refusedAt.toList.mergeSort (·.1 ≤ ·.1) do
      IO.println s!"  refused {k}: {r} non-members, Owed holds at the refused state {h} {ws}"
    return 0
  | "--here-stop" :: rest =>
    -- item 895: per constructor, the refused inputs and those whose cursor twin holds at the refused state
    let mut t : Array (Nat × Nat × List String) := Array.replicate 47 (0, 0, [])
    for i in sweepInputs rest do
      if let (some (k, _), some s) := (refusal i, (walk i).getLast?) then
        let holds := P868B.cursorB i s
        t := t.modify k fun (r, h, w) => (r + 1, h + holds.toNat, if holds && w.length < 5 then w ++ [i] else w)
    for (k, r, h, w) in (List.range 47).zip t.toList do
      if r > 0 then IO.println s!"  {k}: {r} refused, cursor holds at the refused state {h} {repr w}"
    return if [1, 4, 5, 6, 7, 15, 37, 40, 44, 45, 46].all fun k => t[k]!.2.1 == 0 then 0 else 1
  | "--cursor-local" :: rest =>
    -- item 895: per arm, the steps from a state whose cursor twin holds, of any input, and those it fails behind
    let arms := L4YAML.Tests.Guards.OwedStepSplit.Arm.all
    let mut t : Array (Nat × Nat × List String) := Array.replicate arms.length (0, 0, [])
    for i in sweepInputs rest do
      let w := walk i
      for (s, s') in w.zip (w.drop 1) do
        if let some k := (L4YAML.Tests.Guards.OwedStepSplit.armOf s).bind fun a => arms.idxOf? a then
          if P868B.cursorB i s then
            let off := !P868B.cursorB i s'
            t := t.modify k fun (n, o, ws) => (n + 1, o + off.toNat, if off && ws.length < 6 then ws ++ [i] else ws)
    for (a, n, o, ws) in arms.zip t.toList do
      IO.println s!"  {L4YAML.Tests.Guards.OwedStepSplit.short (repr a)}: steps {n}, cursor lost {o} {repr ws}"
    return 0
  | "--owed-arms-at" :: rest =>
    -- item 885: the same on the inputs given (none: `owedDirected`)
    owedArms (if rest.isEmpty then owedDirected else rest.map unescape) 8
    return 0
  | "--owed-arms" :: n :: alpha :: rest =>
    -- item 885: the leaves of the premise-free step on every string up to the length over the alphabet
    let alpha := (unescape alpha).toList.eraseDups
    owedArms ((List.range (n.toNat! + 1)).flatMap fun len => (strs alpha len).map String.ofList)
      ((rest.head?.map String.toNat!).getD 3)
    return 0
  | "--dump" :: rest =>
    for a in rest do
      let i := unescape a
      IO.println (repr i)
      for s in walk i do
        IO.println s!"  off {s.offset} line {s.line} col {s.col} sk {s.simpleKey.possible}@{s.simpleKey.pos.offset} indents {s.indents.toList.map fun e => (e.column, e.isSequence)} toks {s.tokens.toList.map fun tk => (tokName tk, tk.pos.offset, tk.endPos.offset)}"
    return 0
  | "--owed-rewind" :: n :: alpha :: _ =>
    -- which parts of the state at the pending node's start are read off the current state
    let alpha := (unescape alpha).toList.eraseDups
    let names := ["tokens a prefix", "levels equal", "levels: current a suffix", "levels off the token prefix",
      "offset = last token's end", "line = last token's end line", "flow stack equal", "key possible equal", "key pos equal",
      "rebuilt: tokens", "rebuilt: offset", "rebuilt: line and column", "rebuilt: indentation stack",
      "rebuilt: cursor part agrees"]
    let mut pairs := 0
    let mut rebuiltN := 0
    let mut noRebuild : Std.HashMap String Nat := {}
    let mut bad : Std.HashMap String (Nat × List String) := {}
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        let i := String.ofList cs
        let mut rw := (walk i).reverse
        while !rw.isEmpty do
          match rw with
          | s :: rest =>
            let lv := fun (x : ScannerState) =>
              (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.levelsOf x).map fun e => (e.width, e.isSeq)
            let mut checks : List Bool := []
            let b := nodeBack rw
            if b > 0 then
              match rw[b]? with
              | some s₀ =>
                pairs := pairs + 1
                let pre := s.tokens.toList.take s₀.tokens.size
                let lastEnd := (s₀.tokens.toList.getLast?.map (·.endPos)).getD default
                checks := [pre.map tokName == s₀.tokens.toList.map tokName && pre.map (·.pos.offset) == s₀.tokens.toList.map (·.pos.offset),
                  lv s₀ == lv s, (lv s).isSuffixOf (lv s₀), tokLevels pre == lv s₀,
                  s₀.offset == lastEnd.offset, s₀.line == lastEnd.line, s₀.flowStack == s.flowStack,
                  s₀.simpleKey.possible == s.simpleKey.possible, s₀.simpleKey.pos.offset == s.simpleKey.pos.offset]
              | none => pure ()
            else checks := [true, true, true, true, true, true, true, true, true]
            if b > 0 then
              match rw[b]?, rewind i s with
              | some s₀, some r =>
                rebuiltN := rebuiltN + 1
                let kept := !["scalar", "alias"].contains (((realToks s₀).head?.map tokName).getD "")
                checks := checks ++ [r.tokens.toList.map tokName == s₀.tokens.toList.map tokName, !kept || r.offset == s₀.offset,
                  !kept || (r.line == s₀.line && r.col == s₀.col), r.indents == s₀.indents, owedCursor i r == owedCursor i s₀]
              | some s₀, none =>
                let pk := ((realToks s₀).head?.map tokName).getD "none"
                noRebuild := noRebuild.insert pk ((noRebuild.getD pk 0) + 1)
                checks := checks ++ [true, true, true, true, !owedCursor i s₀]
              | _, _ => checks := checks ++ [true, true, true, true, true]
            else checks := checks ++ [true, true, true, true, true]
            for (nm, ok) in names.zip checks do
              if !ok then
                let (c, w) := bad.getD nm (0, [])
                bad := bad.insert nm (c + 1, if w.length < 4 then w ++ [s!"{repr i}@{s.offset}"] else w)
            rw := rest
          | [] => pure ()
    IO.println s!"states with a pending node {pairs}, rebuilt {rebuiltN}, not rebuilt by park {noRebuild.toList}"
    for nm in names do
      let (c, w) := bad.getD nm (0, [])
      IO.println s!"  {nm}: differs at {c} {w}"
    return 0
  | "--owed-cases" :: n :: alpha :: _ =>
    let alpha := (unescape alpha).toList.eraseDups
    -- per key, the distinct lists of cases that read the trace, each with its count and a first input
    let mut by_ : Std.HashMap String (Std.HashMap (List String) (Nat × String)) := {}
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        let i := String.ofList cs
        match traces i with
        | [t] =>
          if wf t then
            for s in walk i do
              if true then
                let cases := owedCases i t s
                let m := by_.getD (owedKey s) {}
                let (c, w) := m.getD cases (0, s!"{repr i} at {s.offset}")
                by_ := by_.insert (owedKey s) (m.insert cases (c + 1, w))
        | _ => pure ()
    let mut bad := 0
    for (k, m) in by_.toList do
      -- a greedy cover: the case read at most of the states left, until none is left
      let mut left := m.toList
      let mut cover : List String := []
      let total := left.foldl (· + ·.2.1) 0
      while !left.isEmpty do
        let names := (left.flatMap (·.1)).eraseDups
        let best := names.foldl (fun (b : String × Nat) nm =>
          let c := (left.filter (·.1.contains nm)).foldl (· + ·.2.1) 0
          if c > b.2 then (nm, c) else b) ("", 0)
        if best.2 == 0 then
          bad := bad + 1
          cover := cover ++ [s!"NONE at {(left.map (·.2.2)).take 3}"]
          left := []
        else
          cover := cover ++ [s!"{best.1}×{best.2}"]
          left := left.filter (!·.1.contains best.1)
      IO.println s!"  {k}: {total} states, cover {cover}"
    IO.println s!"{by_.size} keys, {bad} with a state no case reads"
    return if bad == 0 then 0 else 1
  | "--park-at" :: rest =>
    for a in rest do
      let i := unescape a
      IO.println (showAt i)
      for s in walk i do
        IO.println s!"  offset {s.offset} col {s.col} toks {s.tokens.toList.map tokName} w={topWidth s} sk={s.simpleKey.possible}@{s.simpleKey.pos.col} explicit={pendingExplicit i s} heads={(owedPark i s).map (String.ofList ·.1.chars)} holds={(owedAt i [] s false true).1}"
    return 0
  | "--owed-at" :: rest =>
    for a in rest do
      let i := unescape a
      IO.println (showAt i)
      for t in traces i do
        for s in walk i do
          IO.println s!"  offset {s.offset} {owedKey s} flow={s.flowStack.toList} tight={(owedAt i t s false).2} cases={owedCases i t s} events={repr (goOut s.tokens.toList []).1}"
    return 0
  | "--owed" :: n :: alpha :: rest =>
    let wide := rest.contains "wide"
    let park := rest.contains "park"
    let limit := (rest.head?.map String.toNat!).getD 10
    let alpha := (unescape alpha).toList.eraseDups
    let mut total := 0
    let mut one := 0
    let mut states := 0
    let mut flow := 0
    let mut noEnd := 0
    let mut noEv := 0
    let mut by_ : Std.HashMap String Nat := {}
    for len in List.range (n.toNat! + 1) do
      for cs in strs alpha len do
        total := total + 1
        let i := String.ofList cs
        match traces i with
        | [t] =>
          if wf t then
            one := one + 1
            for s in walk i do
              states := states + 1
              if s.flowLevel != 0 then flow := flow + 1
              if true then
                let (e, v) := owedAt i t s wide park
                if !e then noEnd := noEnd + 1
                if !v then
                  noEv := noEv + 1
                  by_ := by_.insert (lastTok s) (by_.getD (lastTok s) 0 + 1)
                  if noEv ≤ limit then IO.println s!"OWED {repr i} at offset {s.offset} after {lastTok s}: end={e}"
        | _ => pure ()
    IO.println s!"swept {total} inputs, {one} members with one trace, {states} states, {flow} in flow, {noEnd} with no owed end, {noEv} with no owed trace"
    for (k, c) in by_.toList do IO.println s!"  after {k}: {c}"
    return if noEv == 0 then 0 else 1
  | _ =>
    IO.println "usage: scansweep | --at INPUT… | --sweep N ALPHABET [LIMIT] | --ahead N ALPHABET [LIMIT] | --key N ALPHABET [LIMIT] | --owed-split N ALPHABET [rebuilt] | --owed-rewind N ALPHABET | --owed N ALPHABET [LIMIT]"
    return 2
