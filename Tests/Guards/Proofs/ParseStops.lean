module
public import L4YAML.Scanner.Scanner
public import L4YAML.Parser.TokenParser

/-!
# The parser's stops on a token array, MIRRORED (item 856)

A mirror of `parseStream` on token values (no positions, no anchor or tag table, no fuel) that logs,
at every return of a node and every stop of a loop, the site and the index of the token in front.
Beside it, six Boolean facts of a token array (`offK`, `offA`, `offA'`, `offE`, `offN`, `offQ`) and the
per-site follow sets (`follow`, `offB`): the
candidates item 856 prices for "a scanned array is what the parser's sites expect".  Nothing is
proved here and nothing is stated as a `Prop`; `traceenum --stops` and `--stop-arrays` read them on
sweeps and `Tests/AdversarialInstantiation.lean` (`P856`) decides them on its instances.
-/

@[expose] public section

namespace L4YAML.Tests.Guards.ParseStops
open L4YAML

abbrev T := YamlToken

/-- One stop: the site, the index in front (the stop), read off the token values. -/
structure Ev where
  site : String
  at_ : Nat
deriving Repr, BEq, Inhabited

structure St where
  pos : Nat := 0
  log : Array Ev := #[]

inductive Verdict where | ok | e27 (j : Nat) | e36 (j : Nat) | e30 (j : Nat)
deriving Repr, BEq, Inhabited

def pk (ts : Array T) (s : St) : Option T := ts[s.pos]?
def adv (s : St) : St := { s with pos := s.pos + 1 }
def note (s : St) (site : String) : St := { s with log := s.log.push ⟨site, s.pos⟩ }

def isProp : Option T → Bool | some (.anchor _) | some (.tag ..) => true | _ => false

mutual
partial def node (ts : Array T) (s : St) : Except (Verdict × Array Ev) St :=
  match pk ts s with
  | some (.alias _) => .ok (adv s)
  | _ =>
    let pre := s.pos
    let isSeqEntry := pre > 0 && (ts[pre - 1]? == some .blockEntry)
    let s := if isProp (pk ts s) then adv s else s
    let s := if s.pos > pre && isProp (pk ts s) then adv s else s
    match pk ts s with
    | some (.scalar ..) => .ok (adv s)
    | some .blockSequenceStart => do
      let s ← bseqLoop ts (adv s)
      let s := note s "loop.bseq"
      .ok (if pk ts s == some .blockEnd then adv s else s)
    | some .blockMappingStart => do
      let s ← bmapLoop ts (adv s)
      let s := note s "loop.bmap"
      .ok (if pk ts s == some .blockEnd then adv s else s)
    | some .blockEntry =>
      if isSeqEntry then .ok s else do
        let s ← iseqLoop ts s
        .ok (note s "loop.iseq")
    | some .flowSequenceStart => do
      let (s, _) ← fseqLoop ts (adv s) 0
      let s := note s "loop.fseq"
      if pk ts s == some .flowSequenceEnd then .ok (adv s) else .error (.e27 s.pos, s.log)
    | some .flowMappingStart => do
      let (s, _) ← fmapLoop ts (adv s) 0
      let s := note s "loop.fmap"
      if pk ts s == some .flowMappingEnd then .ok (adv s) else .error (.e27 s.pos, s.log)
    | _ => .ok s

partial def bseqLoop (ts : Array T) (s : St) : Except (Verdict × Array Ev) St :=
  match pk ts s with
  | some .blockEntry =>
    let s := adv s
    match pk ts s with
    | some .blockEntry | some .blockEnd | none => bseqLoop ts s
    | _ => do let s ← node ts s; bseqLoop ts (note s "bseq.entry")
  | _ => .ok s

partial def iseqLoop (ts : Array T) (s : St) : Except (Verdict × Array Ev) St :=
  match pk ts s with
  | some .blockEntry =>
    let s := adv s
    match pk ts s with
    | some .blockEntry | some .blockEnd | some .key | none => iseqLoop ts s
    | _ => do let s ← node ts s; iseqLoop ts (note s "iseq.entry")
  | _ => .ok s

partial def bmapLoop (ts : Array T) (s : St) : Except (Verdict × Array Ev) St :=
  match pk ts s with
  | some .key => do
    let s := adv s
    let has := match pk ts s with | some .value | some .blockEnd => false | _ => true
    let s ← if has then do let s ← node ts s; pure (note s "bmap.key") else pure s
    let s ← if pk ts s == some .value then
        let s := adv s
        match pk ts s with
        | some .key | some .blockEnd | none => pure s
        | _ => do let s ← node ts s; pure (note s "bmap.value")
      else if pk ts s == some .key && ts[s.pos + 1]? == some .value then
        let s := adv (adv s)
        match pk ts s with
        | some .key | some .blockEnd | none => pure s
        | _ => do let s ← node ts s; pure (note s "bmap.value")
      else pure s
    bmapLoop ts s
  | some .value => do
    let s := adv s
    let s ← match pk ts s with
      | some .key | some .blockEnd | none => pure s
      | _ => do let s ← node ts s; pure (note s "bmap.value")
    bmapLoop ts s
  | _ => .ok s

partial def fseqLoop (ts : Array T) (s : St) (n : Nat) : Except (Verdict × Array Ev) (St × Nat) :=
  match pk ts s with
  | some .flowSequenceEnd => .ok (s, n)
  | _ =>
    if n > 0 && pk ts s != some .flowEntry then .ok (s, n) else
    let s := if n > 0 then adv s else s
    match pk ts s with
    | some .key => do
      let s := adv s
      let s ← match pk ts s with
        | some .value | some .flowEntry | some .flowSequenceEnd => pure s
        | _ => do let s ← node ts s; pure (note s "pair.key")
      let s ← if pk ts s == some .value then
          let s := adv s
          match pk ts s with
          | some .flowEntry | some .flowSequenceEnd | none => pure s
          | _ => do let s ← node ts s; pure (note s "pair.value")
        else pure s
      fseqLoop ts s (n + 1)
    | some .flowSequenceEnd => .ok (s, n)
    | _ => do let s ← node ts s; fseqLoop ts (note s "fseq.entry") (n + 1)

partial def fmapValue (ts : Array T) (s : St) : Except (Verdict × Array Ev) St := do
  let s := if pk ts s == some .key then adv s else s
  if pk ts s == some .value then
    let s := adv s
    match pk ts s with
    | some .flowEntry | some .flowMappingEnd | none => pure s
    | _ => do let s ← node ts s; pure (note s "fmap.value")
  else pure s

partial def fmapLoop (ts : Array T) (s : St) (n : Nat) : Except (Verdict × Array Ev) (St × Nat) :=
  match pk ts s with
  | some .flowMappingEnd => .ok (s, n)
  | _ =>
    if n > 0 && pk ts s != some .flowEntry then .ok (s, n) else
    let s := if n > 0 then adv s else s
    match pk ts s with
    | some .flowMappingEnd => .ok (s, n)
    | some .key => do
      let s := adv s
      let s ← match pk ts s with
        | some .value | some .flowEntry | some .flowMappingEnd => pure s
        | _ => do let s ← node ts s; pure (note s "fmap.xkey")
      let s ← fmapValue ts s
      fmapLoop ts s (n + 1)
    | _ => do
      let s ← node ts s
      let s ← fmapValue ts (note s "fmap.key")
      fmapLoop ts s (n + 1)
end

def isDir : Option T → Bool
  | some (.versionDirective ..) | some (.tagDirective ..) => true | _ => false

partial def document (ts : Array T) (s : St) : Except (Verdict × Array Ev) St := do
  let rec dirs (s : St) : St := if isDir (pk ts s) then dirs (adv s) else s
  let s := dirs s
  let s := if pk ts s == some .documentStart then adv s else s
  match pk ts s with
  | some .documentEnd | some .streamEnd | none => pure s
  | _ => do let s ← node ts s; pure (note s "doc")

partial def loop (ts : Array T) (s : St) (st : TokenParser.StreamState) : Verdict × Array Ev :=
  match pk ts s with
  | some .streamEnd | none => (.ok, s.log)
  | some .documentEnd => loop ts (adv s) .afterDocumentEnd
  | some t =>
    if !st.validNextToken t then (.e36 s.pos, s.log) else
    match document ts s with
    | .error e => e
    | .ok s' =>
      let (c, s2) := if pk ts s' == some .documentEnd then (true, adv s') else (false, s')
      if s2.pos == s.pos then (.e30 s.pos, s2.log)
      else loop ts s2 (if c then .afterDocumentEnd else .afterDocument)

/-- The mirror on a whole array (it must begin with `.streamStart`). -/
def run (ts : Array T) : Verdict × Array Ev :=
  if ts[0]? == some .streamStart then loop ts { pos := 1 } .initial else (.e27 0, #[])

def kindName : Option T → String
  | none => "none" | some .streamStart => "SS" | some .streamEnd => "SE" | some .placeholder => "ph"
  | some (.versionDirective ..) | some (.tagDirective ..) => "dir"
  | some .documentStart => "---" | some .documentEnd => "..." | some .blockSequenceStart => "BSS"
  | some .blockMappingStart => "BMS" | some .blockEnd => "BE" | some .blockEntry => "-"
  | some .key => "KEY" | some .value => "VAL" | some .flowSequenceStart => "[" | some .flowSequenceEnd => "]"
  | some .flowMappingStart => "{" | some .flowMappingEnd => "}" | some .flowEntry => ","
  | some (.anchor _) => "&" | some (.alias _) => "*" | some (.tag ..) => "!" | some (.scalar ..) => "s"
  | some (.comment _) => "#"

def completes : Option T → Bool
  | some (.scalar ..) | some (.alias _) | some .blockEnd | some .flowSequenceEnd | some .flowMappingEnd => true
  | _ => false
def starts : Option T → Bool
  | some (.scalar ..) | some (.alias _) | some (.anchor _) | some (.tag ..) | some .blockSequenceStart
  | some .blockMappingStart | some .flowSequenceStart | some .flowMappingStart => true
  | _ => false
def isAlias : Option T → Bool | some (.alias _) => true | _ => false

def offK (ts : Array T) : Bool := (List.range ts.size).any fun i => completes ts[i]? && starts ts[i+1]?
def offA (ts : Array T) : Bool := (List.range ts.size).any fun i => isProp ts[i]? && isAlias ts[i+1]?
def isBS : Option T → Bool | some .blockSequenceStart | some .blockMappingStart => true | _ => false
/-- A block start is followed by its first entry's indicator. -/
def offE (ts : Array T) : Bool := (List.range ts.size).any fun i =>
  (ts[i]? == some .blockSequenceStart && ts[i+1]? != some .blockEntry) ||
  (ts[i]? == some .blockMappingStart && ts[i+1]? != some .key && ts[i+1]? != some .value)
/-- N: the frames.  `true` when some structural token disagrees with the innermost open frame. -/
def offN (ts : Array T) : Bool := Id.run do
  let mut st : List Nat := []   -- 0 block seq, 1 block map, 2 flow seq, 3 flow map
  for t in ts do
    match t with
    | .blockSequenceStart => st := 0 :: st
    | .blockMappingStart => st := 1 :: st
    | .flowSequenceStart => st := 2 :: st
    | .flowMappingStart => st := 3 :: st
    | .blockEnd => match st with | 0 :: r | 1 :: r => st := r | _ => return true
    | .flowSequenceEnd => match st with | 2 :: r => st := r | _ => return true
    | .flowMappingEnd => match st with | 3 :: r => st := r | _ => return true
    | .blockEntry => match st with | 0 :: _ | 1 :: _ => pure () | _ => return true
    | .key | .value => match st with | 1 :: _ | 2 :: _ | 3 :: _ => pure () | _ => return true
    | .flowEntry => match st with | 2 :: _ | 3 :: _ => pure () | _ => return true
    | .documentStart | .documentEnd | .streamEnd | .versionDirective .. | .tagDirective .. =>
      if !st.isEmpty then return true
    | _ => pure ()
  return false
/-- Q: two adjacent `.key` tokens. -/
def offQ (ts : Array T) : Bool :=
  (List.range ts.size).any fun i => ts[i]? == some .key && ts[i+1]? == some .key
def offA' (ts : Array T) : Bool :=
  (List.range ts.size).any fun i => isProp ts[i]? && isProp ts[i+1]? && isProp ts[i+2]?

/-- The witness of a 36 at `j`. -/
def witness (ts : Array T) (j : Nat) : String :=
  if ts[j]? == some .blockEntry then "W4"
  else if j > 0 && completes ts[j-1]? && starts ts[j]? then "W1"
  else if j > 0 && isProp ts[j-1]? && isAlias ts[j]? then "W2"
  else if j > 1 && isProp ts[j-1]? && isProp ts[j-2]? && isProp ts[j]? then "W3"
  else if j > 0 && (ts[j-1]? == some .blockSequenceStart || ts[j-1]? == some .blockMappingStart) then "W5"
  else s!"none:{kindName ts[j]?} behind {kindName ts[j-1]?}"

/-- The real parser's verdict class, positions made harmless: token `i` on line `i`, column `i`. -/
def real (ts : Array T) : String :=
  let pts : Array (Positioned T) := ts.mapIdx fun i t => { pos := { offset := i, line := i, col := i }, val := t }
  match TokenParser.parseStream pts with
  | .ok _ => "ok"
  | .error e => s!"e{e.ctorIdx}"

def vname : Verdict → String | .ok => "ok" | .e27 _ => "e27" | .e36 _ => "e36" | .e30 _ => "e30"
/-- B, per site: the kinds of the token a node or a loop of that site stops in front of on the scans read. -/
def follow : String → List String
  | "doc" => ["SE", "---", "..."]
  | "bseq.entry" => ["-", "BE"] | "loop.bseq" => ["BE"]
  | "iseq.entry" => ["-", "KEY", "VAL", "BE"] | "loop.iseq" => ["KEY", "VAL", "BE"]
  | "bmap.key" => ["VAL", "KEY", "BE"] | "bmap.value" => ["KEY", "VAL", "BE"] | "loop.bmap" => ["BE"]
  | "fseq.entry" => [",", "]"] | "pair.key" => ["VAL", ",", "]"] | "pair.value" => [",", "]"]
  | "loop.fseq" => ["]"]
  | "fmap.key" => [",", "}"] | "fmap.xkey" => ["VAL", ",", "}"] | "fmap.value" => [",", "}"]
  | "loop.fmap" => ["}"]
  | _ => []
/-- The stops of `ts` outside their site's follow set, as `site>kind`. -/
def offSites (ts : Array T) : List String :=
  (run ts).2.toList.filterMap fun ev =>
    let k := kindName ts[ev.at_]?
    if (follow ev.site).contains k then none else some s!"{ev.site}>{k}"
/-- B: the mirror runs through and every stop is in its site's follow set. -/
def offB (ts : Array T) : Bool := (run ts).1 != .ok || !(offSites ts).isEmpty
end L4YAML.Tests.Guards.ParseStops
