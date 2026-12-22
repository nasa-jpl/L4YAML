/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.TraceEnum
public import L4YAML
public import L4YAML.Proofs.Serialization.TraceOf.UniqueBlock

/-!
# `lake exe traceenum`

* `traceenum` — the self-check: the three inputs that refuted `verdict` each have one well-formed
  trace, and a small sweep reports no `ILL`, `MULTI` or `NOTRACE`.  Exit 1 otherwise.
* `traceenum INPUT…` — the traces of each input (`\n`, `\t`, `\r` are unescaped).
* `traceenum --det N ALPHABET [LIMIT]` — the candidate follow of each block rule (and of
  `plain_det_block`), run at every position of every string of length ≤ `N`; reports a start
  with two ends under the follow.  Exit 1 on a failure.
* `traceenum --trunc N ALPHABET [LIMIT]` — a `(0, block-in)` node from the start that ends at a line
  start short of the input's end is also a node of the text before that end, with the same events
  (the candidate truncation lemma).
* `traceenum --root N ALPHABET [LIMIT]` — two `(0, block-in)` nodes from starts with the same
  separators' end, each forbidden-free and followed by the input's end or `[206]`, have one end up to
  separators and one trace (the candidate `DocDet`).
* `traceenum --uniq N ALPHABET [LIMIT]` — every string of length ≤ `N` with more than one trace,
  accepted or not (the candidate `TraceOf input ev₁ → TraceOf input ev₂ → ev₁ = ev₂`).
* `traceenum --shape N ALPHABET [LIMIT]` — every string of length ≤ `N` whose scan succeeds and
  whose tokens `parseStream` refuses, by the refusal's constructor: how many, on how many the token
  grammar's check holds, how many are members with every trace well formed, and how many of those
  fail the check (a `shape` candidate).  `--shape-at INPUT…` reports the same of each input;
  `--shape-words N WORD…` sweeps every concatenation of at most `N` of the words instead.
* `traceenum --shape-36 N WORD…` — the word sweep, read at the document boundary (item 846): of the
  scanned arrays `parseStream` refuses with `invalidBareDocument`, by the class (predecessor, refused
  token) with comments skipped: how many, how many have a trace, how many have a property directly in
  front of an alias (`aliasBehindProp`); and, of every scanned array with that adjacency, how many
  there are, how many the parser accepts and how many have a trace (a repair's cost in members).
* `traceenum --sweep N ALPHABET` — every string of length ≤ `N` over `ALPHABET`, classified
  against `parseYaml`:
  * `ILL`    — accepted, and some trace is ill-formed (a `verdict` candidate);
  * `MULTI`  — accepted, more than one trace (a uniqueness candidate);
  * `NOTRACE`— accepted, no trace (a `trace` candidate, or the mirror is incomplete);
  * `REFUSED`— refused, with a trace and every trace well-formed (a `scans`/`shape` candidate).
  Candidates only: each is to be confirmed in Lean before it is believed.
-/

open Tests.TraceEnum L4YAML L4YAML.Surface
open L4YAML.Proofs.Serialization.SerializationWellFormed (Event)

/-- A token's constructor, as the classes of `--shape-36` name it. -/
def kindOf (t : YamlToken) : String := ((toString (repr t)).splitOn " ").headD ""

/-- An alias directly behind an anchor or a tag (the caller drops the comments). -/
def aliasBehindProp : List YamlToken → Bool
  | a :: b :: rest =>
    ((a matches .anchor _ | .tag ..) && (b matches .alias _)) || aliasBehindProp (b :: rest)
  | _ => false

/-- The class of a refusal at `(line, col)`: the first token there that `validNextToken` refuses behind
a document with no `...`, and the token in front of it. -/
def refusedClass (real : List (Positioned YamlToken)) (line col : Nat) : String :=
  let rec go (prev : String) : List (Positioned YamlToken) → String
    | [] => s!"({prev}, ?)"
    | t :: rest =>
      if t.pos.line == line && t.pos.col == col &&
          !(TokenParser.StreamState.afterDocument.validNextToken t.val) then
        s!"({prev}, {kindOf t.val})"
      else go (kindOf t.val) rest
  go "-" real

def unescape (a : String) : String :=
  a.replace "\\n" "\n" |>.replace "\\t" "\t" |>.replace "\\r" "\r"

def strs (alpha : List Char) : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => (strs alpha n).flatMap fun s => alpha.map (· :: s)

def classify (input : String) : Option String :=
  let ts := traces input
  match TokenParser.parseYaml input with
  | .ok _ =>
    if ts.isEmpty then some "NOTRACE"
    else if !ts.all wf then some "ILL"
    else if ts.length > 1 then some "MULTI"
    else none
  | .error e => if !ts.isEmpty && ts.all wf then
      some s!"REFUSED[{((toString (repr e)).splitOn " ").headD ""}]" else none

/-- The inputs that refuted `verdict` before their grammar repairs. -/
def repaired : List String := ["?- *x", "- |\n a- *x", "?\n:*a :"]

def selfCheck : IO UInt32 := do
  let mut bad := 0
  for input in repaired do
    let ts := traces input
    let ok := (TokenParser.parseYaml input).isOk && ts.length == 1 && ts.all wf
    IO.println s!"{if ok then "ok " else "BAD"} {repr input}: {ts.length} trace(s)"
    if !ok then bad := bad + 1
  let alpha := "-: \na*&?".toList
  let mut total := 0
  for k in List.range 5 do
    for cs in strs alpha k do
      total := total + 1
      let input := String.ofList cs
      match classify input with
      | some tag =>
        if !tag.startsWith "REFUSED" then
          IO.println s!"BAD {tag} {repr input}"
          bad := bad + 1
      | none => pure ()
  IO.println s!"swept {total} inputs; {bad} failure(s)"
  return if bad == 0 then 0 else 1

/-! ## `--det`: candidate span-determinism statements of the block rules -/

def skipS (s : SurfPos) : SurfPos := L4YAML.Proofs.Serialization.TraceOf.skipSep s

/-- Every position of `cs`, with its true column. -/
def positions (cs : List Char) : List SurfPos := Id.run do
  let mut out : List SurfPos := []
  let mut col := 0
  let mut rest := cs
  for _ in List.range (cs.length + 1) do
    out := ⟨rest, col⟩ :: out
    match rest with
    | c :: r => col := if c == '\n' || c == '\r' then 0 else col + 1; rest := r
    | [] => pure ()
  return out.reverse

def dashAt (q : SurfPos) : Bool :=
  match q.chars with
  | '-' :: r => r.head?.all fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r'
  | _ => false

/-- `NodeStop n c q`: what may sit behind a block node `(n, c)` once separators are skipped. -/
def nodeStop (n : Nat) (c : YamlContext) (q : SurfPos) : Bool :=
  q.chars.isEmpty || (q.col < n && !(c == .blockOut && q.col + 1 == n && dashAt q))

def ltStop (n : Nat) (q : SurfPos) : Bool := q.chars.isEmpty || q.col < n

/-- What may sit behind the entries of a block sequence at `n`: also a non-entry at column `n`
    (the next key of the mapping the sequence is a value of). -/
def seqStop (n : Nat) (q : SurfPos) : Bool := ltStop n q || (q.col == n && !dashAt q)

def colonAt (q : SurfPos) : Bool :=
  match q.chars with
  | ':' :: r => r.head?.all fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r'
  | _ => false

/-- What may sit behind one block mapping entry at `n`: not a `:` at column `n`, which is the value
    of a `?` key. -/
def entryStop (n : Nat) (q : SurfPos) : Bool :=
  nodeStop (n + 1) .blockOut q && !(q.col == n && colonAt q)

/-- Rule, start condition, follow. -/
def rules : List (String × (Nat → SurfPos → List (SurfPos × List Event)) × (Nat → SurfPos → Bool)) :=
  [("nodeIn", (fun n s => if s.col ≥ n then tBlockNode n .blockIn s else []), fun n => nodeStop n .blockIn),
   ("nodeOut", (fun n s => if s.col ≥ n then tBlockNode n .blockOut s else []), fun n => nodeStop n .blockOut),
   ("indIn", (fun n s => if s.col > n then tBlockIndented n .blockIn s else []), fun n => nodeStop (n + 1) .blockIn),
   ("indOut", (fun n s => if s.col > n then tBlockIndented n .blockOut s else []), fun n => nodeStop (n + 1) .blockOut),
   ("seqEntries", (fun n s => if s.col == 0 then tBlockSeqEntries n s else []), seqStop),
   ("mapEntries", (fun n s => if s.col == 0 then tBlockMapEntries n s else []), ltStop),
   ("seqEntry", (fun n s => if s.col == n then tSeqEntry n s else []), fun n => nodeStop (n + 1) .blockIn),
   ("mapEntry", (fun n s => if s.col == n then tBlockMapEntry n s else []), entryStop),
   ("compactSeq", (fun n s => if s.col == n then tCompactSeq n s else []), ltStop),
   ("compactMap", (fun n s => if s.col == n then tCompactMap n s else []), ltStop)]

def detSweep (nmax : Nat) (alpha : List Char) (limit : Nat) : IO UInt32 := do
  let mut counts : List (String × Nat) := []
  let mut total := 0
  let mut multi := 0
  for k in List.range (nmax + 1) do
    for cs in strs alpha k do
      total := total + 1
      for s in positions cs do
        for n in List.range 4 do
          -- `plain_det_block`: a plain scalar from a column `≥ n`, under `PlainFollow n`
          for (cn, c) in [("plainOut", YamlContext.flowOut), ("plainIn", YamlContext.flowIn)] do
            let ends := (sPlain n c s).filter fun m => (sSLComments m).any fun t => ltStop n (skipS t)
            if ends.eraseDups.length > 1 then
              let tag := if s.col ≥ n then cn else s!"{cn}/belowIndent"
              if s.col ≥ n then multi := multi + 1
              let seen := (counts.lookup tag).getD 0
              counts := (tag, seen + 1) :: counts.filter (·.1 != tag)
              if seen < limit then
                IO.println s!"{tag} n={n} {repr (String.ofList cs)} at {cs.length - s.chars.length}: {repr (ends.map (·.chars.length))}"
          -- `flowNode_det_end`: a `flow-out` node from a column `≥ n`, each end under the block
          -- follow or in front of a key's `:`
          let nodes := (tFlowNode n .flowOut s).filter fun (m, _) =>
            ((sSLComments m).any fun t => ltStop n (skipS t)) || ((gopt sSepInLine m).any colonAt)
          if nodes.eraseDups.length > 1 then
            let tag := if s.col ≥ n then "flowNode" else "flowNode/belowIndent"
            if s.col ≥ n then multi := multi + 1
            let seen := (counts.lookup tag).getD 0
            counts := (tag, seen + 1) :: counts.filter (·.1 != tag)
            if seen < limit then
              IO.println s!"{tag} n={n} {repr (String.ofList cs)} at {cs.length - s.chars.length}: {repr (nodes.map fun (m, e) => (m.chars.length, e))}"
          -- the mapping entry under the node follow: two readings end together, or one is the
          -- `?` key alone in front of a `:` at column `n` and the other adds that `:`'s value
          if s.col == n then
            let es := ((tBlockMapEntry n s).filter fun (m, _) => nodeStop (n + 1) .blockOut (skipS m)).map
              fun (m, e) => (skipS m, e)
            let es := es.eraseDups
            for (q₁, e₁) in es do
              for (q₂, e₂) in es do
                if q₁.chars.length > q₂.chars.length || (q₁.chars.length == q₂.chars.length && e₁ != e₂ && compare (repr e₁).pretty (repr e₂).pretty == .lt) then
                  let paired := q₁.col == n && colonAt q₁ &&
                    (tBlockIndented n .blockOut ⟨q₁.chars.tail, q₁.col + 1⟩).any fun (m', e') =>
                      (skipS m').chars.length == q₂.chars.length && e₂ == e₁ ++ e'
                  if !paired then
                    let tag := "mapEntryPair"
                    multi := multi + 1
                    let seen := (counts.lookup tag).getD 0
                    counts := (tag, seen + 1) :: counts.filter (·.1 != tag)
                    if seen < limit then
                      IO.println s!"{tag} n={n} {repr (String.ofList cs)} at {cs.length - s.chars.length}: {repr (q₁.chars.length, e₁)} {repr (q₂.chars.length, e₂)}"
          for (rn, r, f) in rules do
            let rs := r n s
            if rs.length > 1 then
              let ok := rs.filter fun (m, _) => f n (skipS m)
              let keys := (ok.map fun (m, e) => ((skipS m).chars.length, e)).eraseDups
              if keys.length > 1 then
                let tag := rn
                multi := multi + 1
                let seen := (counts.lookup tag).getD 0
                counts := (tag, seen + 1) :: counts.filter (·.1 != tag)
                if seen < limit then
                  IO.println s!"{tag} n={n} {repr (String.ofList cs)} at {cs.length - s.chars.length}: {repr keys}"
  IO.println s!"swept {total} inputs, {multi} failures"
  for (t, c) in counts.mergeSort (fun a b => a.1 ≤ b.1) do IO.println s!"  {t}: {c}"
  return if multi == 0 then 0 else 1

public def main (args : List String) : IO UInt32 := do
  match args with
  | [] => selfCheck
  | "--det" :: n :: alpha :: rest =>
    detSweep n.toNat! (unescape alpha).toList ((rest.head?.map String.toNat!).getD 2)
  | "--trunc" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 10
    let mut total := 0
    let mut bad : List (String × Nat) := []
    for k in List.range (n.toNat! + 1) do
      for cs in strs (unescape alpha).toList k do
        total := total + 1
        let s : SurfPos := ⟨cs, 0⟩
        for (s', ev) in tBlockNode 0 .blockIn s do
          if s'.col == 0 && !s'.chars.isEmpty then
            let x := cs.take (cs.length - s'.chars.length)
            let cut := (tBlockNode 0 .blockIn ⟨x, 0⟩).any fun (m, e) => m.chars.isEmpty && e == ev
            if !cut then
              let tag := if forbiddenAt s'.chars then "marker" else if forbiddenFree s s' then "free" else "other"
              let seen := (bad.lookup tag).getD 0
              bad := (tag, seen + 1) :: bad.filter (·.1 != tag)
              if seen < limit then
                IO.println s!"TRUNC[{tag}] {repr (String.ofList cs)} cut at {x.length}: {repr ev}"
    IO.println s!"swept {total} inputs: {bad}"
    return if bad.isEmpty then 0 else 1
  | "--root" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 10
    let mut total := 0
    let mut bad := 0
    for k in List.range (n.toNat! + 1) do
      for cs in strs (unescape alpha).toList k do
        total := total + 1
        -- every suffix position of the input, with its column
        let mut ps : List SurfPos := []
        let mut col := 0
        let mut rest := cs
        while !rest.isEmpty do
          ps := ⟨rest, col⟩ :: ps
          col := if rest.head! == '\n' || rest.head! == '\r' then 0 else col + 1
          rest := rest.tail
        ps := ⟨[], col⟩ :: ps
        let docs (s : SurfPos) : List (SurfPos × List Event) :=
          (((tBlockNode 0 .blockIn s).filter fun (m, _) =>
            forbiddenFree s m && ((skipS m).chars.isEmpty || ((skipS m).col == 0 && forbiddenAt (skipS m).chars))).map
            fun (m, e) => (skipS m, e)).eraseDups
        let ds := ps.map fun p => (skipS p, docs p)
        for (q₁, d₁) in ds do
          for (q₂, d₂) in ds do
            if q₁.chars.length == q₂.chars.length && q₁.col == q₂.col then
              for x in d₁ do
                for y in d₂ do
                  if x.1.chars.length != y.1.chars.length || x.2 != y.2 then
                    bad := bad + 1
                    if bad ≤ limit then
                      IO.println s!"ROOT {repr (String.ofList cs)} at {cs.length - q₁.chars.length}: {repr (x.1.chars.length, x.2)} {repr (y.1.chars.length, y.2)}"
    IO.println s!"swept {total} inputs, {bad} failures"
    return if bad == 0 then 0 else 1
  | "--uniq" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 10
    let mut total := 0
    let mut multi := 0
    for k in List.range (n.toNat! + 1) do
      for cs in strs (unescape alpha).toList k do
        total := total + 1
        let ts := traces (String.ofList cs)
        if ts.length > 1 then
          multi := multi + 1
          if multi ≤ limit then IO.println s!"MULTI {repr (String.ofList cs)}: {repr ts}"
    IO.println s!"swept {total} inputs, {multi} with two traces"
    return if multi == 0 then 0 else 1
  | "--shape" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 5
    let alpha := (unescape alpha).toList
    -- per constructor: (raised, grammar check holds, member with well-formed traces, member and no check)
    let mut counts : List (String × Nat × Nat × Nat × Nat) := []
    let mut total := 0
    let mut scanned := 0
    for k in List.range (n.toNat! + 1) do
      for cs in strs alpha k do
        total := total + 1
        let input := String.ofList cs
        if let .ok toks := L4YAML.Scanner.scanFiltered input then
          scanned := scanned + 1
          if let .error e := TokenParser.parseStream toks then
            let tag := ((toString (repr e)).splitOn " ").headD ""
            let g := L4YAML.Proofs.TokenGrammar.checkTokenGrammar toks
            let ts := traces input
            let m := !ts.isEmpty && ts.all wf
            let (a, b, c, d) := (counts.lookup tag).getD (0, 0, 0, 0)
            counts := (tag, a + 1, b + g.toNat, c + m.toNat, d + (m && !g).toNat) :: counts.filter (·.1 != tag)
            if m && c < limit then IO.println s!"MEMBER[{tag}] check={g} {repr input}"
            else if g && b < limit then IO.println s!"CHECK[{tag}] {repr input}"
            else if !g && a - b < limit then IO.println s!"RAISED[{tag}] {repr input}"
    IO.println s!"swept {total} inputs, {scanned} scanned: {counts}"
    return 0
  | "--shape-words" :: n :: words =>
    -- as `--shape`, over every concatenation of at most `N` of the given words
    let ws := words.map unescape
    let rec cat : Nat → List String
      | 0 => [""]
      | k + 1 => (cat k).flatMap fun s => ws.map (· ++ s)
    let limit := 3
    let mut counts : List (String × Nat × Nat × Nat × Nat) := []
    let mut total := 0
    let mut scanned := 0
    for k in List.range (n.toNat! + 1) do
      for input in cat k do
        total := total + 1
        if let .ok toks := L4YAML.Scanner.scanFiltered input then
          scanned := scanned + 1
          if let .error e := TokenParser.parseStream toks then
            let tag := ((toString (repr e)).splitOn " ").headD ""
            let g := L4YAML.Proofs.TokenGrammar.checkTokenGrammar toks
            let ts := traces input
            let m := !ts.isEmpty && ts.all wf
            let (a, b, c, d) := (counts.lookup tag).getD (0, 0, 0, 0)
            counts := (tag, a + 1, b + g.toNat, c + m.toNat, d + (m && !g).toNat) :: counts.filter (·.1 != tag)
            if m && c < limit then IO.println s!"MEMBER[{tag}] check={g} {repr input}"
            else if g && b < limit then IO.println s!"CHECK[{tag}] {repr input}"
            else if !g && a - b < limit then IO.println s!"RAISED[{tag}] {repr input}"
    IO.println s!"swept {total} inputs, {scanned} scanned: {counts}"
    return 0
  | "--shape-36" :: n :: words =>
    let ws := words.map unescape
    let rec cat36 : Nat → List String
      | 0 => [""]
      | k + 1 => (cat36 k).flatMap fun s => ws.map (· ++ s)
    let limit := 3
    -- per class: (raised, with a trace, with the adjacency)
    let mut classes : List (String × Nat × Nat × Nat) := []
    -- of the arrays with the adjacency: (all, accepted, with a trace)
    let mut adj : Nat × Nat × Nat := (0, 0, 0)
    let mut total := 0
    let mut scanned := 0
    let mut raised := 0
    for k in List.range (n.toNat! + 1) do
      for input in cat36 k do
        total := total + 1
        if let .ok toks := L4YAML.Scanner.scanFiltered input then
          scanned := scanned + 1
          let real := toks.toList.filter fun t => !(t.val matches .comment _)
          let ab := aliasBehindProp (real.map (·.val))
          let r := TokenParser.parseStream toks
          let is36 := match r with | .error (.invalidBareDocument ..) => true | _ => false
          if ab || is36 then
            let m := !(traces input).isEmpty
            if ab then
              adj := (adj.1 + 1, adj.2.1 + (r matches .ok _).toNat, adj.2.2 + m.toNat)
              if m && adj.2.2 ≤ limit then IO.println s!"ADJ-MEMBER {repr input}"
            if let .error (.invalidBareDocument line col) := r then
              raised := raised + 1
              let cls := refusedClass real line col
              let (a, b, c) := (classes.lookup cls).getD (0, 0, 0)
              classes := (cls, a + 1, b + m.toNat, c + ab.toNat) :: classes.filter (·.1 != cls)
              if m && b < limit then IO.println s!"MEMBER[{cls}] {repr input}"
              else if a < limit then IO.println s!"RAISED[{cls}] {repr input}"
    IO.println s!"swept {total} inputs, {scanned} scanned, {raised} refused with 36: classes {classes}; adjacency (all, accepted, with a trace) {adj}"
    return 0
  | "--shape-at" :: inputs =>
    for a in inputs do
      let input := unescape a
      match L4YAML.Scanner.scanFiltered input with
      | .error e => IO.println s!"{repr input}: scan refused, {((toString (repr e)).splitOn " ").headD ""}"
      | .ok toks =>
        let g := L4YAML.Proofs.TokenGrammar.checkTokenGrammar toks
        let ts := traces input
        let p := match TokenParser.parseStream toks with
          | .ok _ => "accepted"
          | .error e => ((toString (repr e)).splitOn " ").headD ""
        IO.println s!"{repr input}: parse {p}, check={g}, traces={ts.length}, wf={ts.all wf}"
    return 0
  | "--sweep" :: n :: alpha :: rest =>
    let limit := (rest.head?.map String.toNat!).getD 40
    let alpha := (unescape alpha).toList
    let mut counts : List (String × Nat) := []
    let mut total := 0
    for k in List.range (n.toNat! + 1) do
      for cs in strs alpha k do
        total := total + 1
        let input := String.ofList cs
        if let some tag := classify input then
          let seen := (counts.lookup tag).getD 0
          counts := (tag, seen + 1) :: counts.filter (·.1 != tag)
          if seen < limit then IO.println s!"{tag} {repr input}"
    IO.println s!"swept {total} inputs: {counts}"
    return 0
  | _ =>
    for a in args do
      let input := unescape a
      let ts := traces input
      let verdict := match TokenParser.parseYaml input with
        | .ok _ => "accepted"
        | .error _ => "refused"
      IO.println s!"{repr input}: {verdict}, {ts.length} trace(s)"
      for t in ts do IO.println s!"  wf={wf t} {repr t}"
    return 0
