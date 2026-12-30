module

public import Tests.AdversarialInstantiation.KeyDoomSkeleton
public import Tests.SuiteRunner.Meta
public import Tests.AdversarialInstantiation.KeyAskedNoColon
public meta import Tests.AdversarialInstantiation.AheadRestNoColon
public meta import Tests.AdversarialInstantiation.KeyDoomSkeleton
open Tests.AdversarialInstantiation.P957 Tests.AdversarialInstantiation.P1004 Tests.AdversarialInstantiation Tests.AdversarialInstantiation.P1011
open Tests.AdversarialInstantiation.PKeyDoom L4YAML L4YAML.Scanner

/-! The skeleton's pieces decided at every step of a scan: `lake exe keydoomsweep hist POP`.  A search, read by hand, twice; not a gate. -/

def popOf : String → List String
  | "pop2" => P918.pop2 | "pop3" => P918.pop 3 | "p926" => P926.pop | "flow" => P928.flowPop
  | "deep" => P948.deep | "p901" => P901.pop 5 | "p901f" => P901.popF 5
  | "two" => two | "pinned" => pinned
  | _ => []

/-- The four separating pairs and doomed inputs by the refusal that ends them. -/
def pairs : List String :=
  [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::",
   "- a\n&x", "- a\n&x ", "- a\n&x b", "- a\n&x b ", "- a\n&x :", "- a\n&x ::", "- a\n&x b: c", "- a\n&x\nb", "- a\n&x b\nc",
   "- a\n&x [b]: c", "- a\n&x [b,\nc]: d", "- a\n&x [b]", "- a\n&x [b\n]", "- a\n&x !t\n- b", "- a\n&x\n...", "- a\n&x |\n b\n", "- a\n&x ? b",
   "- a\n&x [? b : c]", "- a\n&x {b: c}: d", "- a\n&x *y", "- a\n&x 'b\n c'", "- a\n&x 'b\n c': d", "- a\n&x b\n : c", "- a\n&x \"b\" : c",
   "- - a\n  &x b", "k:\n  - a\n  &x b\nc: d", "k:\n- a\n&x b: c", "- [\n&x a]", "[\n- a\n&x b]", "- a\n&x ]", "- a\n&x - b"]

/-- The four facts of the library's `NoColon` at a state, each disjunct's text decided; `FACTS DISAGREE` where their disjunction is not `decide (NoColon t)`. -/
def facts (t : ScannerState) : String :=
  let f := (if decide (t.implicitValueLine = some t.line) then ["value line"] else []) ++
    (if decide (t.docStartLine = some t.line) then ["doc line"] else []) ++
    (if decide ((t.indents.back?.map fun e => e.isSequence && e.column == (t.simpleKey.pos.col : Int)) = some true) then ["seq top"] else []) ++
    (if ScannerState.hasTabInPrecedingWhitespaceLoop t.input t.simpleKey.pos.offset t.simpleKey.pos.offset then ["tab"] else [])
  if decide (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.NoColon t) != !f.isEmpty then "FACTS DISAGREE"
  else if f.isEmpty then "`NoColon` FAILS" else "`NoColon` " ++ "+".intercalate f

/-- Inputs aimed at an asked step with an inherited key's `:` next. -/
def witnessBase : List String :=
  ["[a, &x : b]", "{a: &x : b}", "[&x\n: b]", "a: &x\n: b", "? &x\n: b", "&x\n  : b", "- &x : b", "k: !t : v", "&x !t : b",
   "&x : b", "!t : b", "&x a : b", "&x !t a : b", "? &x : b", "- ? &x : b", "- a: &x : b", "k:\n  &x : b", "k:\n  &x !t : b",
   "&x # c\n: b", "&x !t # c\n: b", "&x :", "&x !t :", "- &x :", "[a, &x :", "{&x : b}", "[&x : b]", "{? &x : b}", "[? &x : b]",
   "{a: b}: &x : c", "[a]: &x : c", "? a\n: &x : b", "? &x !t\n: b", "- - &x : b", "k: &x\n  : b", "k:\n- &x : b",
   "&x *y : b", "&x 'a' : b", "&x \"a\" : b", "&x [a] : b", "&x {a: b} : c", "&x\n: b", "&x !t\n: b", "&x\n:", "--- &x : b", "--- &x\n: b",
   "&x\t: b", "a:\n  &x\n  : b", "- &x\n  : b", "- !t\n  : b", "a: b\n&x : c", "a: b\n&x !t : c"]
/-- Property runs of 2 and 3, each before a `:` four ways, in the nine places. -/
def runWitnesses : List String :=
  (["&x !t", "!t &x", "&x !t &y", "!t &x !u"].flatMap fun run =>
    [":", " :", "\n:", "\n  :", " b:", " b :", " b\n  c:", " b\n  c"].flatMap fun k =>
      ["", "- ", "? ", "a: ", "a:\n  ", "--- ", "---\n", "\t", "- a\n- "].flatMap fun pre =>
        [pre ++ run ++ k ++ " d", pre ++ run.replace " " "\t" ++ k ++ " d", pre ++ run.replace " " "\n" ++ k]).eraseDups

/-- Each with the four pairs' variations: the `:` doubled, a space behind, a break for a space. -/
def witnesses : List String :=
  (witnessBase.flatMap fun r => [r, r.replace " :" " ::", r ++ " ", r.replace " : " "\n: ", "? : " ++ r]).eraseDups

def ctor (e : ScanError) : String := (((toString (repr e)).splitOn " ").getD 0 "").replace "L4YAML.ScanError." ""

/-- The check that refuses the step from a doomed state `s`, read by evaluating each of the scanner's checks in `scanNextToken`'s order. -/
def refuser (s : ScannerState) : String :=
  match scanNextToken_preprocess s with
  | .error e => "preprocess (" ++ ctor e ++ ")"
  | .ok none => "-"
  | .ok (some (p, c)) =>
    let i := (List.range s.tokens.size).find? (doomAt s ·)
    let atProp := match i with | some i => s.tokens[i]!.pos.offset == p.simpleKey.pos.offset | none => false
    let e := match scanNextToken s with | .error e => ctor e | _ => "ok"
    let land := if p.line != s.line then "later line" else "same line"
    let pop := if p.indents.size < s.indents.size then ", level popped" else ""
    (match scanNextToken_checkDanglingNode s p with
     | .error _ => "`danglingNodePos?`"
     | .ok _ =>
      match scanNextToken_checkFlowValueIndent s p with
      | .error _ => "`checkFlowValueIndent`"
      | .ok _ =>
        match scanNextToken_dispatchStructural p c with
        | .error _ => "structural dispatch"
        | .ok (some _) => "structural dispatch accepts"
        | .ok none =>
          match scanNextToken_checkBareDocument p with
          | .error _ => "`checkBareDocument`"
          | .ok _ =>
            if p.inFlow then s!"in flow `{c}`"
            else if c == '-' then (match scanBlockEntryValidate p with | .error _ => "`scanBlockEntryValidate`" | .ok _ => "`-` other")
            else if c == '?' then (if atSequenceIndent p then "`?` `atSequenceIndent`" else "`?` other")
            else if c == ':' then
              (if p.simpleKey.possible && (match p.indents.back? with | some top => top.isSequence && (p.simpleKey.pos.col : Int) == top.column | none => false)
                then s!"`:` §8.2.1 saved key at the sequence's column, key {if atProp then "is" else "IS NOT"} the property's"
               else if atSequenceIndent p then "`:` keyless `atSequenceIndent`" else "`:` other")
            else s!"content `{if c == '&' || c == '!' then "prop" else if c == '*' then "alias" else if c == '[' || c == '{' then "flow open" else if c == ']' || c == '}' then "flow close" else "body"}`")
      ++ s!" | {land}{pop} | {e}"

/-- Inputs built to break `KeyColonResidue`: a body behind a property run in every place, the `:` four ways, comments, nested `?`. -/
def breakers : List String :=
  (["&x !t ", "!t &x ", "&x !t &y ", "&x\n  !t ", "&x !t\n  ", "&x !t # c\n  ", "&x !t\t"].flatMap fun run =>
    ["b", "b\n  c", "b\n\n  c", "'b'", "'b\n  c'", "\"b\n  c\"", "b\n\tc", "b # c\n  c", "*a", "|\n  b\n", "b\n c\n  d"].flatMap fun body =>
      [":", " :", " : d", "\n:", "\n: d", "\n  :", "\n  : d", "\n    : d", " # c\n: d", ""].flatMap fun k =>
        ["", "- ", "- - ", "? ", "? ? ", "?\n  ", "? a\n: ", "?\n- ", "a: ", "a:\n  ", "a:\n  - ", "--- ", "---\n", "\t", "- a\n- ", "a: b\n", "? # c\n  "].map fun pre =>
          pre ++ run ++ body ++ k).eraseDups

/-- The four separating pairs behind a `?` and a property run, so that a step is asked. -/
def askedPairs : List String :=
  [":", "::", "a\na", "a a", "a", "a ", "? : a", "? ::"].flatMap fun r =>
    ["? &x !t b\n  " ++ r, "? &x !t " ++ r, "? &x !t b\n  c" ++ r, "&x !t b\n  " ++ r, "- &x !t b\n  " ++ r]

/-- `KeyPosLine`'s conclusion at a state, decided: some prefix of the input has the key's offset for its bytes and the key's line for its breaks. -/
def keyPosB (s : ScannerState) : Bool :=
  !s.simpleKey.possible || (List.range (s.input.toList.length + 1)).any fun n =>
    L4YAML.Proofs.CouplingBridge.listByteSize (s.input.toList.take n) == s.simpleKey.pos.offset &&
      L4YAML.Proofs.CouplingBridge.lineBreaks (s.input.toList.take n) == s.simpleKey.pos.line

/-- Inputs aimed at a one-line body opened by a `:` behind a node on its line (`noColon_saved`'s fresh-node arm). -/
def breakers2 : List String :=
  ([ "", "- ", "? ", "a: ", "--- ", "\t", "- a\n- ", "a: b\n", "? a\n: ", "a:\n  ", "[a]", "{a: b}" ].flatMap fun pre =>
    [ "", "\"a\" ", "'a' ", "*a ", "&x ", "&x !t ", "&x *a ", "&a a ", "[a] ", "{a: b} ", "a ", "\"a\"\t", "*a\t" ].flatMap fun node =>
      [ ":b", ":b c", "::", ":b:", ":b: c", ":b : c", ":b\n: c", "::b", ":-", ":&x", ":*a" ].map fun body =>
        pre ++ node ++ body).eraseDups

/-- Inputs aimed at a one-line body step with no key saved at it: behind a node or a property on its line. -/
def breakers3 : List String :=
  ([ "", "- ", "? ", "a: ", "--- ", "\t", "- a\n- ", "a: b\n", "? a\n: ", "a:\n  ", "a:\n- ", "- - " ].flatMap fun pre =>
    [ "\"a\"", "'a'", "*a", "[a]", "{a: b}", "a", "&x", "!t", "!<t>", "!", "&x !t", "!t &x", "&x !<t>", "&x \"a\"", "&x [a]" ].flatMap fun node =>
      [ "", " ", "\t", " \t ", " # c\n", "\n", "\n  " ].flatMap fun gap =>
        [ "b", "\"b\"", "'b'", "*b", "[b]", "{b: c}", ":b", "|", ">", "|\n  b", "b: c", "b :", "b:", "*b : c", "\"b\": c", "[b]: c" ].map fun body =>
          pre ++ node ++ gap ++ body).eraseDups

/-- One-line bodies aimed at an asked step with none of `NoColon`'s four facts. -/
def breakers1 : List String :=
  (["", "&x ", "!t ", "&x !t ", "&x !t &y ", "&x\n", "&x !t\n", "&x # c\n"].flatMap fun run =>
    ["b", "'b'", "\"b\"", "*a", "b c", "[b]", "{b: c}"].flatMap fun body =>
      [":", " :", " : d", ": d", "", " # c\n: d"].flatMap fun k =>
        ["", "- ", "- - ", "? ", "a: ", "a:\n  ", "a:\n- ", "--- ", "---\n", "--- # c\n", "\t", " \t", "# c\n", "- a\n- ", "a: b\n", "&a a: b\n", "? a\n: ", "a:\n\t", "-\t", "?\t"].map fun pre =>
          pre ++ run ++ body ++ k).eraseDups

/-- One input's verdicts: the stated pieces decided per step, the refuser of a doomed state, and the mirror rows of `SideKey` and of item 1004 by doom. -/
def verdicts (r : String) : List String := Id.run do
  let mut s := scanSeed r
  let mut out : List String := []
  let mut fuel := (r.utf8ByteSize + 1) * 4
  let rws := P1004.rows r
  let mut i := 0
  let mut any := false
  let mut b := false
  let mut wIvl := "seed"
  let mut wDoc := "seed"
  let mut wTop := "seed"
  while fuel > 0 do
    fuel := fuel - 1
    if decide (Doom s) then any := true
    out := out ++ [if !s.simpleKey.possible then "keyline | no key" else if s.simpleKey.pos.line ≤ s.line then "keyline | holds" else "keyline | FAILS",
      if !s.simpleKey.possible then "keypos | no key" else if keyPosB s then "keypos | holds" else "keypos | FAILS"]
    out := out ++ [s!"nodestep | {if PKeyAsked.nodeStepB s then "holds" else "FAILS"} | {if s.flowLevel == 0 && PKeyAsked.nodeLastB s then (if !s.simpleKeyAllowed then "flag down" else if s.col == 0 then "col 0" else "rest off line") else "not asked"}",
      s!"nodelineon | {if PKeyAsked.nodeLineOnB s then "holds" else "FAILS"}",
      s!"nodenic | {if PKeyAsked.nodeNicB s then "holds" else "FAILS"} | {if s.flowLevel == 0 && PKeyAsked.nodeLastB s then (if !s.needIndentCheck then "check spent" else if s.col == 0 then "col 0" else "rest off line") else "not asked"}",
      s!"nodecontentT | {if PKeyAsked.nodeLineContentB s then "holds" else "FAILS"}",
      s!"samelineT | {if PKeyAsked.sameLineSavedB s then "holds" else "FAILS"} | {match scanNextToken_preprocess s, scanNextToken s with
        | .ok (some (p, c)), .ok (some t) => if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !t.simpleKeyAllowed && PKeyAsked.askedB s p t c false && c != '&' && c != '!' && (t.line == p.line || c == '*') && p.simpleKeyAllowed then "asked: " ++ facts t else "not asked"
        | _, _ => "not asked"}",
      s!"nocolonG | {match scanNextToken_preprocess s, scanNextToken s with
        | .ok (some (p, c)), .ok (some t) =>
          let asked := s.flowLevel == 0 && P287.contentArmB s c && c != '|' && c != '>' && t.line == p.line && p.simpleKeyAllowed &&
            (match scanNextToken_checkBareDocument p with | .ok () => true | _ => false) && PKeyAsked.askedB s p t c false
          let fresh := c == ':' && PKeyAsked.nodeLastB s && p.line == s.line && s.col != 0
          let cls := if c == '&' || c == '!' then "prop" else if c == ':' then "colon" else if c == '*' then "alias" else "content"
          if !asked then "not asked" else if fresh then s!"hF | {cls} | NoColon {decide (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.NoColon p)}"
          else s!"{if decide (L4YAML.Proofs.Serialization.TraceOf.StreamBridge.NoColon p) then "holds" else "FAILS"} | {cls} | s.col {if s.col == 0 then "0" else "pos"} | {if p.line == s.line then "same" else "next"} line"
        | _, _ => "not asked"}",
      s!"propbodyT | {if PKeyAsked.propLineBodyB s then "holds" else "FAILS"}"]
    match scanNextToken s with
    | .ok (some t) =>
      let mut atp := false
      match scanNextToken_preprocess s with
      | .ok (some (p, c)) =>
        atp := decide (AtSeqProp p c)
        let nl := (s.tokens.back?.map fun x => x.val.isNodeBody || x.val == .flowSequenceEnd || x.val == .flowMappingEnd) == some true
        if s.flowLevel == 0 && nl && p.line == s.line && s.col != 0 then
          out := out ++ [if p.simpleKeyAllowed then "nodeline | FAILS" else "nodeline | holds"]
        if s.flowLevel == 0 && nl && P287.contentArmB s c then
          out := out ++ [if p.simpleKeyAllowed then s!"nodecontent | holds | {if p.line == s.line then "same" else "later"} line" else "nodecontent | FAILS"]
        if s.flowLevel == 0 && nl && P287.contentArmB s c && p.line == s.line then
          out := out ++ [s!"nodesame | s.col {if s.col == 0 then "0" else "POSITIVE"} | last {repr (s.tokens.back?.map (·.val))} | c {repr c} | s.ska {s.simpleKeyAllowed}"]
        let nlt := (t.tokens.back?.map fun x => x.val.isNodeBody || x.val == .flowSequenceEnd || x.val == .flowMappingEnd) == some true
        if t.flowLevel == 0 && nlt && t.tokens.size != s.tokens.size then
          let arm := if c == '*' then "alias" else if c == '|' || c == '>' then "block scalar" else if c == '\'' || c == '"' then "quoted" else if c == ']' || c == '}' then "flow close" else if P287.contentArmB s c then "plain" else s!"OTHER {repr c}"
          out := out ++ [s!"stepnode | {arm} | {if !t.simpleKeyAllowed then "ska false" else if t.col == 0 then "ska true at col 0" else "FAILS: ska true off col 0"}"]
        if s.flowLevel == 0 && p.line == s.line && p.simpleKeyAllowed != s.simpleKeyAllowed then
          out := out ++ ["preline | FAILS"]
        if s.flowLevel == 0 && P278.propB s && P287.contentArmB s c && !p.simpleKeyAllowed && c != '&' && c != '!' then
          out := out ++ [if c != '*' && p.offset != s.offset then "propbody | holds" else s!"propbody | FAILS | {if c == '*' then "alias" else "adjacent"}"]
        if atp then out := out ++ [if decide (Doom t) then "est" else "EST-FAIL"]
        let dm := if atp then "at the property" else if decide (Doom s) || decide (Doom t) then "in doom" else "off doom"
        if s.flowLevel == 0 && t.flowLevel == 0 && P287.contentArmB s c && !t.simpleKeyAllowed then
          let prop := c == '&' || c == '!'
          let owed := !(P278.clearB s p t c || P285.compactClearB s p t c ||
            (c != '&' && c != '*' && c != '!' && c != '|' && c != '>' && p.simpleKeyAllowed &&
              (t.line != p.line || p.implicitValueLine == some p.line ||
                (match p.indents.back? with | some top => top.isSequence && top.column == (p.col : Int) | none => false))))
          let lab := if !owed then "not asked: `KeyOwed` refuted"
            else if P278.propB s && P281.propClearB s p t c then "not asked: `PropOwed` refuted"
            else if prop && b && P287.propRunClearB s then "not asked: `PropRunOwed` refuted"
            else if !P287.keyColonB t then s!"asked, `ColonKey` by `colonKey_of_noColon`: {P757.noColonWhy t}"
            else "asked, an inherited key's `:` next"
          let mir := if P287.noPropKeyB t then "refuted" else if !levelsB t then "refuted-levels" else "open"
          out := out ++ [s!"key | {lab} | `PropKey` {mir} | {dm}"]
          let nodeLast := (s.tokens.back?.map fun x => x.val.isNodeBody || x.val == .flowSequenceEnd || x.val == .flowMappingEnd) == some true
          let arm := if c == '*' then "alias" else if c == '|' || c == '>' then "block" else if c == '\'' || c == '"' then "quoted" else if c == '[' || c == '{' then "flow open" else if c == ':' then "plain at `:`" else "plain"
          if !prop && (t.line == p.line || c == '*') && !p.simpleKeyAllowed then
            out := out ++ [s!"unsaved | behind {if nodeLast then "a node" else if P278.propB s then "a property" else "OTHER"} | {arm} | {if p.offset == s.offset then "adjacent" else if p.line != s.line then "LATER LINE" else "across whites"} | {lab} | {facts t}"]
          if c == ':' && p.simpleKeyAllowed && p.line == s.line && s.col != 0 && nodeLast then
            out := out ++ [s!"fresh | {lab} | {facts p} | after: {facts t}"]
          if PKeyAsked.askedB s p t c b then
            out := out ++ [s!"asked | {if prop then "prop" else "body"} | {facts t} | {P757.noColonWhy t}{if P287.keyColonB t then ", INHERITED" else ""} | {dm}"]
          if PKeyAsked.askedB s p t c b && !prop then
            let nx := match scanNextToken_preprocess t with
              | .ok (some (q, ':')) =>
                let acc := match scanNextToken_dispatchBlockIndicators (P146.ad q) ':' with | .ok (some _) => !q.directivesPresent | _ => false
                (if q.simpleKey.pos.offset == q.offset then "`:` key at cursor"
                else if !q.simpleKey.possible then "`:` no key"
                else if (match q.explicitKeyLine with | some l => l != q.line && q.simpleKey.pos.line == l | none => false) then "`:` `?` pending"
                else if acc then "`:` INHERITED ACCEPTED" else "`:` inherited") ++ (if acc then ", step taken" else ", step refused")
              | _ => "no `:`"
            out := out ++ [s!"mech | {if c == '*' then "alias" else if c == '|' || c == '>' then "block" else if c == '\'' || c == '"' then "quoted" else if c == ':' then "plain at `:`" else "plain"} | {if t.line != p.line then "multi" else "one"} line | key {if p.simpleKeyAllowed then "at body" else if !p.simpleKey.possible then "none" else if p.simpleKey.pos.line == p.line then "earlier, same line" else if p.simpleKey.pos.line < p.line then "earlier line" else "AHEAD"} | {facts t} | {nx}{if t.line == p.line then s!" | value line by {wIvl}, doc line by {wDoc}, top by {wTop} | {if (p.col : Int) ≤ p.currentIndent then "at or left of the level" else "right of the level"}" else ""}"]
          if P287.keyColonB t then
            out := out ++ [s!"inherited | {if prop then "prop" else "body"} | {lab} | {facts t} | {dm}"]
      | _ => pure ()
      if decide (Doom s) then out := out ++ [if decide (Doom t) then "kept" else "PRES-FAIL"]
      let l := rws.getD i ""
      if l != "other" && l != "flow" && l != "" then
        let f := l.splitOn " | "
        out := out ++ [s!"1004 | {f.getD 0 ""} | {f.getD 4 ""} | next {f.getD 6 ""} | {if atp then "at the property" else if decide (Doom t) then "in doom" else "off doom"}"]
      b := P287.nextFlag s b t
      let ch := match scanNextToken_preprocess s with | .ok (some (_, c)) => s!"a `{c}` step" | _ => "a step"
      if t.implicitValueLine != s.implicitValueLine then wIvl := ch
      if t.docStartLine != s.docStartLine then wDoc := ch
      if t.indents.size != s.indents.size || t.indents.back?.map (fun e => (e.column, e.isSequence)) != s.indents.back?.map (fun e => (e.column, e.isSequence)) then wTop := ch
      i := i + 1
      s := t
    | .ok none =>
      if decide (Doom s) then
        out := out ++ [match scanLoop s 1 with
          | .ok _ => "END-FAIL"
          | .error e => s!"end: {match scanLoop_checkDanglingNode s with | .error _ => "`scanLoop_checkDanglingNode`" | .ok _ => "OTHER"} | {ctor e}"]
      fuel := 0
    | .error _ =>
      if decide (Doom s) then out := out ++ ["step: " ++ refuser s]
      match scanNextToken_preprocess s with
      | .ok (some (p, _)) =>
        if s.flowLevel == 0 && p.line == s.line && s.col != 0 &&
            (s.tokens.back?.map fun x => x.val.isNodeBody || x.val == .flowSequenceEnd || x.val == .flowMappingEnd) == some true then
          out := out ++ [if p.simpleKeyAllowed then "nodeline at a refused step | FAILS" else "nodeline at a refused step | holds"]
      | _ => pure ()
      fuel := 0
  let k := P869.cls r
  return (out ++ [if any then (if k == 2 then "input doomed" else "INPUT DOOMED, SCAN OK") else "input clear"]).map (s!"cls {k} | " ++ ·)

def histK (rs : List String) : List (String × Nat) :=
  let ls := rs.flatMap verdicts
  (ls.eraseDups.map fun l => (l, ls.count l)).mergeSort fun a b => a.1 ≤ b.1

/-- Hand-built inputs aimed at `NodeNic` and `NodeColonCheck`: a `:` behind a finished node on its line and across a line, by the node's kind and its context. -/
def handNode : List String :=
  ["[a] b", "[a]: b", "[a] : b", "[a]:b", "{a: b} c", "{a: b}: c", "{a: b} : c", "{a: b}:c", "*a b", "*a : b", "*a: b", "*a :b", "\"a\" b", "\"a\": b",
   "\"a\" : b", "\"a\":b", "'a': b", "'a':b", "'a' :b", "a :b", "a:b", "- [a]: b", "- [a]:b", "- \"a\":b", "- \"a\" :b", "- *a :b", "? [a]: b",
   "? \"a\":b", "? [a]:b", "k: [a]:b", "k: \"a\":b", "k: \"a\" :b", "k: *a :b", "--- \"a\":b", "--- \"a\" :b", "--- [a]:b", "--- a :b", "--- [a] :b",
   "\"a\"\t:b", "[a]\t:b", "[a]\t: b", "\"a\"\t: b", "*a\t:b", "[a,\n]:b", "[a,\n ]:b", "[a,\n] :b", "k:\n - [a,\n ]:b", "k:\n - [a,\n  ]:b",
   "k:\n - - [a,\n   ]:b", "k:\n - - [a,\n   ] :b", "{a: c,\n}:b", "k:\n - {a: c,\n  }:b", "\"a\n b\":c", "\"a\n b\" :c", "- \"a\n  b\":c",
   "- \"a\n  b\" :c", "k:\n  \"a\n  b\" :c", "'a\n b' :c", "[a] #c\n:b", "[a]\n:b", "[a]\n :b", "- [a]\n :b", "\"a\"\n:b", "\"a\"\n :b",
   "- \"a\"\n  :b", "*a\n :b", "|\n a\n:b", "|\n a\n :b", "|\n a\x01b", "|\n a\x01:b", "|\n a\uFEFF:b", "|\n a\r:b", "|\n a", ">\n a\n:b",
   "- |\n a\n :b", "- |\n  a\n:b", "k: |\n a\n:b", "k: |\n  a\n :b", "k: |\n  a\x01:b", "[a]\x01:b", "\"a\"\x01:b", "[[a]]:b", "[[a] ]:b",
   "[{a: b}]:c", "{a: [b]}:c", "[a][b]", "[a]:[b]", "[a] :[b]", "\"a\":\"b\"", "\"a\" :\"b\"", "\"a\" \"b\"", "[a]:", "[a] :", "\"a\":", "\"a\" :",
   "*a :", "&x [a]:b", "&x \"a\":b", "&x \"a\" :b", "!t [a] :b", "&x !t \"a\" :b", "? - [a]:b", "? - \"a\" :b", "- ? \"a\" :b", "- - \"a\" :b",
   "- - [a]:b", "- - - [a] :b", "a: [b]:c", "a: [b] :c", "a:\n  [b]:c", "a:\n  [b] :c", "a:\n  \"b\" :c", "a:\n  \"b\":c", "a:\n- [b]:c",
   "a:\n- \"b\" :c", "%YAML 1.2\n--- [a]:b", "%YAML 1.2\n--- \"a\" :b", "...\n[a]:b", "a\n...\n\"b\" :c", "--- |\n a\n:b", "---\n[a]:b",
   "---\n\"a\" :b", "[a] : b : c", "\"a\" : b :c", "[a]:b:c", "\"a\" ::", "[a] ::", "[a]: :", "\"a\": :", "\t[a]:b", "\t\"a\" :b", " [a]:b",
   " \"a\" :b", "  [a]\t\t:b", "[a]  :b", "\"a\"  :b", "*a  :b", "[\n]:b", "{\n}:b", "[] :b", "{} :b", "[]:b", "{}:b"]

/-- Hand-built inputs aimed at `SameLineSaved` and `PropLineBody`: item 1029's forty (margin, behind a property, at a non-zero column, in flow, rejected), then a body behind a property by its gap, its kind and its context. -/
def handSide : List String :=
  ["...", "---", "--- a", ".a", " ...", "-a", ":a", "?a", "!t ...", "&a ---", "!t --- a", "&a .a", "!t  ...", "&a -a", "!t :a", "&a ?a",
   "- ...", "  ---", "- --- a", "a: .a", "-  ...", "- -a", "a: :a", "- ?a", "[-a]", "[:a]", "[?a]", "[...]", "[\n...\n]", "[\n--- a]", "[.a]",
   "{a: -b}", "- a\nb", "a\n- b", "a: b: c", "[\n---\n]", "... a\n%", "-a: [", "a\n\t- b", "?a: 'b"] ++
  (["", "- ", "? ", "k: ", "--- ", "---\n", "k:\n  ", "- - ", "\t", "k: v\n", "%YAML 1.2\n--- ", "...\n", "? a\n: "].flatMap fun pre =>
    ["!<t>: v", "!<t>:v", "!<t> : v", "!<t>:", "!<t>", "&a *b", "&a*b", "&a *b : c", "&a\n", "&a", "&a\n*b", "&a\nb: c", "&a\n: c", "!t\n",
     "&a !t *b", "&a !<t>: v", "!<t> &a: v", "&a b: c", "&a b : c", "&a \"b\": c", "&a 'b' : c", "&a\tb: c", "&a\t*b", "!t b", "!t b c: d",
     "&a :b", "&a ::", "&a :", "!:", "! :", "!!: v", "&a |\n b\n", "&a # c\nb: c", "&a [b]: c", "&a {b: c}: d"].map fun body => pre ++ body).eraseDups

/-- The inputs of the suite's cases under `dir/src`. -/
def suitePop (dir : String) : IO (List String) := do
  let mut out : List String := []
  for e in (← System.FilePath.readDir (dir ++ "/src")).insertionSort (fun a b => a.path.toString < b.path.toString) do
    if e.path.extension == some "yaml" then
      for tc in Tests.SuiteRunner.parseTestFile (e.path.fileStem.getD "") (← IO.FS.readFile e.path) do
        out := out ++ [Tests.SuiteRunner.unescapeTestYaml tc.yaml]
  return out

public def main (args : List String) : IO Unit := do
  match args with
  | ["hist", pop] => for (l, n) in histK (popOf pop) do IO.println s!"hist {pop} {n} {l}"
  | ["suite", dir] => for (l, n) in histK (← suitePop dir) do IO.println s!"hist suite {n} {l}"
  | ["pairs"] => for r in pairs do IO.println s!"{repr r} {(verdicts r).map fun l => " | ".intercalate ((l.splitOn " | ").drop 1)} cls {P869.cls r}"
  | "one" :: rs => for r in rs do
      IO.println s!"{repr r} {((verdicts (r.replace "\\n" "\n" |>.replace "\\t" "\t" |>.replace "\\x01" "\x01" |>.replace "\\r" "\r" |>.replace "\\ufeff" "\uFEFF")).filter fun l => (l.splitOn "keyline").length == 1 && (l.splitOn "keypos").length == 1).map fun l => " | ".intercalate ((l.splitOn " | ").drop 1)}"
  | ["rows", w, pop] => for r in (if pop == "hand" then handNode else if pop == "side" then handSide else if pop == "break" then breakers else if pop == "break3" then breakers3 else popOf pop) do
      for l in (verdicts r).filter fun l => (l.splitOn w).length > 1 do IO.println s!"{repr r} {" | ".intercalate ((l.splitOn " | ").drop 1)}"
  | ["rowsuite", w, dir] => for r in (← suitePop dir) do
      for l in (verdicts r).filter fun l => (l.splitOn w).length > 1 do IO.println s!"{repr r} {" | ".intercalate ((l.splitOn " | ").drop 1)}"
  | ["hand"] => for (l, n) in histK handNode do IO.println s!"hist hand {n} {l}"
  | ["side"] => for (l, n) in histK handSide do IO.println s!"hist side {n} {l}"
  | ["break3"] => for (l, n) in histK breakers3 do IO.println s!"hist break3 {n} {l}"
  | ["break"] => for (l, n) in histK breakers do IO.println s!"hist break {n} {l}"
  | ["break2"] => for (l, n) in histK breakers2 do IO.println s!"hist break2 {n} {l}"
  | ["break1"] => for (l, n) in histK breakers1 do IO.println s!"hist break1 {n} {l}"
  | ["apairs"] => for r in askedPairs do IO.println s!"{repr r} {((verdicts r).filter fun l => (l.splitOn "| mech |").length > 1 || (l.splitOn "| asked |").length > 1 || (l.splitOn "FAILS").length > 1 && (l.splitOn "keyline").length > 1).map fun l => " | ".intercalate ((l.splitOn " | ").drop 1)} cls {P869.cls r}"
  | ["runs"] => for (l, n) in histK runWitnesses do IO.println s!"hist runs {n} {l}"
  | ["hunt"] => for (l, n) in histK witnesses do IO.println s!"hist hunt {n} {l}"
  | ["witness"] => for r in witnesses do IO.println s!"{repr r} {((verdicts r).filter fun l => (l.splitOn "| asked").length > 1 || (l.splitOn "| key |").length > 1).map fun l => " | ".intercalate ((l.splitOn " | ").drop 1)} cls {P869.cls r}"
  | ["bad", pop] =>
    IO.println (repr (((popOf pop).filter fun r => (verdicts r).any fun l => (l.splitOn "FAIL").length > 1 || (l.splitOn "OFF DOOM").length > 1 || (l.splitOn "SCAN OK").length > 1).take 12))
  | ["fails", pop] =>
    for w in ["no `:` next", "the `:` refused", "the key saved at the `:`", "a `?` pending"] do
      IO.println s!"{w}: {repr (((popOf pop).filter fun r => (verdicts r).any fun l =>
        (l.splitOn "FAILS").length > 1 && (l.splitOn w).length > 1).mergeSort (fun x y => x.length ≤ y.length) |>.take 6)}"
  | _ => IO.println "keydoomsweep hist POP | suite DIR | pairs | bad POP"
