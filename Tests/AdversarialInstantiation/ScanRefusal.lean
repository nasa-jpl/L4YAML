module

public import L4YAML.Parser.Composition

/-! Item 1011's reading of a scanner's refusals off a file of inputs (one per line, the bytes in hex):
`lake exe scanrefusal FILE` prints, per input, its class (0 accepted, 1 the parser's refusal, 2 the
scanner's) and the scanner's error.  It imports no proof, so it builds on a scanner under a flip.
Read by hand, twice; not a gate. -/

def unhex (l : String) : String :=
  let d (c : Char) : UInt8 := (if c.isDigit then c.toNat - 48 else c.toNat - 87).toUInt8
  let rec go : List Char → ByteArray → ByteArray
    | a :: b :: r, acc => go r (acc.push (d a * 16 + d b))
    | _, acc => acc
  (String.fromUTF8? (go l.toList ByteArray.empty)).getD ""

public def main (args : List String) : IO Unit := do
  match args with
  | [file] =>
    for l in (← IO.FS.lines file) do
      let r := unhex l
      match L4YAML.Scanner.scan r with
      | .error e => IO.println s!"2 {repr e}"
      | .ok _ => match L4YAML.TokenParser.parseYaml r with
        | .error _ => IO.println "1 -"
        | .ok _ => IO.println "0 -"
  | _ => IO.println "scanrefusal FILE"
