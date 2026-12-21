module

public import L4YAML.Proofs.Parser.StreamShapeDoc
public import L4YAML.Proofs.Serialization.ScannerShape

@[expose] public section

/-! # Parser acceptance gives the token grammar on the scanner's output

7.7 `parse_iff_grammar`, leg `shape`, accepted side: reduced to two facts about `scanFiltered`'s
output, `PropsShaped` and `BlocksClosed`.  The directive and stream-end facts are already lemmas. -/

namespace L4YAML.Proofs.StreamShape

open L4YAML L4YAML.Scanner L4YAML.TokenParser
open L4YAML.Proofs.TokenGrammar
open L4YAML.Proofs.Serialization.ScannerShape

/-- The scanner's filtered output ends with its only `.streamEnd`. -/
lemma scanFiltered_StreamEndLast (input : String) (ts : Toks)
    (h : scanFiltered input = .ok ts) : StreamEndLast ts :=
  ⟨(scanFiltered_streamEnd_last input ts h).2, scanFiltered_streamEnd_index input ts h⟩

/-- Scanned tokens the parser accepts have the grammar's shape, given the two open scanner facts. -/
lemma tokenGrammar_of_scan_accepted {input : String} {ts : Toks} {docs : Array YamlDocument}
    (hs : scanFiltered input = .ok ts) (hp : parseStream ts = .ok docs)
    (hP : PropsShaped ts) (hB : BlocksClosed ts) : TokenGrammar ts :=
  tokenGrammar_of_parseStream hP (scanFiltered_DirectivesClosed input ts hs) hB
    (scanFiltered_StreamEndLast input ts hs) hp

end L4YAML.Proofs.StreamShape
