/-
Copyright (c) 2026 L4YAML contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import L4YAML.Api
meta import Lean.Elab.Command

/-!
# The consumer root `L4YAML.Api` (guard)

This module reaches the library through `public import L4YAML.Api` alone, the
way a downstream package does, and checks the two claims that root makes:

1. every name a consumer is told to use resolves through that one import, and
   the `FromYaml`/`ToYaml` deriving handlers are registered for the importer;
2. its import closure inside the library is the pinned number of modules, of
   which the pinned number are under `L4YAML.Proofs` — far below the umbrella
   `L4YAML`, which imports nearly every proof.

The closure is read off this module's own environment header, so it is the
set of modules Lean loaded, not a count of `import` lines.
-/

namespace Tests.Guards.ApiRoot

open L4YAML

/-! ## 1. The names resolve -/

structure Endpoint where
  host : String
  port : Nat
  tags : List String := []
deriving Repr, BEq, L4YAML.Schema.FromYaml, L4YAML.Schema.ToYaml

def typedParse (s : String) : Except YamlError Endpoint := parseAs Endpoint s
def typedValue (e : Endpoint) : YamlValue := toYaml e
def typedDump (e : Endpoint) : String := Schema.Dump.dumpTyped e
def schemaFailure : SchemaError → YamlError := YamlError.schemaError
def resolved (v : YamlValue) : Schema.YamlType := Schema.resolve v
def fromResolved (t : Schema.YamlType) : Except SchemaError Nat :=
  Schema.FromYamlType.fromYamlType? t
def dumped (v : YamlValue) : String := Dump.dump v
def json (v : YamlValue) : String := Json.yamlToJson v
def documents (s : String) : Except ScanError (Array YamlDocument) := TokenParser.parseYaml s
def documentsIx (s : String) : Except ScanError (Array YamlDocument) :=
  TokenParser.Indexed.parseYamlIx s
def single (s : String) : Except ScanError YamlValue := TokenParser.Indexed.parseYamlSingleIx s
def limited (s : String) := parseYamlSafe s ParserLimits.strict
def limitedSingle (s : String) := parseYamlSingleSafe s
def singleClassic (s : String) : Except ScanError YamlValue := TokenParser.parseYamlSingle s
def typed (s : String) : Except ScanError Schema.YamlType := parseTyped s
def emitted (v : YamlValue) : String := Emit.emit v
def emittedDocument (d : YamlDocument) : String := Emit.emitWithComments d
def loadDefaults : Config.LoadConfig := {}
def configLimits : ParserLimits := Config.configParserLimits
def configParse (s : String) : Except String Endpoint := Config.parseConfigYaml Endpoint s

/-! ## 2. The closure is slim -/

/-- `closure=N proofs=P`: the `L4YAML` modules a consumer of `L4YAML.Api` loads
(the root included), and how many of them are under `L4YAML.Proofs`. -/
-- Schema imports Spec.CoreSchema for numeric spellings. No proof module is added.
def expectedClosure : String := "closure=65 proofs=18"

open Lean Elab Command in
run_cmd do
  let mods := (← getEnv).header.moduleNames.filter (`L4YAML).isPrefixOf
  let proofs := mods.filter (`L4YAML.Proofs).isPrefixOf
  let got := s!"closure={mods.size} proofs={proofs.size}"
  if got != expectedClosure then
    throwError "the import closure of `L4YAML.Api` moved.\nexpected: {expectedClosure}\ngot: {got}"

end Tests.Guards.ApiRoot
