module

public import L4YAML.Spec.Types
public import L4YAML.Parser.Composition
public import L4YAML.Parser.IndexedComposition
public import L4YAML.Schema.Schema
public import L4YAML.Schema.FromToYaml
public import L4YAML.Schema.Deriving
public import L4YAML.Schema.Api
public import L4YAML.Schema.Dump
public import L4YAML.Output.Dump
public import L4YAML.Output.Emitter
public import L4YAML.Output.Json
public import L4YAML.Config.Limits
public import L4YAML.Config.Config
public import L4YAML.Config.LoadConfig

@[expose] public section Blanket

/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# L4YAML — the public API root for consumers

`public import L4YAML.Api` is the import for a package that *uses* the
library: it brings the parser, the typed schema layer, the emitters and the
configuration, and nothing else.

## What it offers

- **Values**: `L4YAML.YamlValue`, `L4YAML.YamlDocument`, the errors
  `L4YAML.ScanError`, `L4YAML.SchemaError`, `L4YAML.YamlError`
  (`L4YAML.Spec.Types`, `L4YAML.Schema.Schema`).
- **Parsing**: `L4YAML.TokenParser.parseYaml`, `parseYamlSingle`
  (`L4YAML.Parser.Composition`) and the indexed parser
  `L4YAML.TokenParser.Indexed.parseYamlIx`, `parseYamlSingleIx`
  (`L4YAML.Parser.IndexedComposition`).
- **Typed parsing**: `L4YAML.parseAs`, `L4YAML.toYaml`, `L4YAML.parseTyped`
  (`L4YAML.Schema.Api`); the classes `L4YAML.Schema.FromYaml`,
  `L4YAML.Schema.ToYaml`, `L4YAML.Schema.FromYamlType` with `fromYamlType?`,
  and the resolved type `L4YAML.Schema.YamlType`
  (`L4YAML.Schema.FromToYaml`, `L4YAML.Schema.Schema`); the
  `deriving L4YAML.Schema.FromYaml, L4YAML.Schema.ToYaml` handlers
  (`L4YAML.Schema.Deriving`).
- **Output**: `L4YAML.Dump.dump` (`L4YAML.Output.Dump`), the emitter
  (`L4YAML.Output.Emitter`), `L4YAML.Schema.Dump.dumpTyped`
  (`L4YAML.Schema.Dump`) and `L4YAML.Json.yamlToJson` (`L4YAML.Output.Json`).
- **Limits and configuration**: `L4YAML.ParserLimits`, `L4YAML.parseYamlSafe`,
  `parseYamlSingleSafe` (`L4YAML.Config.Limits`) and configuration loading
  (`L4YAML.Config.Config`, `L4YAML.Config.LoadConfig`).

## What it leaves out

The umbrella module `L4YAML` imports this module and additionally brings the
proofs (`L4YAML.Proofs.*`), the algebraic law library, the surface grammar and
the C FFI.  Import the umbrella to state or use a theorem about the parser;
import this module to call it, and to document a consumer's API (doc-gen4 over
this root generates pages for its import closure only, a fraction of the
umbrella's).

The scanner facts under `L4YAML.Proofs.Foundation` and `L4YAML.Proofs.Scanner`
are still in this module's import closure: the indexed parser is defined over
them.  `Tests/Guards/ApiRoot.lean` pins the closure and checks that every name
listed above resolves through this import alone.
-/

end Blanket
