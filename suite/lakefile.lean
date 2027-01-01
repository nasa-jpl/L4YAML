import Lake
open Lake DSL

/-- Link CTranslate2 into L4YAML binaries only on explicit request
    (`lake build -Kleancopilot=on`) — needed only if an exe/dynlib of THIS package
    imports LeanCopilot. Interactive `suggest_tactics` in the editor does NOT need
    it (LeanCopilot's own precompiled module dynlibs carry the FFI); linking it
    unconditionally gives every exe a runtime dependency on libctranslate2.so.4
    (+ GLIBCXX_3.4.30 via the pixi env), breaking them outside `pixi run`. Only
    meaningful when LeanCopilot is enabled — see the gated `require` in the root `lakefile.lean`. -/
def leanCopilotLinkArgs : Array String :=
  if (get_config? leancopilot).isSome then
    #["-L./.lake/packages/LeanCopilot/.lake/build/lib", "-lctranslate2"]
  else
    #[]

/-- The test suite, guards, censuses, gate and test executables of L4YAML: a
package of its own, so a project that requires `L4YAML` neither sees nor builds
them.  The sources stay where they are (`srcDir` is the repository root). -/
package L4YAMLSuite where
  srcDir := ".."
  moreLinkArgs := leanCopilotLinkArgs
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require L4YAML from ".."

@[default_target]
lean_lib «Tests.Guards» where
  roots := #[`Tests.Guards]
  -- Importer-side opt-out, scoped to the libraries that still hold legacy census
  -- files on purpose: a body-reading census cannot take a `module` header without
  -- `import all` of every module it walks (TODO/l4yaml-module-system.md).  Set per
  -- library, NOT on the package: on the package it also exempts `lean_lib L4YAML`
  -- from its own `requiresModuleSystem`, which a positive control caught --
  -- a genuine legacy library file then built with no complaint at all.
  allowNonModules := true

-- The test-tree proof of `parse_iff_grammar` for every input.  A library of its
-- own: some of its modules redeclare names of `Tests.Guards` modules, so the two
-- cannot be imported together.
@[default_target]
lean_lib Section77 where
  roots := #[`Tests.Guards.Proofs.Section77]
  allowNonModules := true

-- Item 219's census module, made a library of its own at item 220 so that
-- later censuses can IMPORT its predicates and its walk.  Its runnable entry
-- point is `Tests.DeclineReachMain`; a module carrying a root-level `main`
-- cannot be imported.
@[default_target]
lean_lib «Tests.DeclineReachCensus» where
  roots := #[`Tests.DeclineReachCensus]
  allowNonModules := true

-- Item 220's census, likewise a library: `Tests.Guards.Proofs.DeclineArmLattice`
-- imports it, and its entry point is `Tests.DeclineArmMain`.
@[default_target]
lean_lib «Tests.DeclineArmCensus» where
  roots := #[`Tests.DeclineArmCensus]

-- Item 221's census, likewise a library: `Tests.Guards.Proofs.DeclineArmInvariants`
-- imports it, and its entry point is `Tests.DeclineCornerMain`.
@[default_target]
lean_lib «Tests.DeclineCornerCensus» where
  roots := #[`Tests.DeclineCornerCensus]

-- Runnable proof-engineering demonstrations (one per Blueprint Reflection) — kept
-- as a single library, separate from the behavioural L4YAML test suites. See
-- Tests/Reflections.lean for the index.
@[default_target]
lean_lib «Tests.Reflections» where
  roots := #[`Tests.Reflections]

lean_lib «Tests.VerifiedResult» where
  roots := #[`Tests.VerifiedResult]

lean_lib «Tests.SuiteRunner.Meta» where
  roots := #[`Tests.SuiteRunner.Meta]

lean_lib «Tests.SuiteRunner.HtmlReport» where
  roots := #[`Tests.SuiteRunner.HtmlReport]

lean_lib «Tests.Main» where
  roots := #[`Tests.Main]
lean_lib «Tests.SuiteRunner.Reports» where
  roots := #[`Tests.SuiteRunner.Reports]

lean_lib Demo

lean_exe tests where
  root := `Tests.Main.Runner

lean_exe demo where
  root := `Demo.Runner

@[default_target]
lean_exe suiterunner where
  root := `Tests.SuiteRunner.Main

@[default_target]
lean_exe eventscore where
  root := `Tests.SuiteRunner.EventScore

-- aligntest: golden/idempotence/token-shape tests for l4yaml-fmt (Tests/align).
@[default_target]
lean_exe aligntest where
  root := `Tests.AlignTest

-- Item 219: the DECLINE-REACH census (controls + enumerated domain always; the
-- 402-leaf corpus half when the yaml-test-suite data directory is passed).
@[default_target]
lean_exe declinereach where
  root := `Tests.DeclineReachMain

-- Item 220: the ARM census (the row x park matrix, the synthetic-state
-- lattice, and one alphabet per residual zero; the corpus when a data
-- directory is passed).
@[default_target]
lean_exe declinearm where
  root := `Tests.DeclineArmMain

-- Item 221: the MINIMAL-ZERO search — the six-atom histogram over the walk,
-- and for each of item 220's five residual containments the smallest
-- sub-conjunction of its separator profile that still reads zero.
@[default_target]
lean_exe declinecorner where
  root := `Tests.DeclineCornerMain

@[default_target]
lean_exe queryresults where
  root := `Tests.QueryResults

lean_lib «Tests.PropertyTests» where
  roots := #[`Tests.PropertyTests]

@[default_target]
lean_exe propertytests where
  root := `Tests.PropertyTests.Runner

lean_lib «Tests.MutationSuiteTests» where
  roots := #[`Tests.MutationSuiteTests]

@[default_target]
lean_exe mutationtests where
  root := `Tests.MutationSuiteTests.Runner

lean_lib «Tests.TraceEnum» where
  roots := #[`Tests.TraceEnum]

/-- Search instrument: the traces the grammar mirror admits on an input. Proves nothing. -/
@[default_target]
lean_exe traceenum where
  root := `Tests.TraceEnum.Runner

/-- Search instrument: the scanner's refusals by constructor against the grammar mirror. Proves nothing. -/
@[default_target]
lean_exe scansweep where
  root := `Tests.TraceEnum.ScanSweep

/-- Search instrument: the restated cursor twin on the large sweeps, read by hand. Proves nothing. -/
@[default_target]
lean_exe owedsweep where
  root := `Tests.AdversarialInstantiation.OwedRestatementSweep

/-- Search instrument: item 953's node-walk rows on the large sweeps, read by hand. Proves nothing. -/
@[default_target]
lean_exe nodewalksweep where
  root := `Tests.AdversarialInstantiation.NodeWalkSweep

/-- Search instrument: item 970's rows of the bare `plain` reading on the large sweeps, read by hand. Proves nothing. -/
@[default_target]
lean_exe plainwalksweep where
  root := `Tests.AdversarialInstantiation.PlainWalkSweep

/-- Search instrument: item 972's rows on the two holes of `cursor_node_stop_tail`, read by hand. Proves nothing. -/
@[default_target]
lean_exe plainroutesweep where
  root := `Tests.AdversarialInstantiation.PlainRouteSweep

/-- Search instrument: item 1009's classes of the bare `plain` steps no flow-node reading completes, read by hand. Proves nothing. -/
@[default_target]
lean_exe plainreadingsweep where
  root := `Tests.AdversarialInstantiation.PlainReadingMain

/-- Search instrument: item 1009's rows by side of the bare plain step's named hypotheses (`sides`) and of the comments read from the scanner's stop (`blank`), read by hand. Proves nothing. -/
@[default_target]
lean_exe plainsidesweep where
  root := `Tests.AdversarialInstantiation.PlainSidesMain

/-- Search instrument: item 1015's rows of the key-side and shared hypotheses of the bare plain step (`steps`) and of `ValStart` at every position (`val`), read by hand. Proves nothing. -/
@[default_target]
lean_exe plainkeysweep where
  root := `Tests.AdversarialInstantiation.PlainKeySharedMain

/-- Search instrument: item 1019's rows of the corrected key-side statements and of the scanner facts `KeyStop` lacks at the bare plain step (`steps`), and of the sweeps' states against `stepN` from `scanSeed` (`prefix`), read by hand. Proves nothing. -/
@[default_target]
lean_exe plaincorrectedsweep where
  root := `Tests.AdversarialInstantiation.PlainCorrectedMain

/-- Search instrument: item 1020's rows of the states of `P930.steps` against the scan-prefix statement, read by hand. Proves nothing. -/
@[default_target]
lean_exe stepsprefixsweep where
  root := `Tests.AdversarialInstantiation.StepsPrefixMain

/-- Standing instrument: item 1021's rows of the state-only sides of the open `Owed` cases at the steps of `P930.steps`. Proves nothing. -/
@[default_target]
lean_exe owedsidesweep where
  root := `Tests.AdversarialInstantiation.OwedSideMain

/-- Standing instrument: item 1023's rows of the pieces of the `plain` step at the steps of `P930.steps`. Proves nothing. -/
@[default_target]
lean_exe plainpiecesweep where
  root := `Tests.AdversarialInstantiation.PlainPieceMain

/-- Standing instrument: item 1023's bare `plain` steps by content character (`Hd CP`). Proves nothing. -/
@[default_target]
lean_exe plainheadsweep where
  root := `Tests.AdversarialInstantiation.PlainHeadMain

/-- Standing instrument: item 1030's saved-key columns at the plain steps. Proves nothing. -/
@[default_target]
lean_exe plainrepairsweep where
  root := `Tests.AdversarialInstantiation.PlainHeadRepairMain

/-- Search instrument: item 1026's rows of the reached states against the saved key as a fold of the tokens, read by hand. Proves nothing. -/
@[default_target]
lean_exe keyreplaysweep where
  root := `Tests.AdversarialInstantiation.KeyReplayMain

/-- Pricing instrument: item 1025's rows of what the mirror lists where `KeySavedE` and `KeyStop` ask for an implicit key. Proves nothing. -/
@[default_target]
lean_exe mirrortiesweep where
  root := `Tests.AdversarialInstantiation.MirrorTieMain

/-- Search instrument: item 1000's `StartRest` rows on the large sweeps, read by hand. Proves nothing. -/
@[default_target]
lean_exe startrestsweep where
  root := `Tests.AdversarialInstantiation.StartRestSweep

/-- Search instrument: item 954's property rows on the large sweeps, read by hand. Proves nothing. -/
@[default_target]
lean_exe propwalksweep where
  root := `Tests.AdversarialInstantiation.PropWalkSweep

/-- Search instrument: item 971's rows of `TailPeel`, `HeadPeel .prop` and `PropStar` on the large sweeps, read by hand. Proves nothing. -/
@[default_target]
lean_exe tailpeelsweep where
  root := `Tests.AdversarialInstantiation.TailPeelSweep

/-- Search instrument: item 977's rows of the text as it stood against the cursor twin, read by hand. Proves nothing. -/
@[default_target]
lean_exe compactsweep where
  root := `Tests.AdversarialInstantiation.CompactBehindPropSweep

/-- Search instrument: item 957's rows of the five open `trace` sides on the large populations, read by hand. Proves nothing. -/
@[default_target]
lean_exe tracesidesweep where
  root := `Tests.AdversarialInstantiation.TraceSideSweep

/-- Search instrument: item 1003's classes of the `aheadRest` stops of item 957's walk on the large populations, read by hand. Proves nothing. -/
@[default_target]
lean_exe aheadrestsweep where
  root := `Tests.AdversarialInstantiation.AheadRestClassSweep

/-- Search instrument: item 1004's rows of the steps behind a property run on the large populations, read by hand. Proves nothing. -/
@[default_target]
lean_exe propkeysweep where
  root := `Tests.AdversarialInstantiation.PropKeySweep

/-- Search instrument: item 1011's rows of the refused inputs by refusal on the large populations, read by hand. Proves nothing. -/
@[default_target]
lean_exe keyrestatesweep where
  root := `Tests.AdversarialInstantiation.KeyRestateSweep

/-- Search instrument: the `key` skeleton's pieces decided at every step of a scan on the large populations, read by hand. Proves nothing. -/
@[default_target]
lean_exe keydoomsweep where
  root := `Tests.AdversarialInstantiation.KeyDoomSweep

/-- Search instrument: item 1011's reading of a scanner's refusals off a file of inputs; imports no proof, so it builds under a flip of the scanner. Proves nothing. -/
@[default_target]
lean_exe scanrefusal where
  root := `Tests.AdversarialInstantiation.ScanRefusal

/-- Search instrument: item 1012's asked rows of `aheadRest` by the disjunct of `KeyOwed` on the large populations, read by hand. Proves nothing. -/
@[default_target]
lean_exe aheadrestrefused where
  root := `Tests.AdversarialInstantiation.AheadRestRefusedSweep

/-- Search instrument: `SavedOnLine`'s rows on the large populations, read by hand. Proves nothing. -/
@[default_target]
lean_exe savedonlinesweep where
  root := `Tests.AdversarialInstantiation.SavedOnLineSweep

/-- Search instrument: item 1008's rows of `SepsBar` at an arbitrary position, read by hand. Proves nothing. -/
@[default_target]
lean_exe scalarbaresweep where
  root := `Tests.AdversarialInstantiation.ScalarBareMain

/-- Search instrument: the rows of `PropBar`, `PropCut` and `IndentBar false` by park, property and membership, read by hand. Proves nothing. -/
@[default_target]
lean_exe scalarpropsweep where
  root := `Tests.AdversarialInstantiation.ScalarPropMain

/-- Search instrument: the rows of `IndOpen` and `PreInd` on member and non-member inputs, with and without a step, read by hand. Proves nothing. -/
@[default_target]
lean_exe indentopensweep where
  root := `Tests.AdversarialInstantiation.IndentOpenMain

lean_lib «Tests.AdversarialInstantiation» where
  roots := #[`Tests.AdversarialInstantiation, `Tests.AdversarialInstantiation.FoldStep,
    `Tests.AdversarialInstantiation.ContentRest,
    `Tests.AdversarialInstantiation.PropAcrossLine,
    `Tests.AdversarialInstantiation.ContentDedent,
    `Tests.AdversarialInstantiation.KeySlot,
    `Tests.AdversarialInstantiation.KeySlotStep,
    `Tests.AdversarialInstantiation.ContentRestPrice,
    `Tests.AdversarialInstantiation.ContentStayProp,
    `Tests.AdversarialInstantiation.ContentRestSkeleton,
    `Tests.AdversarialInstantiation.RunCrossBody,
    `Tests.AdversarialInstantiation.ContentLeftPrice,
    `Tests.AdversarialInstantiation.ContentRightPrice,
    `Tests.AdversarialInstantiation.ContentLeftBuild,
    `Tests.AdversarialInstantiation.ContentPropExcess,
    `Tests.AdversarialInstantiation.ContentAliasPrice,
    `Tests.AdversarialInstantiation.ContentTransportsPrice,
    `Tests.AdversarialInstantiation.ContentTransportsRows,
    `Tests.AdversarialInstantiation.ContentRestClassesPrice,
    `Tests.AdversarialInstantiation.ContentRestClassesRows,
    `Tests.AdversarialInstantiation.AboveLeftPrice,
    `Tests.AdversarialInstantiation.StrictRightRows,
    `Tests.AdversarialInstantiation.AboveLeftRows,
    `Tests.AdversarialInstantiation.TraceSidePrice,
    `Tests.AdversarialInstantiation.CloseKeyLineRows,
    `Tests.AdversarialInstantiation.SavedOnLineRows,
    `Tests.AdversarialInstantiation.OpenSidesPrice,
    `Tests.AdversarialInstantiation.RunFullMirror,
    `Tests.AdversarialInstantiation.UnsavedReads,
    `Tests.AdversarialInstantiation.KeyAtSavedRows,
    `Tests.AdversarialInstantiation.PropKeyRows,
    `Tests.AdversarialInstantiation.KeyRestateRows,
    `Tests.AdversarialInstantiation.AheadRestRefused,
    `Tests.AdversarialInstantiation.KeyRestateScan,
    `Tests.AdversarialInstantiation.KeyDoomSkeleton,
    `Tests.AdversarialInstantiation.KeyAskedNoColon,
    `Tests.AdversarialInstantiation.AliasRest,
    `Tests.AdversarialInstantiation.PerSiteRows,
    `Tests.AdversarialInstantiation.FlowWalkPrice,
    `Tests.AdversarialInstantiation.FlowWalkProof,
    `Tests.AdversarialInstantiation.OwedSeedPrice,
    `Tests.AdversarialInstantiation.OwedSeedProof,
    `Tests.AdversarialInstantiation.OwedLeafCensus,
    `Tests.AdversarialInstantiation.StartRestRows,
    `Tests.AdversarialInstantiation.StartAtStreamRows,
    `Tests.AdversarialInstantiation.OwedStartPrice,
    `Tests.AdversarialInstantiation.StartBehindRows,
    `Tests.AdversarialInstantiation.StartBehindScanRows,
    `Tests.AdversarialInstantiation.StartBehindColonRows,
    `Tests.AdversarialInstantiation.StartBehindLineRows,
    `Tests.AdversarialInstantiation.StartCursorRows,
    `Tests.AdversarialInstantiation.StartBehindGapRows,
    `Tests.AdversarialInstantiation.StartBehindHashRows,
    `Tests.AdversarialInstantiation.StartBehindPlainRows,
    `Tests.AdversarialInstantiation.StartBehindAllRows,
    `Tests.AdversarialInstantiation.OwedRestatement,
    `Tests.AdversarialInstantiation.NodeWalkRows,
    `Tests.AdversarialInstantiation.DoubleQuotedBareRows,
    `Tests.AdversarialInstantiation.OwedEmptyKey,
    `Tests.AdversarialInstantiation.LeadingCharRows,
    `Tests.AdversarialInstantiation.HereDirectiveRows,
    `Tests.AdversarialInstantiation.AheadRestCheck,
    `Tests.AdversarialInstantiation.AheadRestClasses,
    `Tests.AdversarialInstantiation.AheadRestNoColon,
    `Tests.AdversarialInstantiation.AheadRestNoColonCollect,
    `Tests.AdversarialInstantiation.AheadRestRefused,
    `Tests.AdversarialInstantiation.AheadRestSideCollect,
    `Tests.AdversarialInstantiation.AheadRestSideRows,
    `Tests.AdversarialInstantiation.PropWalkRows,
    `Tests.AdversarialInstantiation.SingleQuotedBareRows,
    `Tests.AdversarialInstantiation.HeadPeelBareRows,
    `Tests.AdversarialInstantiation.PropFactsRows,
    `Tests.AdversarialInstantiation.AheadRestWitness,
    `Tests.AdversarialInstantiation.PlainWalkRows,
    `Tests.AdversarialInstantiation.TailPeelRows,
    `Tests.AdversarialInstantiation.KeyRunRows,
    `Tests.AdversarialInstantiation.KeyRunIndex,
    `Tests.AdversarialInstantiation.SlotTokenRows,
    `Tests.AdversarialInstantiation.TokenSurfSample,
    `Tests.AdversarialInstantiation.SpKeyRows,
    `Tests.AdversarialInstantiation.OnePropertyKey,
    `Tests.AdversarialInstantiation.SuffixKeyRows,
    `Tests.AdversarialInstantiation.ContentAllowedRows,
    `Tests.AdversarialInstantiation.QuotedPropRows,
    `Tests.AdversarialInstantiation.HereBlockRows,
    `Tests.AdversarialInstantiation.ScalarReadRows,
    `Tests.AdversarialInstantiation.ScalarSkeletonRows,
    `Tests.AdversarialInstantiation.ScalarBareRows,
    `Tests.AdversarialInstantiation.ScalarBareCollect,
    `Tests.AdversarialInstantiation.CompactBehindProp,
    `Tests.AdversarialInstantiation.PlainReadingClasses,
    `Tests.AdversarialInstantiation.PlainBlankRows,
    `Tests.AdversarialInstantiation.PlainSideRows,
    `Tests.AdversarialInstantiation.PlainSidesCollect,
    `Tests.AdversarialInstantiation.ScalarPropRows,
    `Tests.AdversarialInstantiation.ScalarPropCollect,
    `Tests.AdversarialInstantiation.PropRunFullCollect,
    `Tests.AdversarialInstantiation.IndentOpenRows,
    `Tests.AdversarialInstantiation.IndentOpenCollect,
    `Tests.AdversarialInstantiation.PlainKeySharedRows,
    `Tests.AdversarialInstantiation.PlainKeySharedCollect,
    `Tests.AdversarialInstantiation.PlainCorrectedRows,
    `Tests.AdversarialInstantiation.PlainCorrectedCollect,
    `Tests.AdversarialInstantiation.StepsPrefix,
    `Tests.AdversarialInstantiation.StepsPrefixRows,
    `Tests.AdversarialInstantiation.StepsPrefixCollect,
    `Tests.AdversarialInstantiation.OwedSideRows,
    `Tests.AdversarialInstantiation.OwedSideCollect,
    `Tests.AdversarialInstantiation.KeyReplayRows,
    `Tests.AdversarialInstantiation.KeyReplay,
    `Tests.AdversarialInstantiation.KeyLine,
    `Tests.AdversarialInstantiation.KeyReplayCollect,
    `Tests.AdversarialInstantiation.MirrorTieRows,
    `Tests.AdversarialInstantiation.MirrorTieCollect,
    `Tests.AdversarialInstantiation.LoopFactCollect,
    `Tests.AdversarialInstantiation.PlainArmCollect,
    `Tests.AdversarialInstantiation.PlainPieceRows,
    `Tests.AdversarialInstantiation.PlainHeadRows,
    `Tests.AdversarialInstantiation.PlainPieceCollect,
    `Tests.AdversarialInstantiation.PlainHeadAtCollect,
    `Tests.AdversarialInstantiation.PlainHeadRepairCollect,
    `Tests.AdversarialInstantiation.ShapeLeafRows,
    `Tests.AdversarialInstantiation.ShapeFuelRows,
    `Tests.AdversarialInstantiation.OwedStartPriceCollect,
    `Tests.AdversarialInstantiation.StartBehindRowsCollect,
    `Tests.AdversarialInstantiation.StartBehindScanRowsCollect,
    `Tests.AdversarialInstantiation.RunFullMirrorCollect,
    `Tests.AdversarialInstantiation.AliasRows,
    `Tests.AdversarialInstantiation.ValStartInputs,
    `Tests.AdversarialInstantiation.ValStartRowsCollect,
    `Tests.AdversarialInstantiation.StartBehindColonRowsCollect,
    `Tests.AdversarialInstantiation.UnsavedReadsCollect,
    `Tests.AdversarialInstantiation.AliasRowsCollect,
    `Tests.AdversarialInstantiation.StartBehindLineRowsCollect,
    `Tests.AdversarialInstantiation.StartCursorRowsCollect,
    `Tests.AdversarialInstantiation.StartBehindGapRowsCollect,
    `Tests.AdversarialInstantiation.StartBehindHashRowsCollect,
    `Tests.AdversarialInstantiation.StartBehindPlainRowsCollect,
    `Tests.AdversarialInstantiation.StartBehindAllRowsCollect,
    `Tests.AdversarialInstantiation.PhaseRows,
    `Tests.AdversarialInstantiation.PhaseRowsCollect,
    `Tests.AdversarialInstantiation.PlainFlipInputs,
    `Tests.AdversarialInstantiation.PlainFlipCollect,
    `Tests.AdversarialInstantiation.PhaseStepRows,
    `Tests.AdversarialInstantiation.PhaseStepRowsCollect,
    `Tests.AdversarialInstantiation.PhaseAppendRows,
    `Tests.AdversarialInstantiation.PhaseAppendRowsCollect,
    `Tests.AdversarialInstantiation.PhaseFinalRows,
    `Tests.AdversarialInstantiation.PhaseFinalRowsCollect,
    `Tests.AdversarialInstantiation.PhaseEndRows,
    `Tests.AdversarialInstantiation.PhaseEndRowsCollect,
    `Tests.AdversarialInstantiation.OpensFrameRows,
    `Tests.AdversarialInstantiation.OpensFrameRowsCollect,
    `Tests.AdversarialInstantiation.PhaseDanglingRows,
    `Tests.AdversarialInstantiation.PhaseDanglingRowsCollect,
    `Tests.AdversarialInstantiation.PhaseKeySetRows,
    `Tests.AdversarialInstantiation.PhaseKeySetRowsCollect,
    `Tests.AdversarialInstantiation.PhaseOuterRows,
    `Tests.AdversarialInstantiation.PhaseOuterRowsCollect,
    `Tests.AdversarialInstantiation.PhasePairRows,
    `Tests.AdversarialInstantiation.PhasePairRowsCollect,
    `Tests.AdversarialInstantiation.PhaseSpineRows,
    `Tests.AdversarialInstantiation.PhaseSpineRowsCollect,
    `Tests.AdversarialInstantiation.Level0Rows,
    `Tests.AdversarialInstantiation.Level0RowsCollect,
    `Tests.AdversarialInstantiation.KeyInRows,
    `Tests.AdversarialInstantiation.KeyInRowsCollect,
    `Tests.AdversarialInstantiation.PhaseCalibRows,
    `Tests.AdversarialInstantiation.PhaseCalibRowsCollect,
    `Tests.AdversarialInstantiation.OpenStartRows,
    `Tests.AdversarialInstantiation.OpenStartRowsCollect]

-- A library of its own: the audit imports `Tests.Guards`, which no executable should link for it.
@[default_target]
lean_lib «Tests.PlainCorrectedAudit» where
  roots := #[`Tests.AdversarialInstantiation.PlainCorrectedTie,
    `Tests.AdversarialInstantiation.PlainCorrectedAudit]

-- A library of its own: the coverage list imports every sweep's rows and `Lean`, which no executable should link for it.
@[default_target]
lean_lib «Tests.StepsPrefixAudit» where
  roots := #[`Tests.AdversarialInstantiation.StepsPrefixAudit]

-- A library of its own: the ties import the guards' skeletons and the audit `Lean`, which no executable should link.
@[default_target]
lean_lib «Tests.OwedSideAudit» where
  roots := #[`Tests.AdversarialInstantiation.OwedSideTie, `Tests.AdversarialInstantiation.OwedSideAudit]

-- A library of its own: the audit imports `Tests.Guards` and `Lean`, which no executable should link for it.
@[default_target]
lean_lib «Tests.KeyReplayAudit» where
  roots := #[`Tests.AdversarialInstantiation.KeyReplayAudit]

-- A library of its own: the audit imports the guards' skeletons and `Lean`, which no executable should link.
@[default_target]
lean_lib «Tests.MirrorTieAudit» where
  roots := #[`Tests.AdversarialInstantiation.MirrorTieAudit]

-- A library of its own: the ties and the proofs import the guards' skeletons, which no executable should link.
@[default_target]
lean_lib «Tests.LoopFactAudit» where
  roots := #[`Tests.AdversarialInstantiation.LoopFactTie, `Tests.Guards.Proofs.PlainLoopFacts,
    `Tests.AdversarialInstantiation.LoopFactAudit]

-- A library of its own: the tie and the examples import the guards' skeletons, which no executable should link.
@[default_target]
lean_lib «Tests.PlainArmAudit» where
  roots := #[`Tests.AdversarialInstantiation.PlainArmAudit]

-- A library of its own: the ties and the statements import the guards' skeletons, which no executable should link.
@[default_target]
lean_lib «Tests.PlainPieceAudit» where
  roots := #[`Tests.AdversarialInstantiation.PlainPieceTie, `Tests.Guards.Proofs.PlainKeyPieces,
    `Tests.AdversarialInstantiation.PlainPieceAudit, `Tests.AdversarialInstantiation.PlainArmConclusions]

-- A library of its own: the statements import the guards' skeletons, which no executable should link.
@[default_target]
lean_lib «Tests.PlainHeadRepair» where
  roots := #[`Tests.AdversarialInstantiation.PlainHeadRepair, `Tests.AdversarialInstantiation.PlainLandingRows,
    `Tests.AdversarialInstantiation.IndClashRows, `Tests.AdversarialInstantiation.PlainLeafReprice,
    `Tests.AdversarialInstantiation.ValStartRows]

-- A library of its own: the readings import `Tests.Guards` and `Lean`, which no executable should link.
@[default_target]
lean_lib «Tests.PlainFlip» where
  roots := #[`Tests.AdversarialInstantiation.ValStartRoster, `Tests.AdversarialInstantiation.PlainFlipFeeders,
    `Tests.AdversarialInstantiation.PlainFlipRows]

-- A library of its own: it imports `ScanSweep`, whose root-level `main` keeps it out of the runner.
@[default_target]
lean_lib «Tests.CompactCopies» where
  roots := #[`Tests.AdversarialInstantiation.CompactCopies]

@[default_target]
lean_exe adversarialinstantiation where
  root := `Tests.AdversarialInstantiation.Runner

lean_lib «Tests.AdversarialGrammarTests» where
  roots := #[`Tests.AdversarialGrammarTests]

@[default_target]
lean_exe adversarialtests where
  root := `Tests.AdversarialGrammarTests.Runner

lean_lib «Tests.ExplicitKeyTests» where
  roots := #[`Tests.ExplicitKeyTests]

@[default_target]
lean_exe explicitkeytests where
  root := `Tests.ExplicitKeyTests.Runner

lean_lib «Tests.FlowTests» where
  roots := #[`Tests.FlowTests]

@[default_target]
lean_exe flowtests where
  root := `Tests.FlowTests.Runner

lean_lib «Tests.ValidationTests» where
  roots := #[`Tests.ValidationTests]

@[default_target]
lean_exe validationtests where
  root := `Tests.ValidationTests.Runner

lean_lib «Tests.LimitTests» where
  roots := #[`Tests.LimitTests]

lean_exe limittests where
  root := `Tests.LimitTests.Runner

@[default_target]
lean_exe flowregressioncheck where
  root := `Tests.FlowRegressionCheck

@[default_target]
lean_exe errorstagediag where
  root := `Tests.ErrorStageDiag

@[default_target]
lean_exe scalarstagediag where
  root := `Tests.ScalarStageDiag

lean_lib «Tests.DumpRoundTrip» where
  roots := #[`Tests.DumpRoundTrip]

@[default_target]
lean_exe dumproundtrip where
  root := `Tests.DumpRoundTrip.Runner

lean_lib «Tests.RawParseTests» where
  roots := #[`Tests.RawParseTests]

@[default_target]
lean_exe rawparsetests where
  root := `Tests.RawParseTests.Runner

lean_lib «Tests.SpecExamples» where
  roots := #[`Tests.SpecExamples]

@[default_target]
lean_exe specexamples where
  root := `Tests.SpecExamples.Runner

lean_exe extractSpecExamples where
  root := `ExtractSpecExamples
  srcDir := "tools"

lean_exe «collect-stats» where
  root := `CollectStats
  srcDir := "tools"
  supportInterpreter := true  -- imported compiler extensions and native axiom replay

lean_lib «Tests.SchemaDump» where
  roots := #[`Tests.SchemaDump]

@[default_target]
lean_exe schemadump where
  root := `Tests.SchemaDump.Runner

-- A `module` consumer of the library that derives `FromYaml`/`ToYaml` on
-- private-named types through a plain `public import L4YAML`.
lean_lib «Tests.DerivingConsumer» where
  roots := #[`Tests.DerivingConsumer]

@[default_target]
lean_exe derivingconsumer where
  root := `Tests.DerivingConsumer.Runner

lean_lib «Tests.ScannerTests» where
  roots := #[`Tests.ScannerTests]

@[default_target]
lean_exe scannertests where
  root := `Tests.ScannerTests.Runner

lean_lib «Tests.ScannerSpecExamples» where
  roots := #[`Tests.ScannerSpecExamples]

@[default_target]
lean_exe scannerspecexamples where
  root := `Tests.ScannerSpecExamples.Runner

lean_lib «Tests.ProductionCoverage» where
  roots := #[`Tests.ProductionCoverage]

@[default_target]
lean_exe productioncoverage where
  root := `Tests.ProductionCoverage.Runner

-- Rule 9 (Blueprint/06-discipline.md): scripts are Lean.  `Scripts` holds the
-- pure halves (parsers, checks, with their `#guard` rows); each `lean_exe
-- scripts-*` is one `Scripts/Main/*.lean` driver that scripts/*.sh wraps.
-- Plan and ledger: Blueprint/09-scripts-in-lean.md, scripts/scripts-ledger.txt.
@[default_target]
lean_lib Scripts where
  requiresModuleSystem := true

-- Phase 0: the ledger gate behind `lake run check-scripts-lean`.
@[default_target]
lean_exe «scripts-check-ledger» where
  root := `Scripts.Main.CheckScriptsLedger

-- Phase 2.1: flip_census.py and repin.py.
@[default_target]
lean_exe «scripts-flip-census» where
  root := `Scripts.Main.FlipCensus

@[default_target]
lean_exe «scripts-repin» where
  root := `Scripts.Main.Repin

-- Phase 3.1: the shared flip library behind the flip_*.py scripts.
@[default_target]
lean_exe «scripts-flip» where
  root := `Scripts.Main.Flip

-- Phase 1: the class-G gates (`lake run check-…`).
@[default_target]
lean_exe «scripts-theorem-keyword» where
  root := `Scripts.Main.TheoremKeyword

@[default_target]
lean_exe «scripts-check-import-closure» where
  root := `Scripts.Main.CheckImportClosure
  supportInterpreter := true

@[default_target]
lean_exe «scripts-check-build-closure» where
  root := `Scripts.Main.CheckBuildClosure
  supportInterpreter := true

@[default_target]
lean_exe «scripts-check-reflection-index» where
  root := `Scripts.Main.CheckReflectionIndex

@[default_target]
lean_exe «scripts-check-closure-log» where
  root := `Scripts.Main.CheckClosureLog

-- Phase 1 (rows 5–6): the two remaining class-G gates.
@[default_target]
lean_exe «scripts-check-serialization-proofs» where
  root := `Scripts.Main.CheckSerializationProofs

@[default_target]
lean_exe «scripts-gate-vocab» where
  root := `Scripts.Main.GateVocab

@[default_target]
lean_exe «scripts-capstone-path» where
  root := `Scripts.Main.CapstonePath
  supportInterpreter := true

lean_exe «scripts-dead-census» where
  root := `Scripts.Main.DeadCensus
  supportInterpreter := true

-- Item 883: the runner behind `lake run run-all-tests`.
@[default_target]
lean_exe «scripts-run-all-tests» where
  root := `Scripts.Main.RunAllTests

@[default_target]
lean_exe «scripts-docs-nav» where
  root := `Scripts.Main.DocsNav

-- Item 514: the census dashboard — every directed pin's reading, goal, distance and what moves it.
@[default_target]
lean_exe «scripts-census-dashboard» where
  root := `Scripts.Main.CensusDashboard

@[default_target]
lean_exe «scripts-pack-census» where
  root := `Scripts.Main.PackCensus

@[default_target]
lean_exe «scripts-drop-sweep» where
  root := `Scripts.Main.DropSweep

@[default_target]
lean_exe «scripts-ledger-diff» where
  root := `Scripts.Main.LedgerDiff

@[default_target]
lean_exe «scripts-gen-traceof» where
  root := `Scripts.Main.GenTraceOf
  supportInterpreter := true   -- it imports Surface/Node.lean's header to parse the block

@[default_target]
lean_exe «scripts-punt-price» where
  root := `Scripts.Main.PuntPrice

-- Phase 3.3: the six `*_price.py` of items 205–210 as `lake run price -- SCRIPT [MODE…]`.
@[default_target]
lean_exe «scripts-price» where
  root := `Scripts.Main.Price

@[default_target]
lean_exe «scripts-beta5» where
  root := `Scripts.Main.Beta5

@[default_target]
lean_exe «scripts-matrix-score» where
  root := `Scripts.Main.MatrixScore

@[default_target]
lean_exe «scripts-check-hygiene» where
  root := `Scripts.Main.CheckHygiene

@[default_target]
lean_exe «scripts-release-asset» where
  root := `Scripts.Main.ReleaseAsset

-- The doc's `graphs/*.svg` image references resolve in the tree (`lake run check-doc-graphs`).
@[default_target]
lean_exe «scripts-check-doc-graphs» where
  root := `Scripts.Main.CheckDocGraphs

-- Phase 4 (row 4): the publishing row — the HTML rewriting of svg-objects.py and
-- html-to-pdf.py; WeasyPrint stays an external CLI (Q3).
@[default_target]
lean_exe «scripts-html-pdf» where
  root := `Scripts.Main.HtmlPdf

-- Phase 3.3 (last rows): the StreamAccum restate trio of items 226–228.
@[default_target]
lean_exe «scripts-restate» where
  root := `Scripts.Main.Restate

-- Rule 9's last row: the @[yaml_spec] annotations against yaml-spec-1.2.yaml.
@[default_target]
lean_exe «scripts-verify-spec-annotations» where
  root := `Scripts.Main.VerifySpecAnnotations


/-! Phase 4.5 (Rule 9, Q7): portable entry points — `lake run <name>` replaces the
bash wrappers that only run a `lean_exe`; same on Linux, macOS and Windows. -/

/-- A gate behind `lake run <name> [-- ARGS]`: `lake build <exe> <prereqs>` in this package
(`pkg`, the directory `suite/`), then run its `.lake/build/bin/<exe>` with `-C <repo root>`
(unless the caller passes `-C`/`--root`), `fixed` first, then ARGS; the exit status is the
exe's (2 when the build fails).  `lake run name -- ARGS` forwards the `--`, dropped here.
The working directory stays the caller's, so a relative ARG is the caller's. -/
def runGateExe (pkg : System.FilePath) (exe : String) (fixed : Array String)
    (args : List String) (prereqs : Array String := #[])
    (env : Array (String × Option String) := #[]) : IO UInt32 := do
  let pkg ← IO.FS.realPath pkg
  let repo := (pkg.parent.getD pkg).toString
  let build ← IO.Process.output { cmd := "lake", args := #["build", exe] ++ prereqs, cwd := some pkg }
  if build.exitCode != 0 then
    IO.eprintln build.stdout; IO.eprintln build.stderr
    IO.eprintln s!"lake run: lake build {exe} {" ".intercalate prereqs.toList} failed"
    return 2
  let args := if args.headD "" == "--" then args.drop 1 else args
  let hasRoot := args.any fun a => a == "-C" || a == "--root"
  let argv := (if hasRoot then #[] else #["-C", repo]) ++ fixed ++ args.toArray
  let child ← IO.Process.spawn { cmd := (pkg / ".lake" / "build" / "bin" / exe).toString, args := argv, env }
  child.wait

/-- The Rule 9 ledger gate: `lake run check-scripts-lean [-- ARGS]`
(`scripts/check-scripts-lean.sh` before 4.5). -/
script «check-scripts-lean» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-check-ledger" #[] args

/-- Rule 7: `theorem` only on `scripts/capstones.txt` entries
(`scripts/check-theorem-keyword.sh` before phase 1). -/
script «check-theorem-keyword» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-theorem-keyword" #["--check", "L4YAML"] args

/-- No orphan `L4YAML/**` module, every `Tests/Reflections/*` indexed
(`scripts/check-import-closure.sh` before phase 1).  Reads `.olean` headers,
so the default-target roots are built first (a no-op when up to date). -/
script «check-import-closure» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-check-import-closure" #[] args
    #["L4YAML", "l4yaml-event", "l4yaml-json", "l4yaml-event-ix", "l4yaml-json-ix"]

/-- Every tracked `.lean` file is built by a default target, allow-listed against
a non-default target, or on the shrink-only known-unbuilt list; every root of
every `lean_lib` is reached (item 882).  The targets are read off the workspace
here; the imports off the `.olean` headers of a full `lake build`, run first. -/
script «check-build-closure» (args) do
  let ws ← getWorkspace
  let pkg := ws.root
  -- both packages' targets: this one (the suite) and the library's (`L4YAML`, the repository root)
  let pkgs := #[pkg] ++ ws.packages.filter fun p => p.baseName == `L4YAML
  let spec (gs : Array Glob) := ",".intercalate <| gs.toList.map fun
    | .one n => s!"one:{n}"
    | .submodules n => s!"tree:{n}"
    | .andSubmodules n => s!"one:{n},tree:{n}"
  let libs := pkgs.flatMap fun p => p.leanLibs.map fun l =>
    s!"lib|{if p.defaultTargets.contains l.name then 1 else 0}|{l.name.toString (escape := false)}|{l.config.srcDir}|{spec l.config.globs}"
  let exes := pkgs.flatMap fun p => p.leanExes.map fun e =>
    s!"exe|{if p.defaultTargets.contains e.name then 1 else 0}|{e.name.toString (escape := false)}|{e.config.srcDir}|one:{e.config.root}"
  let decls := (libs ++ exes).flatMap fun d => #["--decl", d]
  let exe := "scripts-check-build-closure"
  for p in pkgs do
    let pre ← IO.Process.output { cmd := "lake", args := #["build"], cwd := some p.dir }
    if pre.exitCode != 0 then
      IO.eprintln pre.stdout; IO.eprintln pre.stderr
      IO.eprintln s!"lake run: lake build failed in {p.dir}"; return 2
  let ts ← IO.Process.output { cmd := (pkg.dir / ".lake" / "build" / "bin" / exe).toString, args := #["--targets"] }
  runGateExe pkg.dir exe decls args ((ts.stdout.splitOn "\n").filter (· != "")).toArray

/-- The Reflections index's narrative half matches its bullets
(`scripts/check-reflection-index.sh` before phase 1). -/
script «check-reflection-index» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-check-reflection-index" #[] args

/-- Every `graphs/<path>.svg` the Verso doc embeds exists under `doc/Doc/L4YAML/graphs/`
(`--strict` also requires the CI-rendered import graph). -/
script «check-doc-graphs» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-check-doc-graphs" #[] args

/-- DOCS.md closure-log items ascend, dated, gaps declared
(`scripts/check-closure-log.sh` before phase 1). -/
script «check-closure-log» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-check-closure-log" #[] args

/-- Serialization proof hygiene: kernel axiom profiles of every `#print axioms`
site under `L4YAML/Proofs/Serialization`, sorry negative control, exact headline
sets (`scripts/check-serialization-proofs.sh` + `check-serialization-axioms.py`
before phase 1).  The exe runs `lake build` / `lake env lean` itself. -/
script «check-serialization-proofs» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-check-serialization-proofs" #[] args

/-- Every gate / refutation name the prose cites resolves in the environment
(`python3 scripts/gate_vocab.py` before phase 1); the exe reads `.olean`
headers through `LEAN_PATH`, which this script sets from the workspace. -/
-- `lake run docs-nav -- <cmd> [options]`: navigate DOCS.md (toc, items, item N, next,
-- remaining, steps, grep REGEX, section PREFIX) without paging it.
script «docs-nav» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-docs-nav" #[] args

/-- `lake run census-dashboard [-- --check | --md FILE | --html FILE | --flat | --diff REF]`: every directed census
    (a pinned count driven to zero or up to a bound) with its current reading off the `Tests/Guards/Proofs`
    pin literals, its goal, the distance left and what moves it, grouped by census; then the pinned
    readings with no target (item 514).  `--html` writes the page CI publishes (item 536).
    Reads source text only — no build of the library needed. -/
script «census-dashboard» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-census-dashboard" #[] args

-- `lake run pack-census -- flip|residue|classes [options]`: the PACK flip census (edits
-- StreamAccum.lean in place, restores it; never beside another lake build) and the residue's classes.
script «pack-census» (args) do
  -- `births` reads StreamAccum.olean's declaration ranges, so the module is built first (as the
  -- gate does); `flip`/`residue` edit the source in place and must NOT be built beside.
  let prereqs := if args.contains "births" then #["L4YAML.Proofs.Production.StreamAccum"] else #[]
  runGateExe (← getWorkspace).root.dir "scripts-pack-census" #[] args prereqs

/-- `lake run drop-sweep [-- -q]`: the WIDE `scannerDrop` dependents sweep (item 238). -/
script «drop-sweep» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-drop-sweep" #[] args

/-- `lake run ledger-diff -- OLD NEW | --latest [--out FILE]`: diff two parse_iff_grammar
    ledger snapshots. -/
script «ledger-diff» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-ledger-diff" #[] args

/-- `lake run gen-traceof [-- -o FILE | --check | --report]`: regenerate TraceOf/Node.lean from
    Surface/Node.lean's mutual block (read off the syntax tree; needs its imports built). -/
script «gen-traceof» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-gen-traceof" #[] args
    (prereqs := #["L4YAML.Surface.Node"])

/-- `lake run punt-price -- all|<reason>|split|phantom|reaches`: the price of `KeyPackPunt`'s
    reasons off `lake env lean`'s error locations (item 211). Never beside a `lake build`. -/
script «punt-price» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-punt-price" #[] args

/-- `lake run price -- park-top|vslot-top|mv-slot-top|open-map|park-nic0|landing-nic0 [MODE…]`:
    the six `*_price.py` of items 205–210 (a probe patched into `StreamAccum.lean`,
    `lake env lean`, the errors anchored on applications). Never beside a `lake build`. -/
script «price» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-price" #[] args

/-- Rule 9 phase 3.3 (last rows): `lake run restate -- decline-all-optional | pay-chain-optional
| narrow-conclusion MODULE NAME… [--all] [--deep]` — the StreamAccum restate trio of items
226–228 (`decline_all_optional.py`, `pay_chain_optional.py`, `narrow_conclusion.py`): a
source transform behind a backup copy, `lake build` as the price, the bytes restored and the
module rebuilt. Never beside a `lake build`. -/
script «restate» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-restate" #[] args

/-- Rule 9's last row: `lake run verify-spec-annotations [-- --spec-file PATH | --spec-url URL]
[--lean-root DIR] [--no-build]` checks every `@[yaml_spec "section" NNN "name"]` reference the
build registered (the `yamlSpecExt` entries of the `.olean`s, after a `lake build`; not the
source text) against yaml/yaml-grammar's `yaml-spec-1.2.yaml` (fetched by `curl` from the
pinned upstream commit unless a local file is given; the file is not vendored — the upstream
repository carries no licence); was `scripts/verify_yaml_spec_annotations.py`. PATH and DIR
are the caller's (relative to the working directory). Exit 1 on a name mismatch or an unknown rule. -/
script «verify-spec-annotations» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-verify-spec-annotations" #[] args

/-- Rule 9 phase 4 row 1: `lake run cross-lang-compare -- DIR` runs suiterunner's
four backends under the five presets and writes `DIR/cross-lang-results.json`
(was `scripts/cross-lang-compare.py`); `lake run test-reports -- DIR` renders
`cross-lang-comparison.html` and `python-ffi-tests.html` from that JSON and the
pytest JUnit files (was `scripts/generate-test-reports.py`). -/
script «cross-lang-compare» (args) do
  runGateExe (← getWorkspace).root.dir "suiterunner" #["--compare"] args

script «test-reports» (args) do
  runGateExe (← getWorkspace).root.dir "suiterunner" #["--reports"] args

/-- Rule 9 phase 4 row 2: `lake run matrix-score -- --data DIR [--l4yaml-event CMD --l4yaml-json CMD
--axis both --out FILE …]` scores every processor over the yaml-test-suite data form the way
matrix.yaml.info does (was `scripts/matrix_score.py`); builds the two L4YAML testers first. -/
script «matrix-score» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-matrix-score" #[] args
    (prereqs := #["l4yaml-event", "l4yaml-json"])

/-- Rule 9 phase 4 row 3: `lake run check-hygiene -- [STATS]` — zero theorems with a sorry,
zero unvalidated nonstandard axioms in the compiled environment, with separate raw
and replay-validated counts, read off `collect-stats`'s `stats.json`
(was the `python3 - <<'EOF'` heredoc in CI and `generate-all.sh`). -/
script «check-hygiene» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-check-hygiene" #[] args

/-- Rule 9 phase 4 row 4 (Q3, the CLI route): `lake run svg-objects -- DIR` rewrites the
multi-page site's `<img src="*.svg">` as `<object>` in place (was `scripts/svg-objects.py`);
`lake run html-to-pdf -- HTML_INPUT OUTPUT_PDF` merges the page(s) into one PDF-ready
document beside the source and renders it with the `weasyprint` CLI (`$WEASYPRINT`, else
on PATH; was `scripts/html-to-pdf.py`); `lake run html-merge -- HTML_INPUT OUT.html` is
the merge alone, for a shell that drives weasyprint itself. -/
script «svg-objects» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-html-pdf" #["svg-objects"] args

script «html-merge» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-html-pdf" #["merge"] args

script «html-to-pdf» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-html-pdf" #["pdf"] args

/-- `lake run flip-beta5 -- [--max-rounds N] [--log-dir DIR] [--probe LEAN]`: β.5's edit driven
    to a sorry-fixpoint over `lake build`, FIXLINE / FIX-PIN (item 263).  Up to 25 full
    builds; never beside a `lake build`. -/
script «flip-beta5» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-beta5" #["fixpoint"] args

/-- `lake run beta5-arms -- [--end control|arms]... [--log-dir DIR]`: β.5's edit alone and with
    the dead arms deleted, `lake build L4YAML` each, ARMLINE / ARM-PIN (item 264). -/
script «beta5-arms» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-beta5" #["arms"] args

/-- `lake run beta5-map -- LOG`: the declarations enclosing a build log's error locations
    (item 230's mapper). -/
script «beta5-map» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-beta5" #["map"] args

script «check-gate-vocab» (args) do
  let ws ← getWorkspace
  runGateExe ws.root.dir "scripts-gate-vocab" #[] args #[] ws.augmentedEnvVars

/-- `lake run capstone-path [-- --check]`: the `∨ True` audit's positions ON / OFF the capstone's
    path (item 439; pin: `Tests/Guards/Proofs/CapstonePathAudit.lean`); loads the built
    `DocumentProduction` environment, so the library is built first. -/
script «capstone-path» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-capstone-path" #[] args
    #["L4YAML.Proofs.Production.DocumentProduction"]

/-- `lake run dead-census [-- --check | --write]`: the dead-declaration census (items 476 / 477) —
    every user-named library declaration no `@[capstone]` / `@[export]` / Rule 2 root reaches, in
    four classes; pins: `Tests/Guards/Proofs/DeadDeclarationCensus.lean` (summary) and
    `DeadDeclarationRoster.lean` (class (B) as a set).  Loads the built environment of the library
    and the three Rule 2 modules, so those are built first. -/
script «dead-census» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-dead-census" #[] args
    #["L4YAML", "Tests.Guards", "Tests.AdversarialInstantiation", "Tests.Reflections"]

/-- `lake run check-pack-births`: the pack producers' `PackAlt` writes (item 431, the pack lane's
    recorded residue) against `expectedPackBirths`; reads `StreamAccum.olean`'s declaration ranges,
    so the library must be built first. -/
script «check-pack-births» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-pack-census" #["births"] args
    #["L4YAML.Proofs.Production.StreamAccum"]

/-- Every test exe, output captured under OUT (default `docs`), failures
collected: `lake run run-all-tests [-- OUT]` (`scripts/run-all-tests.sh`
before 4.5; a Lake script until item 883).  `-- --probe` runs only the
runner's own instance.  Exit 1 when any suite or the suiterunner HTML report
failed. -/
script «run-all-tests» (args) do
  runGateExe (← getWorkspace).root.dir "scripts-run-all-tests" #[] args
