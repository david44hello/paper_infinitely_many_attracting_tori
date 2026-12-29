# What to Read

This guide describes the Lean 4 formalization of *Novaes and Pereira's (2025) Torus Version of Hilbert's 16th Problem Has No Finite Bound: One 3D Polynomial Vector Field Has Infinitely Many Attracting Tori* (version 1).

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File Overview

### Core Definitions and Statements
- `AttractingTori/Defs/Basic.lean`: Core definitions built on Mathlib (`PolyVectorField`, `unitSphere`, `TangentToSphere`, `NowhereZeroOn`, `ambientTangent`, `quotNorm`, `EmbeddedTorus`, `IsInvariantSet`, `LocalFlowAlong`, `IsAbsJNormallyAttracting`, `IsAbsJNormallyHyperbolic`, `IsLocallyMaximal`, `IsDiophantine`, `SmoothlyConjToDiophantineFlow`, `IsNestedConvergingToriSeq`, `maxNHIToriCount`).
- `AttractingTori/Defs/Witness.lean`: Consistency lemmas for `quotNorm` and `EmbeddedTorus.tangentSpace`, and the concrete Diophantine frequency witness `isDiophantine_one_sqrt_two`.
- `AttractingTori/Paper/Statements.lean`: Top-level declarations of Theorem 1.1(a), Theorem 1.1(b), Theorem 1.1(c), and Corollary 1.2.
- `AttractingTori.lean`: Root library entry point importing `Basic`, `Witness`, and `Statements`.

### Proof Modules (`AttractingTori/Proofs/`)
- **ODE flows and coordinate transfers:** `ODEFlows.lean`, `FlowTransfer.lean`, `StereoTransfer.lean`, `Poly3D.lean`, `HopfPoly.lean`, `HigherDimLift.lean`, `Corollary12.lean`.
- **Series limits and order-6 resonant averaging:** `SeriesLimits.lean`, `SeriesLimits6a.lean`, `AveragingCore.lean`, `AveragingReturn.lean`, `Order6Averaging.lean`, `AveragingMain.lean`, `AveragingDefect.lean`, `AveragingRegularity.lean`, `SystemInstantiations.lean`, `AveragingBridge.lean`.
- **Small-shear graph transform and `C^∞` upgrade:** `GraphTransform.lean`, `GraphTransformCinfty.lean`, `GraphTransformUpgrade.lean`.
- **Circle KAM conjugacy and Diophantine parameter selection:** `CircleKAM.lean`, `CircleKAM2.lean`, `ParameterTuning.lean`.
- **Collar suspension and final assembly:** `CollarGeometry.lean`, `SuspensionCore.lean`, `ReturnODE.lean`, `CollarSuspension.lean`, `BandFlow.lean`, `BandAssembly.lean`, `MainAssembly.lean`.

### Verification Files
- `RegistryChallenge.lean`: Self-contained challenge definitions and the four theorem signatures with open proofs for independent declaration comparison.
- `RegistrySolution.lean`: Solution entry point importing `AttractingTori.Paper.Statements`.
- `comparator.json`: Comparator configuration checking all four theorems against Lean's three standard axioms.
- `PrintAxioms.lean`: Prints the types and axiom dependencies of all four theorems.
- `CLAIM_MAP.tsv`: Tab-separated table mapping paper labels to Lean declarations.
- `scripts/check.sh`: Reproducible build, axiom, and source hygiene script.

## External Inputs vs. Proved Steps

- **External inputs / custom axioms:** None. All four numbered results are proved in `AttractingTori/` and `RegistrySolution.lean` with no `sorry` (only `RegistryChallenge.lean` contains four open challenge stubs for `lake comparator`) and depend exclusively on Lean's three standard axioms.
- **Scope boundary:** `AttractingTori/Paper/Statements.lean` formalizes the exact existential statements of Theorem 1.1(a)–(c) and Corollary 1.2. The unnumbered full-measure smooth-tori conclusion in the abstract and Section 1 (and the fixed-`j` statement for every parameter in the interval) are not separately exported as top-level theorems; internally, `AttractingTori/Proofs/CircleKAM2.lean` proves eventual simultaneous Diophantine control for almost every parameter `c` and extracts one witness via `exists_good_param_pair` (using supporting estimates from `AttractingTori/Proofs/ParameterTuning.lean`).

## Independent Checkers

In addition to Lean 4's kernel (`lake build`), this formalization is checked with:
- `lake comparator` (verifying that the proved theorems match the challenge declarations in `RegistryChallenge.lean`), and
- `nanoda` (an independent Lean 4 kernel implementation verifying each exported theorem).
