# Attribution and provenance

Samir Kahvedzic directed this investigation and requested formal verification. OpenAI Codex generated the mathematical arguments, Lean code, numerical checks and exposition, and assisted with the literature search. Additional AI agents checked the argument and contributed to the formalization. Lean checked the formal theorems. The rate estimates for standardized moments in [HigherMoments.md](HigherMoments.md) and the numerical comparisons require separate assessment. No independent human peer review or determination of priority is claimed.

## Earlier work and adapted material

The definitions `fDelta` and `gameValue` in [Recurrence.lean](RedCard/Recurrence.lean) and the corresponding section of [SheppUrn.lean](SheppUrn.lean) are adapted from [Trlstanc's statement](https://github.com/lefttosolve2/open-math-agents/blob/e0b572dabedf10de5b8c97883cd236195ff56bca/statements/mse-1463216.lean) in [PR 112119](https://github.com/lefttosolve2/open-math-agents/pull/112119). Changes include the namespace, imports, documentation, formatting and implicit coercions. The equivalence proof and quantitative theorems are provided here. The adapted definitions carry the upstream [Apache 2.0 license](third_party/left-to-solve/LICENSE) and [notice](third_party/left-to-solve/NOTICE). No license for other original material is selected in this release.

The public [Lean proof by bufoproover](https://github.com/lefttosolve2/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/mse-1463216.lean) already contains the leading large-deck result for fixed imbalance. The earlier theorem was checked separately. For specific overlaps and limits of the literature search, see the [expected-value review](ORIGINALITY.md) and [variance review](Variance-review.md).

The questions about standardized moments and variance come from [Richard Voepel, Problems 3.1 and 3.2](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf#page=4). The card game also appears in [Tad's question on Mathematics Stack Exchange](https://math.stackexchange.com/questions/1463216/asymptotic-value-of-card-drawing-game). This repository is an independent research project.
