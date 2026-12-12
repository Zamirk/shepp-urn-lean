# Winnings in Shepp’s urn

[![Lean verification](https://github.com/Zamirk/shepp-urn-lean/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/Zamirk/shepp-urn-lean/actions/workflows/verify.yml)

**Samir Kahvedzic · 12 December 2026**

[Research note (PDF)](Winnings-in-Shepps-urn.pdf) · [Single-file Lean proof](SheppUrn.lean) · [Kernel replay](verification/kernel-replay.txt) · [Attribution](ATTRIBUTION.md)

A player draws from a uniformly shuffled deck. A red card pays one dollar and a black card costs one dollar. The player can stop at any point, maximizes expected profit, and stops on ties.

## Read the three results

Each guide has a graph, a worked example and links to the Lean proof.

| Guide | What happens as the deck grows? | Lean |
|---|---|---|
| [01 · One extra red card](01-extra-red-card/README.md) | The extra card adds about **70.55 cents** to expected winnings. The first correction explains what changes in a finite deck. | [Value and correction](RedCard/Main.lean) |
| [02 · Variance of the winnings](02-variance/README.md) | With equal counts, the variance divided by the number of pairs tends to about **0.14303936 dollars squared**. | [Voepel 3.2](RedCard/Voepel.lean) |
| [03 · Higher moments](03-higher-moments/README.md) | Every fixed standardized moment converges for each fixed ratio with both colours present and at least as many red cards as black. | [Voepel 3.1](RedCard/HigherMoments.lean) |

Two [corollaries](RedCard/Consequences.lean) sharpen the picture. With equal counts, the limiting skewness lies between **0.0369 and 0.0371**. With a fixed ratio of more reds to blacks, the variance tends to a **finite positive constant**.

**How much is the option to stop worth?** With three reds per black card, the extra gain above playing to the end is always below **50 cents**. Its limit is about **39.62 cents**. The [Lean proof](RedCard/Premium.lean) checks the finite bound. A [separate calculation](Prior-predictions.md#a-separate-numerical-enclosure) gives the decimal limit.

[Whelan and Bhaduri (2009), p. 24](https://www.cmegroup.com/content/dam/cmegroup/education/files/the-value-of-liquidity-and-option-timing-from-a-simple-game.pdf#page=10) already predicted the balanced moments and the variance coefficient. The [comparison](Prior-predictions.md) explains the overlap and why the same approximation cannot give the exact premium at every fixed ratio.

OpenAI Codex generated the arguments, Lean proofs, checks and exposition under Samir Kahvedzic’s direction. No claim of priority or independent human peer review is made. [Prior work on the card game](ORIGINALITY.md) includes an earlier Lean proof of the leading asymptotic.

![The variance per pair and the value of one extra red card approach their respective limits as the deck grows.](figures/convergence.svg)

At **1,450 pairs**, the extra red card is worth **71.20 cents**, rounded. The variance per pair is **0.143452**. Each point comes from a finite deck evaluated by exact counting. The dashed lines show the limiting values. [Download the data](figures/decks.csv)

<details>
<summary><strong>Mathematical statements and proof outlines</strong></summary>

## Standardized moments

[Voepel’s Problem 3.1](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf#page=4) asks about a deck with $k_1m$ negative cards and $k_2m$ positive cards, for fixed integers $1\le k_1\le k_2$. Standardizing subtracts the mean and divides by the standard deviation. For example, the third moment after this change is skewness. The fourth is ordinary kurtosis.

The theorem [voepel_3_1](RedCard/HigherMoments.lean) gives convergence at every fixed order. The proof identifies the limits in two ways.

- **Equal counts.** Two recurrences give the raw moments of the winnings scaled by the square root of the deck size. [MomentLimit.lean](RedCard/MomentLimit.lean) proves their convergence. The strictly positive limiting skewness differs from the Gaussian value of zero.
- **More reds.** Subtract the guaranteed profit from playing to the end. The moments of the remaining profit converge to limits computed from finite binomial mixtures. [CutComparison.lean](RedCard/CutComparison.lean) bounds the truncation error and [PositiveVariance.lean](RedCard/PositiveVariance.lean) proves that the limiting variance is positive.

The [detailed argument](HigherMoments.md) also proposes rates of convergence for standardized moments. Those stronger estimates and the numerical table are outside the Lean theorem.

## Variance under optimal play

Let $a$ be the unique root in $(0,1)$ of $(1-a^2)\Phi(a)=a\phi(a)$, where $\Phi$ and $\phi$ are the standard normal distribution function and density. Write $\lambda=1-a^2$ and $c=\lambda\sqrt{\pi}$.

[Voepel’s Problem 3.2](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf#page=4) asks for the asymptotic variance of the payout $X_m$ from $m$ red and $m$ black cards under the rule in equation (2.3). The [formal theorem](RedCard/Voepel.lean) proves

$$
\operatorname{Var}(X_m)=(2a^2\lambda-\pi\lambda^2)m+O(m^{3/4}).
$$

The variance divided by $m$ tends to a constant strictly between **0.143038 and 0.143040**. The error bound holds with a single existential constant for every $m\ge 1$. The numerical estimate 0.143039359285 comes from a separate calculation.

1. [Voepel.lean](RedCard/Voepel.lean) encodes the payout using the two possible draws and proves equivalence to the remaining-card formulation for every test function.
2. [Stopped.lean](RedCard/Stopped.lean) proves two exact expectation identities by finite induction.
3. [VarianceGap.lean](RedCard/VarianceGap.lean) and [VarianceAlgebra.lean](RedCard/VarianceAlgebra.lean) control the squared payout at a stopping state.
4. [Variance.lean](RedCard/Variance.lean) and [VarianceEstimate.lean](RedCard/VarianceEstimate.lean) prove the error bound, limit and numerical enclosure.

## The value of an extra card

Write $f(r,b)$ for the optimal expected profit. For some $\varepsilon>0$ and every fixed integer $d$, [card_game](RedCard.lean) gives

$$
f(n+d,n)=c\sqrt n + a^2 d + O_d(n^{-\varepsilon}),
$$

$$
f(n+d,n)-f(n,n)
=a^2 d + \frac{c\,d(d+1)}{4\sqrt n}
  + O_d(n^{-1/2-\varepsilon}).
$$

For $d=1$ the first correction is $c/(2\sqrt n)$ dollars. [extra_red_card](RedCard/Main.lean) proves both limits. [Uniform.lean](RedCard/Uniform.lean) bounds the common approximation error. [FixedGradient.lean](RedCard/FixedGradient.lean) controls how much that error changes between nearby decks.

The [variance review](Variance-review.md) explains why continuous Brownian bridge results predict the same variance constant and what the discrete proof adds.

</details>

## Reproduce the checks

Use Lean **4.33.1** and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). The project pins both versions. From the repository root with Elan, Lake and Bash installed, run

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(sed -n 's/^import //p' SheppUrn.lean)
lake env bash verify.sh
```

The first run downloads several gigabytes. The script compiles the standalone proof, checks the axiom lists of 49 theorems and runs Lean’s kernel replay. The recorded [clean build](verification/clean-build.txt) and [replay](verification/kernel-replay.txt) use only `propext`, `Classical.choice` and `Quot.sound` for the audited theorems.

For the modular version, run `lake build RedCard` and `lake env lean Audit.lean`. Compile the two versions separately. They declare the same public names. `python3 bundle.py` regenerates the standalone file, renaming a private helper in FixedProfile to avoid a clash.

For the numerical checks, run `python3 variance_check.py` with Python 3.8 or newer. It enumerates 250,952 colour sequences through ten pairs and uses integer arithmetic for moments through 1,450 pairs. [Recorded results](verification/numerical.txt)

The [GitHub Actions workflow](.github/workflows/verify.yml) runs on pushes and pull requests. It checks that the standalone file matches the modules, builds both forms, audits the axioms, runs kernel replay and regenerates the data and figure. To reproduce the figure and the additional finite checks locally, run

```bash
python3 moments.py
python3 forward_check.py
python3 majority_check.py
python3 graphs.py
```

[Finite moment comparisons](verification/moments.txt) include a discrepancy in the printed skewness for one row of Voepel’s Table 1. Two separate calculations give 1.644880 for 1,080 negative and 1,440 positive cards. The paper prints 1.648803. This check is independent of the Lean theorems.
