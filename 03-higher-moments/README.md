[All results](../README.md) · [Extra red card](../01-extra-red-card/README.md) · [Variance](../02-variance/README.md)

# How does the shape of the payout change?

Consider a shuffled deck where you win a dollar on red and lose a dollar on black. You maximize expected profit and stop on ties. Increase both counts in a fixed ratio, with both colours present and at least as many reds as blacks.

**Every fixed standardized moment converges.** This includes skewness, which measures asymmetry, and kurtosis, the fourth standardized moment. The result addresses [Voepel’s Problem 3.1](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf#page=4).

![Balanced skewness fluctuates in smaller decks and approaches a positive limit near 0.03696.](../figures/skewness.svg)

With **100 pairs** the skewness is about **0.02298**. At **1,450 pairs** it is about **0.03357**. Lean places the limit strictly between **0.0369 and 0.0371**. A Gaussian variable has zero skewness. [Data behind the graph](../figures/decks.csv)

## How the proof works

Start with $k_1m$ negative cards and $k_2m$ positive cards, for fixed integers $1\le k_1\le k_2$. For the final profit $U_m$, the theorem gives convergence as $m$ grows of

$$
\mathbb E\left[\left(\frac{U_m-\mathbb E U_m}{\sqrt{\operatorname{Var}(U_m)}}\right)^j\right]
$$

for every fixed positive integer $j$. Two cases determine the limits.

- **Equal counts.** Scale the payout by the square root of the deck size. Two recurrences give the limiting raw moments, which determine the standardized moments.
- **More reds.** Subtract the profit guaranteed by finishing the deck. To approximate the remaining profit, force play until a fixed number of cards remain and then play optimally. A bound on the error lets that number grow.

## What changes with more red cards?

[An earlier calculation](../Prior-predictions.md) predicts the balanced moments. With three reds per black, extrapolating its mean formula gives about 58.91 cents above playing to the end. The [finite bound](../RedCard/Premium.lean) keeps this gain below 50 cents at every size. A [separate rational calculation](../majority_check.py) places the limiting gain near 39.62 cents.

![The option to stop is worth less than 50 cents for every deck with three reds per black.](../figures/majority.svg)

## Check the result

- [Lean theorem for both cases](../RedCard/HigherMoments.lean) · [Skewness and variance corollaries](../RedCard/Consequences.lean)
- [Derivation, comparison with earlier work and proposed rates](../HigherMoments.md) · [Finite checks](../verification/moments.txt)

Lean verifies convergence and the two corollaries. The sharper rates for standardized moments in the written argument still need review.

---

[Kernel replay](../verification/kernel-replay.txt) · [Automated checks](https://github.com/Zamirk/shepp-urn-lean/actions/workflows/verify.yml) · [AI disclosure](../ATTRIBUTION.md)

Samir Kahvedzic directed this work. OpenAI Codex generated the arguments, Lean proofs and exposition. Independent human review and priority remain unconfirmed.
