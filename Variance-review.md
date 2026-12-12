# Prior work and checks for Voepel’s Problem 3.2

**12 December 2026.** The search found no earlier proof of the [discrete variance estimate](Variance.md). This search cannot establish priority. The most defensible contribution is the argument for the finite urn under optimal play, including the error bound.

## What the sources establish

| Source | Relevance |
|---|---|
| [Whelan and Bhaduri (2009), p. 24](https://www.cmegroup.com/content/dam/cmegroup/education/files/the-value-of-liquidity-and-option-timing-from-a-simple-game.pdf#page=10) | The article predicts the balanced raw moments for the same game. Its first two moments give the variance coefficient here. See [the calculation](Prior-predictions.md) for the conversion to pairs. |
| [Richard Voepel, 2017, pp. 3–4](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf#page=4) | Equation (2.3) specifies stopping on ties. Problem 3.2 asks for the asymptotic variance of the winnings from an initially balanced urn. Voepel's suggested upper order is sublinear. |
| [Voepel, 2018, slide 35](https://sites.math.rutgers.edu/~zeilberg/expmath/ExpMathTalk_Voepel_2018.pdf#page=69) | The talk presents convergence of moments as an open direction. |
| [Lai, Yao and AitSahlia, 2007, pp. 768–769](https://bear.warrington.ufl.edu/aitsahlia/LYA_AAP_07.pdf#page=17) | The authors study the stopping boundary and explain the difficulty in justifying its second-order approximation. The proof here uses a coarser bound on where optimal play stops. |
| [Ekström and Wanntorp, 2009, Theorem 2.2](https://doi.org/10.1017/S0021900200005295) | Describes the optimal stopping boundary for the continuous Brownian bridge. |
| [Baurdoux et al., 2015, equations (2)–(7)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/58E396C15362911419ECDB8A9AAAA05B/S0001867800049089a.pdf/optimal-double-stopping-of-a-brownian-bridge.pdf#page=4) | Provides the differential equation for general powers and a one-sided formula for odd powers of the stopped bridge. The same calculation predicts the variance constant. |

## Why the constant alone is a weak originality claim

Write $F_1=F$ in the notation of the proof. In the continuous model, the integral in Baurdoux et al. gives $F_2(z)=F_1'(z)=1+zF_1(z)$. Thus $F_2(0)=1$ and $F_2(a)=1/l$. For a standard Brownian bridge $B$ starting at zero, let $\tau$ be the first hit of $a\sqrt{1-t}$, taking $\tau=1$ if necessary. The function

$$
(1-t)F_2(B_t/\sqrt{1-t})
$$

is a local martingale by their differential equation. Up to the hit it is bounded by $F_2(a)$ since $F_2$ is positive and increasing. Stopping first at $\tau\wedge(1-\delta)$ and sending $\delta$ to zero gives $\mathbb E(1-\tau)=l$. Hence $\mathbb E B_\tau^2=a^2l$. The corresponding mean is $l\sqrt{\pi/2}$. Scaling the continuous variance by $2m$ predicts exactly the proposed leading term. This is a deduction from the continuous framework. Transferring it to the actual optimal decisions in a finite deck requires a separate argument.

## Search and review

The search covered names and titles, the problem number, payoff moments, distributional limits, stopping boundaries, red and black card games and numerical forms of the constant. It included public web and repository searches, citation records, arXiv, and the Left to Solve index. The [Semantic Scholar citation list](https://api.semanticscholar.org/graph/v1/paper/32df39206179a9fc07ad95be253dd96e07b6901f/citations?fields=title,year) was empty when checked. Indexes can miss papers, private work and results stated in different terms.

Two independent AI reviewers found no gap. The argument now explains why at least one card is drawn and why the leading coefficient is strictly positive. The [test program](variance_check.py) enumerated all 250,952 balanced colour sequences with one through ten pairs. It checked the two expectation identities, the payoff bounds and agreement with a separate recurrence using exact arithmetic. At 1,450 pairs the recurrence gives variance per pair 0.143451592414, consistent with the predicted limit 0.143039359285.

The [kernel replay](verification/kernel-replay.txt) covers both the earlier results on expected winnings and the variance theorem. The [formal connection](RedCard/Voepel.lean) between the payout and the stopped surplus holds for every test function. The search and reviews were AI-assisted. No independent human peer review is claimed.
