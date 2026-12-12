[All results](../README.md) · [Extra red card](../01-extra-red-card/README.md) · [Higher moments](../03-higher-moments/README.md)

# How variable are the winnings?

Start with $m$ red cards and $m$ black cards in a shuffled deck. Each red pays a dollar and each black costs a dollar. You maximize expected profit and stop when continuing offers no advantage.

**The variance grows linearly with the number of pairs.** Four times as many pairs give roughly twice the standard deviation in a large deck. This answers [Voepel’s Problem 3.2](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf#page=4) for the stopping rule in equation (2.3).

![Variance per pair fluctuates in smaller decks and approaches about 0.143039 dollars squared.](../figures/variance.svg)

For **100 pairs**, [finite counting](../figures/decks.csv) gives a variance of about **14.61 dollars squared**, or a standard deviation of about **3.82 dollars**. The graph divides the variance by the number of pairs so the limit is visible.

## Where the constant comes from

Let $X_m$ be the final profit. Write $a$ for the unique root in $(0,1)$ of $(1-a^2)\Phi(a)=a\phi(a)$, using the standard normal distribution function and density. Set $\lambda=1-a^2$. The theorem gives

$$
\operatorname{Var}(X_m)=(2a^2\lambda-\pi\lambda^2)m+O(m^{3/4}).
$$

Two quantities keep the same expected value throughout play. At the stopping point they link the payout to the number of cards left. Bounding the error in that relationship gives the second moment. Subtracting the squared mean gives the variance.

Lean places the coefficient strictly between **0.143038 and 0.143040**. With a fixed ratio of more reds to blacks and both colours present, [another theorem](../RedCard/Consequences.lean) shows the variance instead approaches a finite positive constant.

## Check the result

- [Detailed proof](../Variance.md) · [Lean statement and stopping rule](../RedCard/Voepel.lean)
- [Error bound](../RedCard/Variance.lean) · [Numerical enclosure](../RedCard/VarianceEstimate.lean)
- [Prior work on Brownian bridges and the discrete urn](../Variance-review.md)

A [2009 study of this game](../Prior-predictions.md) already predicted this coefficient. The finite-deck proof controls the error caused by the discrete decisions.

---

[Kernel replay](../verification/kernel-replay.txt) · [Automated checks](https://github.com/Zamirk/shepp-urn-lean/actions/workflows/verify.yml) · [AI disclosure](../ATTRIBUTION.md)

Samir Kahvedzic directed this work. OpenAI Codex generated the arguments, Lean proofs and exposition. Independent human review and priority remain unconfirmed.
