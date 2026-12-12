# Prior work on the value of an extra red card

**Assessment on 12 December 2026.** A prior Lean proof establishes the leading asymptotic. The clearest candidate for a new contribution is the explicit finite-deck correction to a difference of values, with an error smaller than that correction. The search found no matching theorem in the sources checked. Priority remains unconfirmed.

## What the proof adds

Let $f(r,b)$ denote the value of the [optimal stopping game](https://math.stackexchange.com/questions/1463216/asymptotic-value-of-card-drawing-game). Let $a$ be Shepp's root, $c=(1-a^2)\sqrt\pi$, and $d$ a fixed integer. The Lean project proves that a single $\varepsilon>0$ works in both estimates and for all fixed $d$.

$$
f(n+d,n)=c\sqrt n + a^2 d + O_d(n^{-\varepsilon}).
$$

$$
f(n+d,n)-f(n,n)
=a^2 d + \frac{c\,d(d+1)}{4\sqrt n}
  + O_d(n^{-1/2-\varepsilon}).
$$

Dividing a value by $\sqrt n$ hides the constant term. Subtracting two leading asymptotics does not recover the difference of the original values to this accuracy. The proof controls how much the approximation error changes between nearby decks.

The most specific example is the limit
$$
\sqrt n\big(f(n+1,n)-f(n,n)-a^2\big)\longrightarrow c/2.
$$
The correction is approximately $0.261019/\sqrt n$ dollars. It vanishes at order $1/\sqrt n$ for $d=-1$. Both claims concern expected earnings under optimal play.

## Overlap with earlier results

| Source | Finding relevant to priority |
|---|---|
| [Shepp (1969), p. 1001, Eq. 6.7](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Explicit-solutions-to-some-problems-of-optimal-stopping.pdf#page=10) | Shepp gave the balanced leading constant and a scaling formula. He explained that the rigorous proof of that discrete limit was omitted. The root and balanced leading term have long been known. |
| [Boyce (1973), Sections 5 and 6](https://sites.math.rutgers.edu/~zeilberg/akherim/BoyceUrn.pdf#page=13) | Studies the stopping boundary and asymptotics with a colour count held fixed. Here the two counts grow together. |
| [Chen, Zame, Odlyzko and Shepp (1998), Section 4](https://repository.upenn.edu/bitstreams/96d3f731-c194-4896-b78d-2172274f971f/download#page=9) | Contrasts a related acceptance game with the original urn game. Theorem 4.4 takes one count fixed. The authors also report convexity for the original game from Chen and Hwang (1984). |
| [Lai, Yao and AitSahlia (2007), pp. 768-769](https://bear.warrington.ufl.edu/aitsahlia/LYA_AAP_07.pdf#page=17) | The second-order approximation there concerns the location of the stopping boundary. The coefficient above concerns a difference in expected earnings. |
| [Whelan and Bhaduri (2009), pp. 17–18](https://www.cmegroup.com/content/dam/cmegroup/education/files/the-value-of-liquidity-and-option-timing-from-a-simple-game.pdf#page=3) | Expanding the [smooth approximation](Prior-predictions.md#the-marginal-card) at fixed imbalance reproduces the correction coefficient. A remainder for the difference between two actual decks requires additional control. |
| [Voepel (2017)](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf) | Examines the distribution of the payoff under an optimal rule, including higher moments. The search found no matching correction for a change in initial composition. |
| [PR 112119](https://github.com/lefttosolve2/open-math-agents/pull/112119) and [PR 131910](https://github.com/lefttosolve2/open-math-agents/pull/131910) | Propose the square-root order for each fixed imbalance. The game in the present proof is proved equivalent to the recurrence transcribed from PR 112119. |
| [PR 187814, submitted 3 December 2026](https://github.com/lefttosolve2/open-math-agents/pull/187814) | This batch contains a stronger prior result. For every fixed $d$, the earlier [Lean proof](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/mse-1463216.lean) establishes $f(n+d,n)/\sqrt{\pi n}\to 1-a^2$. Its final theorem does not include the two error estimates above. |

### Why the 70.55-cent limit alone is a weak priority claim

The slope is consistent with the older scaling formula. On the scale $s=d/\sqrt{2n}$, the local profile for the normalized game is $s+(1-a^2)F(-s)$, where $F$ is the ratio of the normal distribution function to its density. Its derivative at zero is $a^2$, since $F'(0)=1$. For convex value functions, nearby slopes can be bounded by longer secant slopes from either side. In fact, for fixed $0<|s|<a$ take $d=\lfloor s\sqrt{2n}\rfloor$. The kernel estimates `urn_k_q` and `urn_q_lim` with [`urn_comparison`](https://github.com/lefttosolve2/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/mse-1463216.lean#L545-L548) give this profile. The lower comparison applies since $-s<a$. Divide the two bounds by $\sqrt{2n}$ and take the comparison coefficients to $1-a^2$ from opposite sides. By [convexity in the positive count](https://cecas.clemson.edu/~kharouf/wp-content/uploads/2023/08/urn_final.pdf#page=12), the one-card gain is between the left and right secant slopes. First let $n$ grow and then let $|s|$ decrease to zero. This yields the limit $a^2$ without an error estimate. The Lean proof derives the result independently, including its rate.

### Why the earlier Lean result was easy to miss

The title of PR 187814 omits the problem number. The [batch decision](https://github.com/lefttosolve2/open-math-agents/pull/187814#issuecomment-7582559209) says 14 of 106 files merged. Both files for this problem were skipped in favour of the earlier pending PR 112119. The public [statement](https://github.com/lefttosolve2/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/statements/mse-1463216.lean) and proof are still prior work. An empty solution field on [Left to Solve](https://lefttosolve.com/p/mse-1463216) is insufficient evidence of novelty.

The project’s AI-assisted review separately compiled that submission locally. It combined the definitions and proof, replaced the repository-specific type lookup with the verbatim theorem type, and supplied the required Mathlib imports. The proof body was unchanged. Lean reported only the three standard axioms for the earlier result. The public submission is credited to **bufoproover**.

## Search coverage and limits

The AI-assisted review searched the problem identifier in GitHub titles and bodies, inspected individual files and the batch decision, followed references from the original question and urn literature, and searched scholarly indexes, preprints and the web. Search terms included Shepp's urn, card drawing, value asymptotics, marginal gains, fixed imbalances, second-order corrections, the root and numerical constants.

One gap remains in the literature check. The full text of Chen and Hwang, *On the values of an (m,p) urn*, Congressus Numerantium 41 (1984), pp. 75-84, was unavailable in the sources available to the search. The [author's bibliography](https://www.math.miami.edu/~igrigore/r_chen_public/research.html) and the 1998 article establish the reference. Only the later article was available to verify the attribution of convexity. Unindexed work, equivalent statements in other notation and unpublished proofs could also establish priority.
