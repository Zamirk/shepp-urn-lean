# Higher moments of optimally stopped winnings

**Convergence for [Richard Voepel’s Problem 3.1, pp. 3–4](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf#page=4)** · 12 December 2026

**What Lean checks.** The [main theorem](RedCard/HigherMoments.lean) proves convergence at every fixed order in both cases. It identifies the limiting constants by recurrences or limits of finite mixtures. The [corollaries](RedCard/Consequences.lean) prove a numerical enclosure for balanced skewness and a positive finite variance limit for a fixed red majority.

**What remains analytical.** The integral representation, the infinite walk interpretation and the rates for standardized moments below are arguments on paper. Lean uses a finite approach described in the next section. OpenAI Codex generated the proof and exposition under Samir Kahvedzic’s direction. There has been no independent human review and priority is unconfirmed.

## Statement

Let $U(k_1m,k_2m)$ be the final profit from $k_1m$ negative cards and $k_2m$ positive cards. The player draws uniformly without replacement, maximizes expected profit and stops on ties as in Voepel's equation (2.3). Write $b$ for remaining negatives (black), $r$ for remaining positives (red), $t=r+b$ and $x=b-r$. Let $N=(k_1+k_2)m$ and $d=(k_2-k_1)m$. The profit at any state is $d+x$.

Fix integers $k_2\ge k_1\ge1$ and a positive integer $j$. For any moment list $u$ with $u_0=1$ and $v=u_2-u_1^2>0$, set

$$
S_j(u)=\frac{\sum_{i=0}^j {j\choose i}(-u_1)^{j-i}u_i}{v^{j/2}}.
$$

This convention gives ordinary kurtosis at order four. Let $\widehat m_j$ denote the corresponding standardized moment of the profit. The following limits hold for **each fixed order**. The estimates need not be uniform in the order or the ratio.

| Initial counts | Standardized moment | Constants |
| --- | --- | --- |
| $k_1=k_2$ | $\widehat m_j=S_j(u)+O_j(N^{-1/4})$ | $u_i=a^i F_i(0)/F_i(a)$ for $i\ge1$ |
| $k_1<k_2$ | $\widehat m_j=S_j(u)+O_{j,k_1,k_2}(m^{-1})$ | $u_i=\mathbb E L_\infty^i$ for $i\ge1$, computed by the convergent series below |

Every finite deck in these families has positive payoff variance. With all blacks first the player draws to the end and earns $d$. With all reds first a stop with positive surplus occurs by the time the reds run out. Equal nonempty counts always continue, as shown below. Both orderings have positive probability.

For $i\ge1$ define

$$
F_i(z)=\int_0^\infty v^{i-1}\exp(zv-v^2/2)\,dv.
$$

Here $a\in(0,1)$ is the unique root of $(1-a^2)F_1(a)=a$. Set $u_0=1$ directly. No integral at order zero is required. The argument for unequal counts also gives the first correction in powers of $1/m$.

## Relation to the Lean proof

The order of arguments matters. Voepel writes the negative count first. [stdPayoff](RedCard/PositiveVariance.lean) takes the moment order, positive count and negative count in that order. It centers the payout under the expectation in [Voepel.lean](RedCard/Voepel.lean) and divides by its standard deviation before raising to the requested power.

**Equal counts.** Lean defines the [conserved quantities](RedCard/Conserved.lean) by recurrence. The two coefficient lists [initialCoef](RedCard/MomentDiagonal.lean) and [contactCoef](RedCard/MomentBase.lean) start at index zero. With $\lambda=1-a^2$, the integral recurrences below identify their entries as $F_{j+1}(0)$ and $\lambda a^{j-1}F_{j+1}(a)$ respectively. Their scaled ratio in [limitingRaw](RedCard/MomentDiagonal.lean) therefore gives the stated $u_{j+1}$. In particular $u_3=a^2u_1/2$. Substituting in $S_3$ and bounding $a$ and $\pi$ gives the verified skewness interval.

**More reds.** Force play until $h$ cards remain and then play optimally. For fixed $h$ the [distribution of the two counts](RedCard/CutLimit.lean) gives a binomial mixture in the large-deck limit. The theorem [biased_raw_bound](RedCard/CutComparison.lean) bounds the truncation error in each limiting raw moment by $C/h$ for some constant $C$ depending on the order and ratio. This controls the approximation by a finite mixture, separately from the estimate in $m$ below. Shifting by $d$ leaves the variance unchanged. [majority_variance](RedCard/Consequences.lean) identifies its limit with the limit of the mixture variances.

## 1. Balanced decks

Write $T$ for the number of cards remaining at the optimal stop and $X$ for the final surplus. Now $d=0$, so $X$ is the payoff itself.

### A conserved quantity for every order

At a fixed state put $Q(v)=(1-v)^r(1+v)^b$. Define, for $i\ge1$,

$$
M_i(r,b)=\frac{(t+i)!}{t!}\int_0^1 v^{i-1}Q(v)\,dv.
$$

At continuation states $r\ge1$. The conditional expectation of the polynomial at the next state equals $Q(v)-vQ'(v)/t$. This follows by weighting the two possible child polynomials by $r/t$ and $b/t$, omitting impossible draws. After multiplication by $v^{i-1}$ and integration, the expectation of the integral is $1+i/t$ times its current value. The boundary term vanishes since $v^i Q(v)=0$ at both ends. The factorial prefactor at the child is $t/(t+i)$ times its current value. Thus $M_i$ has constant expectation up to the stop. Iterating at most $N$ times gives

$$
\mathbb E M_i(r_T,b_T)=M_i(N/2,N/2).
$$

### Uniform approximation on the stopping region

For $t\ge1$, $0\le x\le4\sqrt t$ and $z=x/\sqrt t$, we claim

$$
M_i(r,b)=t^{i/2}\big(F_i(z)+O_i(t^{-1})\big).
$$

First $M_1=H$, the unscaled comparison function of [Game.lean](RedCard/Game.lean). Indeed $M_1(r,0)=1$. Integrating the negative derivative of $(1-v)^{r+1}(1+v)^b$ for $b\ge1$ gives $M_1(r,b)=1+(2b/t)M_1(r,b-1)$. The claim for $i=1$ is exactly [grid_bound](RedCard/Grid.lean), since completing the square gives $F_1(z)=\Phi(z)/\phi(z)$ for the standard normal distribution and density.

Integrating the derivative of $v^{i-1}(1-v^2)Q(v)$ gives

$$
M_2=x M_1+t+1,\qquad
M_{i+1}=x M_i+(i-1)(t+i)M_{i-1}\quad(i\ge2).
$$

The term $t+1$ comes from the lower endpoint at $i=1$. Integration by parts on the half-line gives $F_2=1+zF_1$ and $F_{i+1}=zF_i+(i-1)F_{i-1}$ for $i\ge2$. Divide the finite recurrence by $t^{(i+1)/2}$. Its second coefficient becomes $(i-1)(1+i/t)$, and all $F_i$ are bounded on $[0,4]$. Induction proves the claim. At the empty deck $M_i(0,0)=(i-1)!$.

### Concentration at the contact curve

Three estimates from the variance proof are the only stopping bounds needed here.

1. $0\le X\le4\sqrt T$. Finishing guarantees zero. A continuing parent has surplus below $2\sqrt{T+1}$ by [stop_high](RedCard/Stop.lean). One draw changes it by one. The empty deck has surplus zero. See [Stopped.lean](RedCard/Stopped.lean).
2. With $\lambda=1-a^2$ and $R=\lambda H(r_T,b_T)-X$, [variance_gap](RedCard/VarianceGap.lean) supplies a constant $K\ge1$ with $K+R\ge1$ and $(X-a\sqrt T)^2\le K\sqrt T(K+R)$.
3. By the identity for $M_1$ and the balanced case of [tube_estimate](RedCard/Uniform.lean), $\mathbb E R=\lambda H(N/2,N/2)-\mathbb E X=O(1)$.

Consequently $\mathbb E(X-a\sqrt T)^2=O(\sqrt N)$ and $\mathbb E|X-a\sqrt T|=O(N^{1/4})$. This step uses no assumption about how likely it is to stop near the end.

### Passing to moments

Set $Z=X/\sqrt T$ when $T>0$ and $Z=0$ otherwise. Since $F_i'=F_{i+1}$ is bounded on $[0,4]$,

$$
T^{i/2}|F_i(Z)-F_i(a)|
\le C_i N^{(i-1)/2}|X-a\sqrt T|.
$$

The same bound with a different constant holds for $|X^i-a^iT^{i/2}|$ by factoring the difference of powers. The grid approximation costs at most $O_i(1+N^{\max(0,i/2-1)})$ in expectation, including $T=0$. Using the exact conserved quantity at the start and at the stop therefore gives

$$
F_i(a)\,\mathbb E T^{i/2}=N^{i/2}F_i(0)+O_i(N^{i/2-1/4}).
$$

Because $F_i(a)>0$, it follows that

$$
\mathbb E[(X/\sqrt N)^i]=a^i F_i(0)/F_i(a)+O_i(N^{-1/4}).
$$

At orders one and two the limiting moments are $\lambda\sqrt{\pi/2}$ and $a^2\lambda$. Their variance is half the positive coefficient in [the verified variance formula](RedCard/Voepel.lean). Standardization is invariant under positive scaling. The map $S_j$ has bounded derivatives near this finite list of moments because the limiting variance is positive. Applying it through order $\max(j,2)$ proves the first assertion.

## 2. More positive cards than negative cards

Put $p=k_1/(k_1+k_2)<1/2$, $q=1-p$ and $\rho=2\sqrt{pq}<1$. We analyze the excess over the certain payout $d$ from finishing the entire deck. Subtracting $d$ preserves every standardized moment.

### Reading from the end of the deck

Read the cards in reverse order. For a prefix of length $t$ in this reversed sequence let $B_t$ be its number of black cards and $Y_t=2B_t-t$. A state is a stop if its optimal expected additional profit is zero, including ties. This depends only on the two remaining counts. It includes the empty deck and implies $Y_t\ge0$, since finishing would otherwise improve the surplus.

For any finite word let $L_t$ be $Y_s$ at the **largest** $s\le t$ whose counts $(s-B_s,B_s)$ form a stop. Set $L_0=0$. Forward play looks at the suffixes in decreasing order of length, so the exact profit of the finite deck is $d+L_N$. The last visit to the stop set need not be the maximum surplus.

Now take independent reversed cards with black probability $p$. Define $L_\infty$ by the same last-visit rule on the infinite sequence. We justify this definition and estimate its moments next. Write $\mathbb E_p$ for the independent law and $\mathbb E_N$ for the uniform deck with fixed counts.

### An exponentially small tail under both laws

For $0\le h\le t\le N$, the expected number of all-black subsets of size $h$ in the first $t$ reversed cards is

$$
\mathbb E_N {B_t\choose h}={t\choose h}\frac{(pN)_{\underline h}}{(N)_{\underline h}}\le {t\choose h}p^h,
$$

where the underline denotes a falling factorial. The independent law gives equality in the bound. Expanding $z^{B_t}=(1+(z-1))^{B_t}$ yields $\mathbb E z^{B_t}\le(q+pz)^t$ for $z\ge1$. With $z=q/p$, Markov's inequality gives $\Pr(Y_t\ge0)\le\rho^t$. Thus there are almost surely only finitely many eligible times in the infinite sequence.

For $i\ge1$ put $\Delta_{i,t}=L_t^i-L_{t-1}^i$. This can have either sign, but its absolute value is at most $t^i\mathbf1_{\{Y_t\ge0\}}$. The following series is absolutely convergent and determines each constant with an explicit truncation bound.

$$
u_i=\mathbb E_p L_\infty^i=\sum_{t\ge1}\mathbb E_p\Delta_{i,t},
\qquad |u_i-\mathbb E_p L_h^i|\le\sum_{t>h}t^i\rho^t.
$$

Conditional on $B_h=b$, all orderings are equally likely. Thus $\mathbb E_p L_h^i$ is a binomial mixture of the finite optimal surplus moments for counts $(h-b,b)$. The [numerical program](moments.py) uses exactly this identity.

### Comparing prefixes and a first correction

A particular prefix of length $t$ with $b$ black and $r=t-b$ red cards has likelihood ratio under the fixed deck relative to independent draws

$$
\frac{A_{k_1m}(b) A_{k_2m}(r)}{A_N(t)},\qquad
A_M(h)=\frac{(M)_{\underline h}}{M^h}.
$$

For $t^2\le N$ the denominator is at least $1-{t\choose2}/N\ge1/2$. Interpret $A_M(h)$ as the probability of no collisions in $h$ independent uniform samples from $M$ labels. Each pair collides with probability $1/M$ and the intersection of any two distinct pair events has probability $1/M^2$, even for overlapping pairs. The first two inclusion-exclusion bounds give $A_M(h)=1-{h\choose2}/M+O(h^4/M^2)$. Expanding the quotient, uniformly on $t^2\le N$, gives

$$
1+\frac{\ell_t(b)}{m}+O_{k_1,k_2}(t^4/m^2),
\qquad
\ell_t(b)=\frac{{t\choose2}}{k_1+k_2}-\frac{{b\choose2}}{k_1}-\frac{{t-b\choose2}}{k_2}.
$$

Multiply by $\Delta_{i,t}$ and average. The sum of the errors is bounded by a constant times $m^{-2}\sum_{t\ge1}t^{i+4}\rho^t$. Beyond $\sqrt N$ use the exponential tail separately under each law, treating finite-deck increments after $N$ as zero. The discarded sums, including the term with $\ell_t$, decay faster than any power of $1/m$. Telescoping now gives

$$
\mathbb E_N L_N^i=u_i+\frac{w_i}{m}+O_{i,k_1,k_2}(m^{-2}),\qquad
w_i=\sum_{t\ge1}\mathbb E_p\big[\ell_t(B_t)\Delta_{i,t}\big].
$$

### Nondegeneracy and standardization

A walk with up probability $p$ starting at zero has probability $1-p/q$ of never becoming positive. Indeed, stop the martingale $(q/p)^{Y_t}$ at $+1$ or $-h$ and let $h$ tend to infinity. The bounded stopped process permits taking expectations, and exit from a finite interval is almost sure by considering consecutive blocks of down steps.

A nonempty balanced state always continues. Drawing once, stopping on red and finishing on black gives expected profit $1/2$. Thus never becoming positive gives $L_\infty=0$. If the first two reversed cards are black then red and the subsequent walk never becomes positive, the last stop occurs at $t=1$ and $L_\infty=1$. The second event has probability $pq(1-p/q)>0$. Both values have positive probability, so the limiting variance is positive.

Apply Taylor's theorem to $S_j$ at $u$ with $w_0=0$. Only coordinates through $\max(j,2)$ are used. This yields the stronger expansion

$$
\widehat m_j=S_j(u)+\frac{D S_j(u)[w]}m+O_{j,k_1,k_2}(m^{-2}).
$$

This proves the second assertion. The constants can deteriorate as $p$ approaches $1/2$, which is why the balanced proof is separate.

## 3. Numerical checks and prior work

The following values are rounded numerical evaluations of the formulas. The last two rows use independent-card prefixes of lengths 750 and 1,400. The bound on omitted raw moments of orders one through five is below $2.3\cdot10^{-32}$ and $1.5\cdot10^{-19}$ respectively, before rounding and standardization.

| Negative to positive counts | Skewness | Kurtosis | Standardized fifth moment |
|---|---:|---:|---:|
| 1 to 1 | 0.036962 | 1.537755 | 0.187083 |
| 1 to 3 | 1.870340 | 6.750690 | 25.822138 |
| 1 to 2 | 1.749750 | 6.460873 | 24.132686 |

The [tests](verification/moments.txt) compare six rows of Voepel’s Table 1 at orders three, four and five. Seventeen entries agree to the displayed precision. For $U(1080,1440)$ the printed skewness is 1.648803. Backward propagation of moments and a [separate forward count](forward_check.py) both give 1.644880311957. This discrepancy merits checking with the author. The proof uses none of the table values.

[Whelan and Bhaduri (2009), p. 24](https://www.cmegroup.com/content/dam/cmegroup/education/files/the-value-of-liquidity-and-option-timing-from-a-simple-game.pdf#page=10) give the balanced raw moments in their analysis of the same card game. The [notation and scaling](Prior-predictions.md) match the ratios above. Their Taylor approximation does not give a discrete error estimate. The same note gives an explicit example where extending the smooth formula to a fixed red majority overstates the premium.

The continuous analogue is earlier work. For a unit Brownian bridge $B$, the process $e^{s/2}B(1-e^{-s})$ is an Ornstein–Uhlenbeck process with mean reversion rate $1/2$. If $\tau$ is its first passage to $a$, the corresponding bridge payout is $a e^{-\tau/2}$. The transform in [Alili, Patie and Pedersen, Proposition 2.1](https://people.orie.cornell.edu/pp396/alili_patie_pedersen_OU.pdf#page=4) gives the same balanced moment ratios. See also [Baurdoux et al., §2](https://doi.org/10.1239/aap/1449859807). The finite-deck proof above uses exact discrete identities and the previously checked estimates. The literature search did not locate an earlier treatment of both discrete cases with these bounds. It cannot establish priority.
