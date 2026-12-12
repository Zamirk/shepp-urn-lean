# Earlier predictions and a finite bound for Shepp’s urn

## The balanced prediction in 2009

Niall Whelan and Ranjan Bhaduri, [*The Value of Liquidity and Option Timing from a Simple Game*](https://imsarchives.nus.edu.sg/oldwww/Programs/financialm09/files/Ranjan_Bhaduri_Att2.pdf), *Alternative Intelligence Quotient* 32 (September 2009), 15–30. [CME Group copy](https://www.cmegroup.com/content/dam/cmegroup/education/files/the-value-of-liquidity-and-option-timing-from-a-simple-game.pdf).

* [Pages 15–16](https://imsarchives.nus.edu.sg/oldwww/Programs/financialm09/files/Ranjan_Bhaduri_Att2.pdf#page=2) define the identical game and stop on ties. Their white balls pay one and their black balls cost one.
* [Pages 17–18](https://imsarchives.nus.edu.sg/oldwww/Programs/financialm09/files/Ranjan_Bhaduri_Att2.pdf#page=3) derive a scaled mean by a Taylor approximation. Their $N$ is the total count, $r$ the black fraction, and $t=\sqrt N(r-1/2)$.
* [Pages 21–24](https://imsarchives.nus.edu.sg/oldwww/Programs/financialm09/files/Ranjan_Bhaduri_Att2.pdf#page=7) derive a second moment and a characteristic function by similar approximations. The second paragraph on page 24 explicitly gives the full sequence of raw moments of $V=U/\sqrt N+2t$, where $U$ is the payout.

Write $F_k(z)=\int_0^\infty v^{k-1}e^{zv-v^2/2}\,dv$. Their Eq. 11 gives $g(t)=2F_1(2t)$. Eq. 37 gives $T_k(t)=g^{(k-1)}(t)=2^k F_k(2t)$ for $k\ge 1$. From Eq. 13 and the two boundary conditions in their text, $2t_c=a$ and $A=(1-a^2)/2$, where $(1-a^2)F_1(a)=a$. These follow by substituting $g'(t)=4tg(t)+4$ into $-2t_c+Ag(t_c)=0$ and $-2+Ag'(t_c)=0$. Here we use the symbolic boundary conditions throughout.

At balance, $t=0$ and $N=2m$. Their prediction on page 24 becomes
$$
\mathbb E[(U/\sqrt{2m})^k]\ \simeq\ (2t_c)^k T_k(0)/T_k(t_c)
 =a^k F_k(0)/F_k(a).
$$
This is exactly the balanced sequence in [the moment calculation](HigherMoments.md). At orders one and two, use $F_1(0)=\sqrt{\pi/2}$ and $F_2(z)=1+z F_1(z)$ to get $\lambda\sqrt{\pi/2}$ and $a^2\lambda$, where $\lambda=1-a^2$. The variance per pair is therefore predicted to approach $2a^2\lambda-\pi\lambda^2$.

The paper's Taylor approximation supplies neither a proof of convergence for the exact stopping policy nor the $O(m^{3/4})$ discrete error bound in [Voepel 3.2](RedCard/Voepel.lean). [Voepel's paper](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf#page=4) asks for rigorous asymptotics. A solution to that question can coexist with an earlier prediction of the answer.

## A fixed red majority exposes the limit of the approximation

The **premium** is the expected gain from having the option to stop. If playing all the cards guarantees $r-b$ dollars, the premium is $V(r,b)=f(r,b)-(r-b)$. Here $r$ denotes the red count and $b$ the black count. Write $p=b/(r+b)$ for the black fraction, called $r$ in the 2009 article.

On [page 18](https://www.cmegroup.com/content/dam/cmegroup/education/files/the-value-of-liquidity-and-option-timing-from-a-simple-game.pdf#page=4), the authors extrapolate the smooth model to a premium $A/(1/2-p)=\lambda/(1-2p)$ away from the boundary. The following finite bound puts a limit on that extrapolation.

**Theorem.** For every $r\ge b$, the [formal proof](RedCard/Premium.lean) gives

$$
0\le V(r,b)\le\frac{b}{r-b+2}.
$$

With $r=Rm$, $b=Bm$, $R>B$ and $m\ge1$, the right side is at most $p/(1-2p)$. Whenever $0<p<\lambda$, the extrapolation exceeds the exact premium by at least

$$
\frac{\lambda-p}{1-2p}>0
$$

for every $m$. The error survives as the deck grows. This calculation concerns a **fixed proportion**. It leaves the balanced scaling prediction intact.

### One example

With three reds for each black, $p=1/4$. The extrapolated premium is $2\lambda$, approximately 58.91 cents. The bound is $b/(2b+2)$ dollars, strictly below 50 cents. Lean checks the strict gap of more than **8.904 cents** in `three_red_gap`.

![Comparison of the exact premium, its finite upper bound and the extrapolation for three reds per black.](figures/majority.svg)

The [graph data](figures/majority.csv) use the exact finite Bellman recurrence with integer counts. Each plotted value is the best total surplus over all orderings divided by the binomial count of those orderings. [Regenerate the graph](graphs.py) with `python3 graphs.py`.

### Proof of the finite bound

Use the [harmonic function](RedCard/Game.lean) $H$ with $H(r,0)=1$ and

$$
H(r,b+1)=1+\frac{2(b+1)}{r+b+1}H(r,b).
$$

First $H\ge 1$. For $b\ge r$ set $D(r,b)=H(r,b)-H(b,r)$. The diagonal difference is zero and $D(r,r+1)=2$. For $b\ge r+2$, the two single-card recurrences yield

$$
D(r,b)=2+\frac{b}{r+1}\left(D(r+1,b-1)+2\right).
$$

Induction gives $D(r,b)\ge 2(b-r)$, hence $H(r,b)\ge 1+2(b-r)$ in all states. Thus $(H-1)/2$ dominates the reward for stopping. It also satisfies the continuation recurrence with equality when both colours are present. Backward induction gives $2V+1\le H$.

For $1\le b\le r$, induction on $b$ using the black-card recurrence gives

$$
H(r,b)\le 1+\frac{2b}{r+b}\frac{r+b+1}{r-b+3}
\le 1+\frac{2b}{r-b+2}.
$$

The second inequality reduces to $2b\ge2$. The initial case $b=0$ is exact. Combining the two bounds proves the theorem.

### A separate numerical enclosure

For a sharper check, let $L_h$ denote the surplus obtained on a reversed independent prefix of length $h$, where black has probability $1/4$. Examine the first $h$ cards in reverse, playing from the corresponding remaining deck under the optimal rule. The surplus lies between zero and $h$. Under the common prefix coupling, $|L_t-L_{t-1}|$ is at most $t$. It can be nonzero only if the reversed black surplus $Y_t$ is nonnegative. Then $3^{Y_t/2}\ge1$ and $\mathbb E[3^{Y_t/2}]=(\sqrt3/2)^t$. The remaining error in the mean is bounded by $\sum_{t>h}t(7/8)^t$. The connection to the original game follows from the [fixed-majority argument](HigherMoments.md) and [convergence of the finite mixtures](RedCard/CutComparison.lean).

Run `python3 majority_check.py` for a [rational calculation](majority_check.py) at $h=300$. It gives

$$
0.39617615241614 < \lim_{b\to\infty}(f(3b,b)-2b) < 0.39617615241617.
$$

This interval calculation and its tail estimate are outside Lean. The finite upper bound and the gap above are both formalized.


## The marginal card

Take $N=2n+d$ and $t=-d/(2\sqrt N)$ in the 2009 mean approximation. It yields the proxy $P_d(n)=d+\lambda\sqrt N F_1(-d/\sqrt N)$. Using $F'_1(0)=1$, $F''_1(0)=F_1(0)$ and $c=\lambda\sqrt\pi$, expansion of this proxy gives
$$
P_d(n)=c\sqrt n+a^2d+\frac{c\,d(d+1)}{4\sqrt n}+O_d(n^{-1}).
$$
That expansion concerns $P_d$. The separate step required for the true game $f$ is to control the difference of the approximation errors at $d$ and zero to $o(n^{-1/2})$. The [Lean proof of the difference](RedCard/Main.lean) gives a power saving. An earlier [Lean submission](https://github.com/lefttosolve2/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/mse-1463216.lean) gives first-order normalized growth only in its main result.

A remaining priority gap is the inaccessible full text of Chen and Hwang (1984), *On the values of an (m,p) urn*, cited in [the author's bibliography](https://www.math.miami.edu/~igrigore/r_chen_public/research.html) and [Chen, Zame, Odlyzko and Shepp (1998)](https://repository.upenn.edu/bitstreams/96d3f731-c194-4896-b78d-2172274f971f/download#page=9). More generally, papers using different terminology or unpublished work could change this assessment.

## Why the leading card increment follows from existing ingredients

The earlier Lean proof includes [urn_comparison](https://github.com/lefttosolve2/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/mse-1463216.lean#L544-L548), [urn_k_q](https://github.com/lefttosolve2/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/mse-1463216.lean#L319) and [urn_q_lim](https://github.com/lefttosolve2/open-math-agents/blob/3f676d9bd0140b5dc320eb0c124f4ed9ae37c9cf/proofs/mse-1463216.lean#L247). These intermediate lemmas are stronger than the normalization of the final result. For $r$ positive and $b$ negative cards, they compare the surplus value $W=f(r,b)-(r-b)$ to the kernel $H$. For any $\eta>0$ the bounds are
$$
(\lambda-\eta)H-C_-\le W\le (\lambda+\eta)H+C_+,
$$
where $C_-$ and $C_+$ may depend on $\eta$, and the lower bound is required only when $b-r\le a\sqrt{r+b}+2$. For $r=n+\lfloor s\sqrt{2n}\rfloor$, $b=n$, $|s|<a$, the lower-bound condition holds eventually. The kernel lemmas give $H/\sqrt{2n}\to F_1(-s)$. Divide by $\sqrt{2n}$, then send $\eta$ to zero to obtain
$$
f(n+\lfloor s\sqrt{2n}\rfloor,n)/\sqrt{2n}\longrightarrow P(s)=s+\lambda F_1(-s).
$$

[Dehghanian and Kharoufeh, Theorem 4(i)](https://cecas.clemson.edu/~kharouf/wp-content/uploads/2023/08/urn_final.pdf#page=12) prove convexity of $r\mapsto f(r,n)$ and credit Chen and Hwang for that special case. For any fixed $0<s<a$ and $h=\lfloor s\sqrt{2n}\rfloor\ge 1$, convexity bounds $f(n+1,n)-f(n,n)$ between the secant slopes from $n-h$ to $n$ and from $n$ to $n+h$. The same kernel comparison applies to the rounded negative offset $-h$. The two slopes converge respectively to $(P(0)-P(-s))/s$ and $(P(s)-P(0))/s$. Letting $s\downarrow0$ gives $P'(0)=1-\lambda=a^2$. The prior authors need not have stated this corollary for it to be an immediate deduction. This deduction alone gives no error bound of the required size for the next term.

[Return to the project](README.md) · [Expected value](ORIGINALITY.md) · [Variance](Variance-review.md) · [Sources](ATTRIBUTION.md)

Samir Kahvedzic directed this project with OpenAI Codex. The literature comparison is AI-assisted. It establishes no claim of mathematical priority.
