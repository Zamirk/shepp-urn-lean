# How variable are the winnings in Shepp’s urn?

**Lean-verified answer to [Richard Voepel, Problem 3.2, p. 4](https://sites.math.rutgers.edu/~rzv2/Downloadables/Shepp.pdf#page=4).** The [direct payout formulation](RedCard/Voepel.lean) and [stopped-surplus formulation](RedCard/Variance.lean) agree. This exposition uses Cauchy–Schwarz. Lean proves the same error bound by a pointwise inequality before taking expectations. See the [verification record](verification/kernel-replay.txt) and [prior work review](Variance-review.md). Priority is unconfirmed.

Start with $m\ge1$ red and $m$ black cards. Each red pays one dollar and each black costs one dollar. Maximize expected profit and stop on ties as in Voepel’s Eq. (2.3). Write $X$ for the final payoff and $f(r,b)$ for the optimal expected additional profit with $r$ reds and $b$ blacks remaining.

Put $F(z)=e^{z^2/2}(\sqrt{\pi/2}+\int_0^z e^{-u^2/2}du)$. Let $a$ be the unique root of $(1-a^2)F(a)=a$ in $(0,1)$, and put $l=1-a^2$. The claim is

$$
\operatorname{Var}(X)=(2a^2l-\pi l^2)m+O(m^{3/4}).
$$

The leading coefficient is approximately **0.143039359285**. Positivity follows from the [verified bounds](RedCard/Digits.lean) $0.70547<a^2<0.70548$, since $2a^2-\pi l>2(0.70547)-4(0.29453)>0$. Thus the variance grows linearly, contrary to the tentative sublinear estimate immediately preceding Problem 3.2.

## 1. Two exact identities

With $r,b$ cards remaining put $t=r+b$ and $x=b-r$. Because the deck began balanced, $x$ is the current payoff. Let $N=2m$ and write $T$ for the number remaining at the optimal stop. The function $H$ in [Game.lean](RedCard/Game.lean) is defined by $H(r,0)=1$ and $H(r,b+1)=1+2(b+1)H(r,b)/(r+b+1)$. Its recurrences give

$$
\frac rt H(r-1,b)=\frac{H(r,b)+1}{2},\qquad
\frac bt H(r,b-1)=\frac{H(r,b)-1}{2}.
$$

These hold at every continuation state. A missing black term is zero since $H(r,0)=1$. Without reds the player stops. Adding the identities gives the conditional mean of the next $H$. Subtracting them gives the conditional mean of the change in payoff times the next $H$, which is one. Hence both $H$ and $t+xH$ have unchanged conditional mean on each draw. With at most $N$ draws, iteration gives

$$
\mathbb E H_T=H(m,m),\qquad \mathbb E[T+X H_T]=N.
$$

Here $H_T$ denotes $H$ at the stopping state.

## 2. Optimal play forces the payoff close to the stopping curve

At a stop, $X\ge0$ since finishing the deck guarantees zero. The initial value is at least $1/2$ by drawing once, stopping on red and finishing the deck on black. Thus there was a previous state. By [stop_high](RedCard/Stop.lean) and the tie rule, its surplus was less than $2\sqrt{T+1}$. A draw changes the surplus by one, so $X\le4\sqrt T$ for $T\ge1$. At $T=0$, $X=0$.

Let $g(z)=lF(z)-z$. The equation defining $a$ gives $g(a)=0$. The derivative of $e^{-z^2/2}g(z)$ is $(z^2-a^2)e^{-z^2/2}$. Consequently $g$ is strictly positive elsewhere on $[0,4]$, and $g''(a)=2a>0$. By compactness $g(z)\ge c(z-a)^2$ there for some $c>0$.

Put $R=lH_T-X$. The [grid bound](RedCard/Grid.lean) gives, when $T\ge1$,

$$
R\ge c\frac{(X-a\sqrt T)^2}{\sqrt T}-\frac{C}{\sqrt T}.
$$

At zero $R=l$. In particular $R\ge-C$ uniformly. The first exact identity and [tube_estimate](RedCard/Uniform.lean) at the initial deck give $\mathbb E R=lH(m,m)-f(m,m)=O(m^{-e})$ for some $e>0$. Therefore $\mathbb E|R|=O(1)$ and $\mathbb E[(X-a\sqrt T)^2]=O(\sqrt N)$, by multiplying the displayed inequality by $\sqrt T\le\sqrt N$ and bounding with $|R|$.

## 3. Solve for the second moment

Cauchy–Schwarz and $X+a\sqrt T\le5\sqrt N$ give
$\mathbb E X^2=a^2\mathbb E T+O(N^{3/4})$.
The second exact identity yields

$$
l N=l\mathbb E T+\mathbb E X^2+\mathbb E[XR],
\qquad |\mathbb E[XR]|\le4\sqrt N\,\mathbb E|R|=O(\sqrt N).
$$

Since $l+a^2=1$, this implies $\mathbb E T=lN+O(N^{3/4})$ and $\mathbb E X^2=a^2lN+O(N^{3/4})$. Subtract $(\mathbb E X)^2=\pi l^2m+O(\sqrt m)$ from the verified mean estimate and use $N=2m$. This proves the claimed formula.

The [exact recurrence check](variance_check.py) gives variance per pair of 0.146060 at 100 pairs, 0.144089 at 400 and 0.143452 at 1,450. These finite values are a check only.
