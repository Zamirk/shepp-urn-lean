[All results](../README.md) · [Variance](../02-variance/README.md) · [Higher moments](../03-higher-moments/README.md)

# What is one extra red card worth?

Start with equal numbers of red and black cards in a shuffled deck. You win a dollar on red and lose a dollar on black. You can stop before any draw. You play to maximize your expected profit and stop on ties.

**One extra red card is worth about 70.55 cents in a large deck.** It pays a dollar if drawn, but you might stop before reaching it. Its presence can also change when you stop.

![Expected gain from an extra red card decreases from about 74.90 cents at 25 pairs toward 70.55 cents.](../figures/extra-red-card.svg)

At **100 pairs**, adding a red card raises your expected winnings by **72.86 cents**. At **1,450 pairs**, it adds **71.20 cents**. The graph connects selected [finite calculations](../figures/decks.csv).

## Why a finite deck is different

Write $f(r,b)$ for the optimal expected profit with $r$ red and $b$ black cards. The gain in dollars is $G_n=f(n+1,n)-f(n,n)$. Its first two terms are

$$
G_n = a^2 + \frac{(1-a^2)\sqrt{\pi}}{2\sqrt n}
  + o(n^{-1/2}).
$$

Here $a$ is the unique root in $(0,1)$ of $(1-a^2)\Phi(a)=a\phi(a)$, using the standard normal distribution function and density. The correction explains why the gain can still exceed the limit by more than two cents at 100 pairs.

The proof compares two nearby decks. It bounds how much the approximation error changes between the decks, which lets the smaller correction survive the subtraction.

## Check the result

- [Lean proof of the gain and its correction](../RedCard/Main.lean) · [General theorem for any fixed imbalance](../RedCard.lean)
- [Proof outline, pages 1 and 3](../Winnings-in-Shepps-urn.pdf) · [Numerical checks](../verification/numerical.txt)
- [Earlier work and attribution](../ORIGINALITY.md) · [Original card game question](https://math.stackexchange.com/questions/1463216/asymptotic-value-of-card-drawing-game)

An earlier Lean proof covers the leading growth of the expected winnings. A [2009 approximation](../Prior-predictions.md#the-marginal-card) also suggests the correction. This project controls the error in the difference between nearby decks.

---

[Kernel replay](../verification/kernel-replay.txt) · [Automated checks](https://github.com/Zamirk/shepp-urn-lean/actions/workflows/verify.yml) · [AI disclosure](../ATTRIBUTION.md)

Samir Kahvedzic directed this work. OpenAI Codex generated the arguments, Lean proofs and exposition. Independent human review and priority remain unconfirmed.
