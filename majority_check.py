"""Rigorous interval for the expected gain above playing to exhaustion at 1:3.

Run with Python 3.8+ and no extra packages. The proof of the truncation
inequality is in the accompanying note. This is separate from Lean.
"""

from fractions import Fraction
from math import comb


def expected_extra(h):
    """E[L_h] on independent reversed cards with black probability 1/4.

    surplus[b] is the sum of stopped surpluses over all equally likely
    orderings with r reds and b blacks. When the current state stops,
    every ordering contributes b-r. Continuing contributes the sum of
    the two previous states, partitioning words by the first card.
    """
    surplus = list(range(h + 1))  # No reds. Stop immediately.
    numerator = h               # h blacks and no reds.
    for r in range(1, h + 1):
        for b in range(1, h + 1 - r):
            stop = (b - r) * comb(b + r, b)
            play = surplus[b] + surplus[b - 1]
            surplus[b] = max(stop, play)
        # Each ordering has probability (3/4)^r * (1/4)^b.
        numerator += 3**r * surplus[h - r]
    return Fraction(numerator, 4**h)


def tail(h):
    """Bound sum_{t>h} t rho^t using rho = sqrt(3)/2 < 7/8."""
    x = Fraction(7, 8)
    return x ** (h + 1) * (h + 1 - h * x) / (1 - x)**2


def main():
    h = 300
    value = expected_extra(h)
    radius = tail(h)
    lower = Fraction(39617615241614, 10**14)
    upper = Fraction(39617615241617, 10**14)
    assert lower < value - radius
    assert value + radius < upper
    print("0.39617615241614 < limiting mean surplus < 0.39617615241617")


if __name__ == "__main__":
    main()
