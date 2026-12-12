"""Cross-check a Table 1 entry by forward counting of paths to each stop."""
from collections import Counter
from fractions import Fraction
from math import comb, sqrt


def forward(reds, blacks):
    # Compute only the optimal actions, using total additional gains and
    # the number of ordered suffixes. The zero-red boundary always stops.
    rows = [bytearray([1])*(blacks+1)]
    gain = [0]*(blacks+1)
    count = [1]*(blacks+1)
    for r in range(1, reds+1):
        stop = bytearray(blacks+1)
        gain[0] = r
        for b in range(1, blacks+1):
            draw = gain[b]+count[b]+gain[b-1]-count[b-1]
            count[b] += count[b-1]
            stop[b] = int(draw <= 0)
            gain[b] = max(draw, 0)
        rows.append(stop)
    # A stopped prefix represents all possible orderings of the suffix.
    live = [0]*(blacks+1)
    live[blacks] = 1
    distribution = Counter()
    for r in range(reds, -1, -1):
        for b in range(blacks, -1, -1):
            if rows[r][b]:
                if live[b]:
                    distribution[reds-blacks+b-r] += live[b]*comb(r+b,b)
                live[b] = 0
            elif b:
                live[b-1] += live[b]
    n = comb(reds+blacks,blacks)
    assert sum(distribution.values()) == n
    assert sum(x*f for x,f in distribution.items()) == gain[blacks]
    mean = Fraction(gain[blacks],n)
    def central(j):
        return sum(f*(x-mean)**j for x,f in distribution.items())/n
    variance = central(2)
    return float(central(3)/variance)/sqrt(float(variance))


if __name__ == "__main__":
    skew = forward(1440,1080)
    print(f"Forward count, U(1080,1440), skewness = {skew:.12f}")
    assert abs(skew - 1.644880311957) < 1e-10
