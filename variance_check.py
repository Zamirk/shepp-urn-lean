"""Exact balanced-deck checks for optimal play, stopping on ties."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import comb, erf, exp, pi, sqrt

@lru_cache(None)
def value(r, b):
    """Unshifted expected additional profit, computed with rational arithmetic."""
    if not r or not b:
        return Fraction(r)
    draw = (r * (1 + value(r-1, b)) + b * (value(r, b-1) - 1)) / (r+b)
    return max(0, draw)

def h(r, b):
    """Independent binomial formula for the comparison function."""
    return 1 + Fraction(2 * sum(comb(r+b, j) for j in range(b)), comb(r+b, b))

def enumerate_small(limit=10):
    total = 0
    variances = {}
    for m in range(1, limit+1):
        stops = Counter()
        for positions in combinations(range(2*m), m):
            reds = set(positions)
            r = b = m
            for i in range(2*m):
                if not value(r, b):
                    break
                if i in reds:
                    r -= 1
                else:
                    b -= 1
            stops[r, b] += 1
        count = comb(2*m, m)
        assert sum(stops.values()) == count
        total += count
        first = second = mean = square = 0
        for (r, b), size in stops.items():
            x, t = b-r, r+b
            assert 0 <= x and x*x <= 16*t and t < 2*m
            first += size*h(r, b)
            second += size*(t + x*h(r, b))
            mean += size*x
            square += size*x*x
        assert first == count*h(m, m) and second == count*2*m
        assert Fraction(mean, count) == value(m, m)
        variances[m] = Fraction(square, count) - value(m, m)**2
    print(f"Stopped identities and bounds passed for {total:,} decks, 1 to {limit} pairs.")
    return variances

def check(ns=(1, 25, 100, 400, 1000, 1450)):
    small = enumerate_small()
    lo, hi = 0.0, 1.0
    for _ in range(60):
        a = (lo + hi) / 2
        if (1-a*a)*sqrt(pi/2)*exp(a*a/2)*(1+erf(a/sqrt(2))) > a:
            lo = a
        else:
            hi = a
    lam = 1-a*a
    print(f"Predicted limiting variance per pair = {2*a*a*lam-pi*lam**2:.12f}")
    # C counts equally probable colour strings. P and Q sum the final
    # black surplus and its square over them. At r=0 we stop immediately.
    n = max(max(ns), max(small))
    C = [1]*(n+1)
    P = list(range(n+1))
    Q = [b*b for b in P]
    print("pairs   variance / pairs")
    for r in range(1, n+1):
        for b in range(1, n+1):
            C[b] += C[b-1]
            stop = (b-r)*C[b]
            if P[b]+P[b-1] > stop:
                P[b] += P[b-1]
                Q[b] += Q[b-1]
            else:
                P[b], Q[b] = stop, (b-r)*stop
        if r in ns or r in small:
            assert C[r] == comb(2*r, r)
            var = Fraction(Q[r],C[r])-Fraction(P[r],C[r])**2
            if r in small:
                assert var == small[r]
            if r in ns:
                print(f"{r:5d}   {float(var/r):.12f}")
if __name__ == "__main__":
    check()
