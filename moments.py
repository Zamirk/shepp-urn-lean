"""Reproduce the graphs and the numerical tests for Voepel's Problem 3.1.

Use only the Python standard library. The Bellman comparisons and every
finite raw moment are exact integers or fractions. The normal root,
limiting balanced moments, standardized decimals and chart use floats.
"""
from fractions import Fraction as Q
from math import comb, erf, exp, factorial, pi, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SIZES = sorted({round(10 * 145 ** (i/90)) for i in range(91)} |
               {1, 5, 10, 25, 50, 100, 120, 200, 400, 800, 1000, 1450})
BIASES = [(1, 3, 750), (1, 2, 1400)]
# Indexed by negative, positive counts. Table 1, Voepel (2017), p. 4.
REFERENCE = {
    (120, 120): (0.024085, 1.547509, 0.142672),
    (1450, 1450): (0.033575, 1.540495, 0.174673),
    (480, 1440): (1.859808, 6.676403, 25.322562),
    (725, 1450): (1.727688, 6.314074, 23.161534),
    (960, 1440): (1.680557, 6.136094, 21.834381),
    (1080, 1440): (1.648803, 5.914477, 20.400577),
}


def standardized(raw):
    def central(j):
        return sum(comb(j, k)*(-raw[1])**(j-k)*raw[k] for k in range(j+1))
    v = float(central(2))
    assert v > 0
    return tuple(float(central(j))/v**(j/2) for j in (3, 4, 5))


def normal(z):
    f = [0, sqrt(pi/2)*exp(z*z/2)*(1+erf(z/sqrt(2)))]
    f.append(1+z*f[1])
    for j in range(2, 5):
        f.append(z*f[j]+(j-1)*f[j-1])
    return f


def predictions():
    lo, hi = 0., 1.
    for _ in range(60):
        a = (lo+hi)/2
        if (1-a*a)*normal(a)[1] > a:
            lo = a
        else:
            hi = a
    y = [1]+[a**j*normal(0)[j]/normal(a)[j] for j in range(1, 6)]
    return a, y


def powers(t, x, order):
    """Polynomial form of the harmonic integral, for testing local identities."""
    b = (t+x)//2
    h = 1+Q(2*sum(comb(t, i) for i in range(b)), comb(t, b))
    v = [1, h, x*h+t+1]
    for j in range(2, order):
        v.append(x*v[j]+(j-1)*(t+j)*v[j-1])
    return v


def check_harmonic(order=9):
    for t in range(25):
        for b in range(t+1):
            r, x = t-b, 2*b-t
            v = powers(t, x, order)
            for j in range(1, order+1):
                # Exact beta integral after expanding (1+u)^b.
                integral = sum(Q(comb(b, i), (j+i)*comb(r+j+i, r)) for i in range(b+1))
                assert v[j] == Q(factorial(t+j), factorial(t))*integral
            if r:
                red = powers(t-1, x+1, order)
                black = powers(t-1, x-1, order) if b else [0]*len(v)
                assert all(t*u == r*w+b*z for u,w,z in zip(v,red,black))


def finite():
    # A[j][b] sums the jth power of the stopped black surplus for all
    # orderings with r reds and b blacks. Row zero stops immediately.
    n = max(SIZES)
    A = [[b**j for b in range(n+1)] for j in range(6)]
    count, mean = A[:2]
    targets = set(REFERENCE) | {(i,i) for i in SIZES} | {(i,i+1) for i in SIZES}
    raw = {}
    mixtures = {}
    weights = {}
    for k, d, length in BIASES:
        mixtures[k,d] = [0]*6
        weights[length] = (k,d,[k**b*d**(length-b) for b in range(length+1)])
    for r in range(n+2):
        if r:
            for b in range(1, n+1):
                count[b] += count[b-1]
                x = b-r
                if x*count[b] >= mean[b]+mean[b-1]:
                    for j in range(1, 6):
                        A[j][b] = count[b]*x**j
                else:
                    for col in A[1:]:
                        col[b] += col[b-1]
        for b in (r, r-1):
            if (b,r) in targets:
                raw[b,r] = [Q(row[b],count[b]) for row in A]
        for b, rr in REFERENCE:
            if rr == r:
                raw[b,r] = [Q(row[b],count[b]) for row in A]
        for length,(k,d,w) in weights.items():
            b = length-r
            if b >= 0:
                for j in range(6):
                    mixtures[k,d][j] += w[b]*A[j][b]
    for k,d,length in BIASES:
        mixtures[k,d] = [Q(v,(k+d)**length) for v in mixtures[k,d]]
        assert mixtures[k,d][0] == 1
    return raw, mixtures


def main():
    check_harmonic()
    print("Integral and harmonic identities passed through order 9 for t <= 24.")
    raw, mixed = finite()
    a, y = predictions()
    print("Standardized moments of orders 3, 4, 5")
    for pair, row in REFERENCE.items():
        vals = standardized(raw[pair])
        if pair == (1080, 1440):
            # Preserve the printed number above. forward_check.py also tests it.
            print("Table 1 prints 1.648803 for the following skewness. Two counts give 1.644880.")
            assert abs(vals[0] - 1.644880311957) < 1e-10
            row = (1.644880, *row[1:])
        assert all(abs(u-v)<0.00000051 for u,v in zip(vals,row)), (pair,vals)
        print("Table 1", pair, " ".join(f"{u:.6f}" for u in vals))
    print("Equal counts, limit", " ".join(f"{u:.9f}" for u in standardized(y)))
    for k,d,t in BIASES:
        rho = 2*sqrt(k*d)/(k+d)
        tail = (t+1)**5*rho**(t+1)/(1-rho*((t+2)/(t+1))**5)
        print(f"Ratio {k}:{d}, prefix {t}", " ".join(f"{u:.9f}" for u in standardized(mixed[k,d])),
              f"raw tail bound {tail:.2e}")
    v = 2*(y[2]-y[1]**2)
    assert 0.143038 < v < 0.143040
    assert 0.70547 < a*a < 0.70548
    data = ["pairs,variance_per_pair,gain_cents,skewness,kurtosis,standardized_fifth"]
    for m in SIZES:
        z = raw[m,m]
        gain = 100*(1+raw[m,m+1][1]-z[1])
        row = [(z[2]-z[1]**2)/m,gain,*standardized(z)]
        data.append(str(m)+","+",".join(f"{float(x):.9f}" for x in row))
    (ROOT/"figures"/"decks.csv").write_text("\n".join(data)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
