"""Generate the overview and individual figures from figures/decks.csv using standard Python."""
import csv
from math import log
from moments import predictions, standardized, ROOT

ink, muted, grid = "#132f41", "#4d6877", "#d9e4e6"
green, red = "#067368", "#b74734"
w, h = 1120, 488
parts = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" role="img" aria-labelledby="title description">',
         '<title id="title">Two limits for winnings in Shepp’s urn</title>',
         '<desc id="description">With 25 to 1,450 pairs, the variance per pair approaches 0.143039 and the added value of a red card approaches 70.55 cents. The horizontal axis is logarithmic.</desc>',
         '<rect width="100%" height="100%" rx="16" fill="#fafcfb"/>',
         '<g font-family="DejaVu Sans, Arial, sans-serif">']
add = parts.append


def label(x, y, text, size, color=ink, weight=400, anchor="start"):
    add(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-size="{size}" fill="{color}" font-weight="{weight}">{text}</text>')


def line(x1, y1, x2, y2, color=grid, stroke=1, dash=""):
    style = f' stroke-dasharray="{dash}"' if dash else ""
    add(f'<path d="M{x1:.2f} {y1:.2f} L{x2:.2f} {y2:.2f}" fill="none" stroke="{color}" stroke-width="{stroke}"{style}/>')


with (ROOT / "figures/decks.csv").open() as file:
    rows = [list(map(float, r)) for r in list(csv.reader(file))[1:] if int(r[0]) >= 25]

a, raw = predictions()
limits = (None, 2*(raw[2]-raw[1]**2), 100*a*a, standardized(raw)[0])
label(35, 44, "How deck size affects winnings", 27, weight=700)
line(703, 36, 738, 36, muted, 3)
label(749, 42, "Finite decks", 16, muted)
line(886, 36, 925, 36, muted, 2, "6 5")
label(936, 42, "Proved limit", 16, muted)
line(35, 66, 1085, 66)
line(559, 91, 559, 413)


def panel(x, col, title, low, high, ticks, color, fmt, width=473):
    left, right, top, bottom = x+75, x+width, 157, 371
    def X(n):
        return left+(right-left)*log(n/25)/log(1450/25)
    def Y(v):
        return bottom-(v-low)/(high-low)*(bottom-top)
    label(x, 105, title, 21, ink, 700)
    label(x, 133, "Limit  "+fmt.format(limits[col]), 17, color, 700)
    label(right, 133, "1,450 pairs   "+fmt.format(rows[-1][col]), 15, muted, 400, "end")
    for v in ticks:
        label(left-12, round(Y(v))+5, f"{v:.3f}" if col != 2 else f"{v:.0f}¢", 15, muted, 400, "end")
        line(left, Y(v), right, Y(v))
    for n in (25, 50, 100, 200, 400, 800, 1450):
        line(X(n), bottom, X(n), bottom+5, muted)
        label(round(X(n)), bottom+26, f"{n:,}", 14, muted, 400, "middle")
    line(left, bottom, right, bottom, muted)
    line(left, Y(limits[col]), right, Y(limits[col]), color, 2, "6 5")
    pts = " ".join(f"{X(row[0]):.2f},{Y(row[col]):.2f}" for row in rows)
    add(f'<polyline points="{pts}" stroke="{color}" stroke-width="3.3" stroke-linecap="round" stroke-linejoin="round" fill="none"/>')
    for n, *v in rows:
        if n in (25, 50, 100, 200, 400, 800, 1450):
            add(f'<circle cx="{X(n):.2f}" cy="{Y(v[col-1]):.2f}" r="4.6" fill="{color}" stroke="white" stroke-width="1.5"/>')


panel(35, 1, "Variance per pair ($²)", 0.1423, 0.1515, (.143, .145, .147, .149, .151), green, "{:.6f}")
panel(590, 2, "Gain from one extra red card", 70.2, 75.25, (71,72,73,74,75), red, "{:.2f}¢")
label(560, 442, "Starting pairs of red and black cards  ·  logarithmic scale", 17, ink, 700, "middle")
label(560, 469, "The solid lines connect exact finite-deck calculations at selected sizes.", 15, muted, 400, "middle")
add("</g></svg>")
(ROOT / "figures/convergence.svg").write_text("\n".join(parts)+"\n", encoding="utf-8")

# Use the same data and limits on the three individual reading pages.
def detail(filename, col, title, low, high, ticks, color, fmt):
    parts.clear()
    add('<svg xmlns="http://www.w3.org/2000/svg" width="840" height="420" viewBox="0 0 840 420" role="img" aria-labelledby="title description">')
    add(f'<title id="title">{title}</title>')
    add(f'<desc id="description">From 25 to 1,450 pairs on a logarithmic scale. The dashed line marks the limit, approximately {fmt.format(limits[col])}.</desc>')
    add('<rect width="100%" height="100%" rx="16" fill="#fafcfb"/>')
    add('<g transform="translate(0,-62)" font-family="DejaVu Sans, Arial, sans-serif">')
    panel(32, col, title, low, high, ticks, color, fmt, width=767)
    label(32, 448, "Starting pairs  ·  logarithmic scale", 16, muted)
    line(472, 442, 505, 442, color, 3)
    label(518, 448, "Finite decks", 16, muted)
    line(646, 442, 679, 442, color, 2, "6 5")
    label(692, 448, "Limit", 16, muted)
    add("</g></svg>")
    (ROOT / "figures" / filename).write_text("\n".join(parts)+"\n", encoding="utf-8")


detail("extra-red-card.svg", 2, "Expected gain from one extra red card",
       70.2, 75.25, (71,72,73,74,75), red, "{:.2f}¢")
detail("variance.svg", 1, "Variance per pair ($²)",
       0.1423, 0.1515, (.143, .145, .147, .149, .151), green, "{:.6f}")
detail("skewness.svg", 3, "Skewness of winnings from a balanced deck",
       0.008, 0.043, (.010, .020, .030, .040), "#4353a4", "{:.6f}")


# Premium above the guaranteed gain for decks with three reds per black.
def premiums(limit):
    from fractions import Fraction
    from math import comb
    total = list(range(limit + 1))
    for r in range(1, 3 * limit + 1):
        for b in range(1, limit + 1):
            total[b] = max((b-r)*comb(r+b,b), total[b]+total[b-1])
        if r % 3 == 0:
            b = r // 3
            value = Fraction(total[b], comb(4*b,b))
            bound = Fraction(b, 2*b+2)
            assert 0 < value <= bound < Fraction(1, 2)
            yield b, value, bound


sample = list(premiums(128))
assert sample[0][1] == 1/4
with (ROOT / 'figures/majority.csv').open('w', encoding='utf-8', newline='') as f:
    data = csv.writer(f, lineterminator='\n')
    data.writerow(('black', 'red', 'surplus_numerator', 'surplus_denominator',
                   'premium_dollars', 'upper_bound_dollars'))
    for b, value, bound in sample:
        data.writerow((b, 3*b, value.numerator, value.denominator,
                       f'{float(value):.12f}', f'{float(bound):.12f}'))

parts.clear()
add('<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="510" viewBox="0 0 1120 510" role="img" aria-labelledby="title description">')
add('<title id="title">Three reds for each black card</title>')
add('<desc id="description">The exact gain over playing to the end approaches 39.62 cents. A finite bound stays below 50 cents, excluding a smooth extrapolation of 58.91 cents.</desc>')
add('<rect width="100%" height="100%" rx="16" fill="#fafcfb"/>')
add('<g font-family="DejaVu Sans, Arial, sans-serif">')
label(35, 44, 'What is the option to stop worth?', 28, weight=700)
label(35, 75, 'Extra winnings above playing to the end, with three red cards for each black card.', 18, muted)


def xaxis(b):
    return 92 + 710 * log(b)/log(128)


def yaxis(cents):
    return 400 - (float(cents)-20)*7


for v in (20, 30, 40, 50, 60):
    y = yaxis(v)
    label(74, y+6, f'{v}¢', 17, muted, anchor='end')
    line(92, y, 802, y)
for b in (1, 2, 4, 8, 16, 32, 64, 128):
    x = xaxis(b)
    line(x, 400, x, 406, muted)
    label(x, 429, str(b), 17, muted, anchor='middle')
for i, color in [(2, '#4353a4'), (1, green)]:
    path = ' '.join(f'{xaxis(s[0]):.2f},{yaxis(100*s[i]):.2f}' for s in sample)
    add(f'<polyline points="{path}" stroke="{color}" stroke-width="3.2" fill="none" stroke-linejoin="round"/>')
    for s in sample:
        if s[0] & (s[0]-1) == 0:
            add(f'<circle cx="{xaxis(s[0]):.2f}" cy="{yaxis(100*s[i]):.2f}" r="4.7" fill="{color}" stroke="white" stroke-width="1.3"/>')
v = 200*(1-a*a)
line(92, yaxis(v), 802, yaxis(v), red, 2.5, '7 5')
for y, color, name, value in [(yaxis(v), red, 'Smooth extrapolation', f'{v:.2f}¢'),
                             (yaxis(50), '#4353a4', 'Proved upper bound', 'Stays below 50¢'),
                             (yaxis(39.62), green, 'Exact finite decks', 'Limit ≈ 39.62¢')]:
    label(832, y+2, name, 18, color, 700)
    label(832, y+26, value, 17, muted)
label(447, 473, 'Black cards  ·  logarithmic scale', 18, ink, 700, 'middle')
add('</g></svg>')
(ROOT / 'figures/majority.svg').write_text('\n'.join(parts)+'\n', encoding='utf-8')
