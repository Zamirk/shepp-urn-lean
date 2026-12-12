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
