"""Vector figures for the two-interval paper. Only this file needs ReportLab."""

from fractions import Fraction
from math import sqrt

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

from construct import solve

navy = "#132C44"
muted = "#496478"
line = "#B3C7D0"
left = "#167876"
right = "#3E638E"
red = "#A6442F"
gold = "#BE5B25"


def pen(c, color, w=1):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)


def text(c, x, y, v, sz=10, color=navy, pos="left", font="Helvetica"):
    c.setFillColor(HexColor(color))
    c.setFont(font, sz)
    {"left": c.drawString, "right": c.drawRightString, "center": c.drawCentredString}[pos](
        x, y, v
    )


def target(t):
    d = sqrt(1 + 1 / (12 * t * (1 - t)))
    l = 0.5 - (1 - t) * d
    r = 0.5 + t * d
    return l - t, l + t, r - 1 + t, r + 1 - t


def bars():
    c = Canvas("ranges.pdf", pagesize=(480, 115), invariant=1)
    c.setTitle("Four pairs of intervals with the same three moments")
    c.setAuthor("OpenAI Codex")

    def coord(x):
        return 85 + (x + 1) * 107

    for z in range(-2, 5):
        k = coord(z / 2)
        pen(c, line if z % 2 == 0 else "#E0EAF0", 0.65)
        c.line(k, 19, k, 109)
        text(c, k, 6, ("%g" % (z / 2)), 9, muted, "center")
    for j, (t, label) in enumerate(
        [(0.075, "3/40"), (0.1, "1/10"), (0.25, "1/4"), (0.5, "1/2")]
    ):
        y = 98 - j * 23
        text(c, 69, y - 3.3, "t = " + label, 10, navy, "right")
        a, b, d, e = target(t)
        for l, h, col in [(a, b, left), (d, e, right)]:
            c.setFillColor(HexColor(col))
            c.rect(coord(l), y - 4, coord(h) - coord(l), 8, stroke=0, fill=1)
        text(
            c, 421, y - 3.3, "excluded" if not j else "attained", 9.5, red if not j else left
        )
    c.save()


def pictures():
    c = Canvas("examples.pdf", pagesize=(480, 182), invariant=1)
    c.setAuthor("OpenAI Codex")
    c.setTitle("Three explicit couplings")
    c.setLineCap(1)
    for i, t in enumerate([Fraction(1, 10), Fraction(1, 4), Fraction(1, 2)]):
        k, ends, pts, edges, masses, n = solve(t)
        x0 = 10 + i * 163
        y0 = 14
        w = 139

        def xy(x, y):
            return x0 + w * x, y0 + w * y

        p = [xy(float(u.decimal()), float(v.decimal())) for u, v, _, _ in pts]
        m = [float(a.decimal()) for a in masses]
        text(
            c,
            x0 + w / 2,
            y0 + w + 13,
            "t = %s    /    %d links" % (t, len(edges)),
            10,
            navy,
            "center",
            "Helvetica-Bold",
        )
        c.setFillColor(HexColor("#F4F8F9"))
        pen(c, muted, 0.7)
        c.rect(x0, y0, w, w, fill=1)
        pen(c, line, 0.5)
        for j in [0.25, 0.5, 0.75]:
            c.line(*xy(0, j), *xy(1, j))
            c.line(*xy(j, 0), *xy(j, 1))
        if not i:
            c.setFillColor(HexColor("#FAEBDD"))
            c.rect(*p[-6], w * 0.2, w * 0.2, fill=1, stroke=0)
        for j in sorted(range(len(m)), key=lambda z: m[z]):
            a, b = edges[j]
            col = gold if not i and j >= len(m) - 3 else left
            pen(c, col, 0.35 + 7 * m[j] ** 0.77)
            c.line(*p[a], *p[b])
        for x, y in p:
            c.setFillColor(HexColor(navy))
            pen(c, "#FFFFFF", 0.45)
            c.circle(x, y, 1.64, fill=1, stroke=1)
        text(c, x0 - 2, y0 - 10, "0", 8.5, muted, "right")
        text(c, x0 + w, y0 - 10, "1", 8.5, muted, "center")
        text(c, x0 - 4, y0 + w - 1, "1", 8.5, muted, "right")
    c.save()


if __name__ == "__main__":
    bars()
    pictures()
