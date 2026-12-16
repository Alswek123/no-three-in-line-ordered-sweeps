"""Vector drawings for Mesh.tex. Only this optional step needs ReportLab."""

from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from catalogue import a, b, q, sides, clipped, peel
from example import construct

navy = "#19334A"
teal = "#006A66"
gold = "#AC4D24"
red = "#AA3323"
mist = "#C0D2DA"
light = "#EEF5F8"


def coord(t):
    if isinstance(t, (int, float)):
        return t
    w = 4.576092348501398
    return (t.x + w * t.y + w * w * t.z) / t.d


def line(p, q, color=navy, width=0.6):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(width)
    c.line(*p, *q)


def shape(points, color, stroke=None, size=0.6):
    v = c.beginPath()
    v.moveTo(*points[0])
    for p in points[1:]:
        v.lineTo(*p)
    v.close()
    c.setLineWidth(size)
    if color:
        c.setFillColor(HexColor(color))
    if stroke:
        c.setStrokeColor(HexColor(stroke))
    c.drawPath(v, fill=int(color is not None), stroke=int(stroke is not None))


def text(x, y, s, size=9, col=navy, bold=False):
    c.setFont("Helvetica-Bold" if bold else "Helvetica", size)
    c.setFillColor(HexColor(col))
    c.drawCentredString(x, y, s)


def clip(poly, f):
    out = []
    for p, r in zip(poly, poly[1:] + poly[:1]):
        lo, hi = f(*p), f(*r)
        if lo >= 0:
            out.append(p)
        if (lo < 0) != (hi < 0):
            out.append(tuple(x + (y - x) * lo / (lo - hi) for x, y in zip(p, r)))
    return out


def panels():
    triangles, weights = construct(6)
    used = set(x for t in triangles for x in t)
    show = triangles[weights.index(max(weights))]
    for order, n in enumerate((4, 5, 6)):
        left, bottom, s = 11 + order * 184, 26, 162
        mid = left + s / 2

        def xy(x, y):
            return left + s * coord(x), bottom + s * coord(y)

        square = [(0, 0), (1, 0), (1, 1), (0, 1)]
        polys = []
        for (u, v), color, edge in zip(sides, ["#E1F3ED", "#FCECDF"], [teal, gold]):
            p = square
            for cond in (
                lambda x, y: x + y - coord(b),
                lambda x, y: coord(q) - x - y,
                lambda x, y: x - y - coord(u),
                lambda x, y: coord(v) - x + y,
            ):
                p = clip(p, cond)
            polys.append((p, edge))
            shape([xy(*pt) for pt in p], color)
        if n == 4:
            for p, _ in polys:
                shape([xy(*x) for x in clip(p, lambda x, y: x + y - 1.5)], "#DDA48B")
        for i in range(n + 1):
            color = navy if i in (0, n) else mist
            if n == 6 and i == 3:
                c.setDash(2, 3)
            line(xy(0, i / n), xy(1, i / n), color, 0.5)
            line(xy(i / n, 0), xy(i / n, 1), color, 0.5)
            c.setDash()
        for p, edge in polys:
            shape([xy(*pt) for pt in p], None, edge, 0.8)
        if n == 6:
            shape([xy(*pt) for pt in show], "#68B7AC", navy, 1.0)
        if n == 4:
            c.setDash(3, 1.5)
            line(xy(0.5, 1), xy(1, 0.5), red, 1.0)
            c.setDash()
        orig = clipped(n)
        groups, _ = peel(orig)
        for g, h in zip(orig, groups):
            for pt in g:
                x, y = xy(*pt)
                if n == 6 and pt not in used:
                    continue
                if pt in h:
                    c.setLineWidth(0.5)
                    c.setStrokeColor(HexColor("#FFFFFF"))
                    c.setFillColor(HexColor(navy))
                    c.circle(x, y, 2.25, fill=1, stroke=1)
                else:
                    for sign in (-1, 1):
                        line(
                            (x - 2.1, y - 2.1 * sign),
                            (x + 2.1, y + 2.1 * sign),
                            red,
                            1.55,
                        )
        text(mid, 201, ["Quarters", "Fifths", "Sixths"][order], 11, navy, True)
        desc = [
            "A gap above T + V = 3/2",
            "6 forced deletions",
            "One of 47 uniform triangles",
        ]
        text(mid, 8, desc[order], 9, teal if n == 6 else navy)


def hats():
    # A fixed triangle with projected vertex coordinates 0, 1/3, 1.
    for k in range(3):
        x0, y0 = 19 + k * 181, 18
        s, h = 147, 30

        def xy(x, y):
            return x0 + s * x, y0 + h * y

        def f(t):
            if k == 0:
                return 1.0
            if k == 1:
                return min(6 * t, 3 * (1 - t))
            if t < 1 / 3:
                return 9 * t * (2 - 4 * t)
            return 4.5 * (1 - t) ** 2

        for y in (1, 2):
            line(xy(0, y), xy(1, y), mist, 0.5)
            text(x0 - 7, y0 + h * y - 2.5, str(y), 7)
        pts = [xy(i / 240, f(i / 240)) for i in range(241)]
        shape([xy(0, 0), *pts, xy(1, 0)], ["#E1F3ED", "#E1F3ED", "#FBE5D7"][k])
        for y in (1, 2):
            line(xy(0, y), xy(1, y), mist, 0.4)
        c.setDash(2, 2)
        if k:
            line(xy(1 / 3, 0), xy(1 / 3, 2.26), navy, 0.55)
        c.setDash()
        line(xy(0, 0), xy(1.02, 0))
        line(xy(0, 0), xy(0, 2.4))
        for u, v in zip(pts, pts[1:]):
            line(u, v, gold if k == 2 else teal, 1.25)
        for t, lab in [(0, "0"), (1, "1")] + ([(1 / 3, "1/3")] if k else []):
            text(x0 + s * t, y0 - 11, lab, 8)
        text(
            x0 + s / 2,
            99,
            ["Uniform segment", "Uniform triangle", "Triangle marked at 0"][k],
            10,
            navy,
            True,
        )


if __name__ == "__main__":
    for title, height, name, draw in [
        ("Clipping three square grids", 216, "grids.pdf", panels),
        ("Projection densities", 113, "profiles.pdf", hats),
    ]:
        c = Canvas(name, pagesize=(552, height), invariant=1, pageCompression=1)
        c.setTitle(title)
        c.setAuthor("OpenAI Codex")
        c.setLineCap(1)
        c.setLineJoin(1)
        draw()
        c.showPage()
        c.save()
