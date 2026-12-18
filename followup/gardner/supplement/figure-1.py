"""Exact data and optional drawing for the stretched-parabola example.
Python 3.10+. With --draw, install reportlab and have pdftoppm on PATH.
"""
from fractions import Fraction
from math import gcd
from pathlib import Path
import sys


def values(q=12):
    for u in range(1, q+1):
        d = gcd(u, q)
        h, j = q//d, u//d
        x, y = q*u, u*u
        assert x*j == y*h and gcd(h, j) == 1
        assert (x//h)*j == y
        yield u, x, y, h, j, 1+(q*q)//h, Fraction(1, h)


def draw(rows):
    import subprocess
    from reportlab.pdfgen.canvas import Canvas
    from reportlab.lib.colors import HexColor
    z = Path(__file__).resolve().parent
    c = Canvas(str(z/'figure-1.pdf'), pagesize=(520, 222), invariant=1, pageCompression=1)
    c.setTitle("Figure 1. Primitive steps at a single pivot")
    c.setAuthor("OpenAI Codex")
    c.setLineCap(1)
    ink = '#152A42'
    muted = '#415570'
    grey = '#CBD7DF'
    blue = '#829BB2'
    teal = '#00696F'
    rust = '#A14B21'

    def put(x, y, s, size=9, color=muted, weight='Helvetica', anchor='left'):
        c.setFillColor(HexColor(color))
        c.setFont(weight, size)
        {'left': c.drawString, 'mid': c.drawCentredString, 'right': c.drawRightString}[anchor](x, y, s)

    def line(x1, y1, x2, y2, color=grey, width=0.5):
        c.setStrokeColor(HexColor(color))
        c.setLineWidth(width)
        c.line(x1, y1, x2, y2)

    def dot(x, y, r, fill, stroke='#FFFFFF', sw=0.55):
        c.setFillColor(HexColor(fill))
        c.setStrokeColor(HexColor(stroke))
        c.setLineWidth(sw)
        c.circle(x, y, r, stroke=1, fill=1)

    def col(u):
        return {5: rust, 6: teal}.get(u, blue)

    def panel(x, s, subtitle):
        put(x, 208, s, 11, ink, 'Helvetica-Bold')
        put(x, 194, subtitle, 9.2, muted)

    panel(2, 'A    Chords through the origin', 'The sites (12u, u²) on a 145 by 145 board')
    panel(255, 'B    Reciprocal height', 'Each bar has height gcd(12, u) / 12')
    line(238, 6, 238, 216, grey, 0.75)
    ox, oy = 31, 33
    for a in range(0, 145, 36):
        line(ox+a, oy, ox+a, oy+144)
        line(ox, oy+a, ox+144, oy+a)
        put(ox+a, oy-13, str(a), 8.5, anchor="mid")
        put(ox-6, oy+a-3, str(a), 8.5, anchor="right")
    put(ox+72, 4, 'Board coordinate x', 9, anchor='mid')
    c.saveState()
    c.translate(6.8, oy+72)
    c.rotate(90)
    put(0, 0, 'Board coordinate y', 9, anchor='mid')
    c.restoreState()
    c.setLineWidth(1.2)
    c.setStrokeColor(HexColor(ink))
    path = c.beginPath()
    path.moveTo(ox, oy)
    for i in range(1, 289):
        path.lineTo(ox+i/2, oy+(i/2)**2/144)
    c.drawPath(path)
    for u, x, y, h, j, count, w in rows:
        if u in (5,6):
            line(ox, oy, ox+144, oy+12*u, col(u), 1.35)
            put(ox+151, oy+12*u-3, f'u = {u}', 9.5, col(u), 'Helvetica-Bold')
    for u, x, y, h, j, count, w in rows:
        dot(ox+x, oy+y, 3.35 if u in (5,6) else 2.25, col(u) if u in (5,6) else ink)
    dot(ox, oy, 2.75, ink)

    a, b, height = 281, 33, 144
    for j, s in [(0,'0'),(3,'1/4'),(6,'1/2'),(9,'3/4'),(12,'1')]:
        line(a, b+12*j, a+228, b+12*j, grey)
        put(a-6, b+12*j-3, s, 8.5, anchor='right')
    for u, x, y, h, j, count, w in rows:
        xx = a+19*(u-.5)
        c.setFillColor(HexColor(col(u)))
        c.rect(xx-6, b, 12, float(w*height), fill=1, stroke=0)
        put(xx, b-13, str(u), 8.7, col(u) if u in (5,6) else muted, 'Helvetica-Bold' if u in (5,6) else 'Helvetica', 'mid')
    put(a+114, 4, 'Parameter u', 9, anchor='mid')
    for i in (5,6):
        x = a+11
        y = 157-15*(i-5)
        put(x, y, f'u = {i}      step ({rows[i-1][3]}, {rows[i-1][4]})', 9.5, col(i), 'Helvetica-Bold')
    c.showPage()
    c.save()
    subprocess.run(['pdftoppm','-singlefile','-scale-to','1850','-png','figure-1.pdf','figure-1'], cwd=z, check=True)


if __name__ == '__main__':
    data = list(values())
    print('u x y step_x step_y sites_on_line reciprocal_height')
    for row in data:
        print(*row)
    total = sum(row[-1] for row in data)
    assert total == Fraction(10, 3)
    print('Pivot total', total)
    if '--draw' in sys.argv:
        draw(data)
