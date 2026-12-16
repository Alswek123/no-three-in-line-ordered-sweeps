"""Draw the figures only. Requires ReportLab."""
from math import sqrt
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor as co

navy, teal, rust = '#132b45', '#006865', '#a64725'
ash, slate = '#d2dfdf', '#40566a'
pale, sea, apr, bg = '#eff6f5', '#adddd3', '#f5d6be', '#f6f8fa'


def start(path, h):
    global c
    c = Canvas(path, pagesize=(520, h), invariant=True)
    c.setTitle('Uniform triangles')
    c.setAuthor('OpenAI Codex')
    c.setLineJoin(1)
    c.setLineCap(1)


def lab(x, y, s, size=10, col=navy, bold=False, align='c'):
    c.setFont('Helvetica-Bold' if bold else 'Helvetica', size)
    c.setFillColor(co(col))
    {'c': c.drawCentredString, 'l': c.drawString, 'r': c.drawRightString}[align](x, y, s)


def line(x, y, X, Y, col=ash, lw=0.8, dash=False):
    c.setLineWidth(lw)
    c.setStrokeColor(co(col))
    c.setDash([3, 3] if dash else [])
    c.line(x, y, X, Y)
    c.setDash([])


def poly(v, fill, stroke, lw=1.3):
    p = c.beginPath()
    p.moveTo(*v[0])
    for u in v[1:]:
        p.lineTo(*u)
    p.close()
    c.setFillColor(co(fill or '#ffffff'))
    c.setStrokeColor(co(stroke or '#ffffff'))
    c.setLineWidth(lw)
    c.drawPath(p, stroke=int(bool(stroke)), fill=int(bool(fill)))


def dot(x, y, col=navy, r=2.3):
    c.setFillColor(co(col))
    c.circle(x, y, r, fill=1, stroke=0)


def tag(i, x, y, dx, dy, col=navy):
    dot(x, y, col)
    lab(x+dx, y+dy-3.2, str(i), 10, col, True)


def types():
    from itertools import combinations
    start('Types.pdf',129)
    ids=list(combinations(range(1,6),2))
    for j,(a,b) in enumerate(ids):
        x=63+j*45
        shared=(a,b)==(2,4)
        lab(x,117,f'{a}{b}',10,rust if shared else slate,shared)
        for i in range(1,6):
            y=123-21*i
            focus=i in (2,4)
            if j==0:
                lab(32,y-3,f'Type {i}',9.5,teal if focus else slate,focus,'r')
            inside=i in (a,b)
            fill=apr if shared else (pale if focus else bg)
            poly([(x-21,y-9),(x+21,y-9),(x+21,y+9),(x-21,y+9)],fill,None)
            if inside:dot(x,y,rust if shared else (teal if focus else slate),4)
    c.save()


if __name__ == '__main__':
    types()
