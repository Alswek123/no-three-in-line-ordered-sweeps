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
    c.setTitle('Finite checkerboard pricing')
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




m = .3307010648507455
h = .06350478436770658
L = 2*(m+h)
M = m+2*h
G = 1-m-L/2
F, E = L-h/2, L+h/2


def region(R,S):
    r,s = max(abs(R),abs(S)),min(abs(R),abs(S))
    t,d = r+s,r-s
    if m<=s<=r<=M and F<=t<=E:
        return 1
    if M<=r<=L and s<=m and G<=d<=F and (G<=t<=F or E<=t<=1):
        return 2
    return 0


def grid():
    start('Grid.pdf',177)
    n = 55
    for k in range(3):
        def pt(i,j):
            return 14+k*174+2.65*i, 22+2.65*j
        for i in range(n):
            for j in range(i%2,n,2):
                R=(i+j+1-n)/n
                S=(i-j)/n
                z=region(R,S)
                edge = (min(abs(abs(x)-v) for x in (R,S) for v in (m,M,L))<1/n or
                        min(abs(abs(x)-v) for x in (R+S,R-S) for v in (G,F,E))<1/n)
                marker = ash if not z else (rust if z==1 else teal)
                if k==1:
                    marker = (rust if edge else (teal if z else ash))
                if k==2:
                    marker = (teal if z and not edge else ash)
                dot(*pt(i,j),marker,1.28 if marker!=ash else .55)
        lab(86+k*174,3,['Contact polygons', 'Levels near the breaks', 'Retained contact sites'][k],10.5,navy,True)
    c.save()


def crossing():
    start('Crossing.pdf',146)
    for i in range(2):
        x0=8+260*i
        line(x0+8,23,x0+230,23)
        xj=119 if not i else 137
        cuts=[19,54,89,124,159,194,229]
        for x in cuts:
            line(x0+x,23,x0+x,120,ash,.7,True)
        for sign in [-1,1]:
            def f(x):
                return 78+(x-119)*(-.17)+sign*(x-xj)*.22
            col = teal if sign<0 else rust
            line(x0+12,f(12),x0+232,f(232),col,.65)
            xl,xr=(12,xj) if sign<0 else (xj,232)
            line(x0+xl,f(xl),x0+xr,f(xr),col,2.3)
            for x in cuts:
                if xl<=x<=xr:
                    dot(x0+x,f(x),col,3.15)
        line(x0+xj,21,x0+xj,79,navy,.75,True)
        lab(x0+123,1,['Before perturbation','After perturbation'][i],10.5,navy,True)
        lab(x0+123,132,['At level 124 the right branch wins',
                       'That level now uses the left branch'][i],9.8,slate)
        lab(x0+124,14,'124',7.8,slate)
    c.save()


if __name__=='__main__':
    grid()
    crossing()
