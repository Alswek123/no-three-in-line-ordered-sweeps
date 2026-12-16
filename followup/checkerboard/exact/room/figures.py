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
    c.setTitle('The checkerboard contact sets')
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



from verify import K, a, b, q, zero, one, polygon, hull, enc, S
from itertools import product


def decimal(z):
    return enc(z)/S


orig = [hull(polygon([zero, one], [zero, one], l, r))
        for l, r in [(-a, -b), (b, q)]]
cuts = [sorted(set(t)) for t in zip(*sum(orig, []))]
dots = [polygon(*cuts, l, r) for l, r in [(-a, -b), (b, q)]]
m = decimal(1/(a + 4*b + 2))
h = 2*m*decimal(b)
L = 2*(m+h)
M = m+2*h
G = L-m*decimal(q)
F, E = L-h/2, L+h/2
ga = (G*G-15*h*h/4)/(2*G-4*h)
de = 2*ga-G
om = 2*L*L-3*ga*L+G*de
central = [(1,-1),(1,-.5),(-.5,1),(-1,1),(-1,.5),(.5,-1)]


def pair(p):
    return tuple(map(decimal, p))


def contacts():
    start('Contact.pdf', 204)
    def left(x, y):
        return 110+91*x, 99+91*y
    poly([left(1,0), left(0,1), left(-1,0), left(0,-1)], bg, ash)
    line(*left(-1,0), *left(1,0), ash)
    line(*left(0,-1), *left(0,1), ash)
    for i, j in product([-1,1], repeat=2):
        for p, fill, col in zip(orig, [sea, '#d8f0ee'], [teal, teal]):
            a1 = [(i*(L-m*x), j*m*y) for x,y in map(pair,p)]
            for ordered in (a1, [(y,x) for x,y in a1]):
                poly([left(x,y) for x,y in ordered], fill, col, 0.8)
        poly([left(i*(L/2+h*x), j*(L/2+h*y)) for x,y in central], apr, rust, .85)
    lab(210,96,'R',10,slate)
    lab(119,191,'S',10,slate)
    line(236,13,236,188,ash)
    def right(x,y):
        return 258+241*x, 34+298*y
    poly([right(0,0),right(1,0),right(.5,.5)],bg,ash)
    for p, fill in zip(orig,[sea,'#d8f0ee']):
        poly([right(L-m*x,m*y) for x,y in map(pair,p)],fill,teal,1.1)
    half = [(M,m),(M,L+h/2-M),(L/2+h/4,L/2+h/4),
            (L/2-h/4,L/2-h/4),(L-h/2-m,m)]
    poly([right(x,y) for x,y in half],apr,rust,1.15)
    lab(255,26,'0',9,slate)
    for x,sym in [(M,'M'),(L,'L'),(1,'1')]:
        line(*right(x,0),*right(x,-.012),slate)
        lab(right(x,0)[0],21,sym,9,slate)
    line(*right(0,m),*right(.365,m),ash,.7,True)
    lab(248,34+298*m-3,'m',9,slate)
    lab(505,24,'r',10,navy)
    lab(254,182,'s',10,navy)
    line(326,177,354,151,rust,.9)
    lab(263,178,'Linear',10,rust,True,'l')
    lab(415,153,'Quadratic',10,teal,True,'l')
    line(433,149,405,107,teal,.9)
    line(437,149,421,59,teal,.9)
    lab(112,0,'Four orientations and their reflections',10,navy,True)
    lab(379,0,'After taking absolute values and sorting',10,navy,True)
    c.save()


def grid():
    start('Corners.pdf', 193)
    for j in range(3):
        def screen(pt):
            x,y=pair(pt)
            return 15+j*174+141*x, 29+141*y
        poly([screen(pt) for pt in [(zero,zero),(zero,one),(one,one),(one,zero)]],
             bg,ash,.95)
        for p, fill in zip(orig,[sea,apr]):
            poly(list(map(screen,p)),fill,None)
        if j:
            for x in cuts[0]:
                line(*screen((x,zero)),*screen((x,one)),slate,.48)
            for y in cuts[1]:
                line(*screen((zero,y)),*screen((one,y)),slate,.48)
        for p, pts, col in zip(orig, dots, [teal,rust]):
            poly(list(map(screen,p)),None,col,1.25)
            if j == 2:
                for z in pts:
                    dot(*screen(z),navy,1.75)
            for z in p:
                dot(*screen(z),col,2.65)
        lab(86+j*174,5,['Five and four corners','Seven lines per axis','24 and 23 points'][j],10.5,navy,True)
        lab(10+j*174,177,'V',9,slate)
        lab(158+j*174,17,'T',9,slate)
    c.save()


def prices():
    start('Prices.pdf',133)
    def D(t):
        x=t-L/2
        y=3*L*L/4-ga*L+h*(ga-h)-(L-ga)*x
        return 0 if t>=L else (y if abs(x)<=h else y+ga*abs(x)-x*x-h*(ga-h))/om
    def H(t):
        return 0 if t<=G else ((t-G)*(t-de)+max(0,(t-F)*(E-t)))/(2*om)
    for i, (func, knots, labels) in enumerate([(D,[0,m,M,L,1],['0','m','M','L','1']),
                                                (H,[0,G,F,E,1],['0','G','F','E','1'])]):
        def pos(x,y):
            return 14+i*264+224*x,20+151*y
        line(*pos(0,0),*pos(1,0),ash)
        line(*pos(0,0),*pos(0,.63),ash)
        for x,z in zip(knots,labels):
            lab(pos(x,0)[0],7,z,9.5,slate)
            line(*pos(x,-.013),*pos(x,func(x)),ash,.8,True)
        for j,(l,u) in enumerate(zip(knots,knots[1:])):
            col=([teal,rust,teal,slate] if i==0 else [slate,teal,rust,teal])[j]
            for h1 in range(60):
                t=l+(u-l)*h1/60
                y=l+(u-l)*(h1+1)/60
                line(*pos(t,func(t)),*pos(y,func(y)),col,1.8)
        lab(140+260*i,100 if i==0 else 105,
            ['D   Diagonal price','H   Axial price'][i],11,navy,True)
    c.save()


if __name__ == '__main__':
    contacts()
    grid()
    prices()
