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
    c.setTitle('The error in fractional checkerboard optima')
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




from waves import dec, fl, phase, value, alpha, weights, c as slope, h, L
from partition import area, triangle, grid, cut


def num(q):
    return float(dec(q,14))


def points():
    start('Cloud.pdf',174)
    for col,(label,n0,e) in enumerate([('Even',10000,0),('Odd, fat',10001,0),('Odd, thin',10001,1)]):
        x0,y0=26+170*col,24
        lab(x0+70,157,label,12,navy,True)
        def xy(r,w):
            return x0+140*r,y0+30*(w+3.2)
        for z in (-3,-2,-1,0):
            line(*xy(0,z),*xy(1,z),rust if z==0 else ash,.8 if z==0 else .45)
            if col==0:
                lab(x0-6,xy(0,z)[1]-3,str(z),9,slate,False,'r')
        for n in range(n0,n0+1800,2):
            y=n*L/2
            w=num(value(-n*h/2,y,n%4,e))
            dot(*xy(num(y-fl(y)),w),rust if w>0 else teal,.87 if w<=0 else 1.65)
        for z,s in [(0,'0'),(.5,'1/2'),(1,'1')]:
            lab(xy(z,0)[0],y0-12,s,9,slate)
            line(xy(z,0)[0],y0-2,xy(z,0)[0],y0,slate)
        line(x0,y0,x0+140,y0,slate)
    c.save()


def phases():
    start('Torus.pdf',175)
    from functools import lru_cache
    from partition import K, quad, sub
    @lru_cache(None)
    def f(p):
        return value(*p,1,0)
    @lru_cache(None)
    def g(p):
        return value(*p,1,1)
    polys,total=grid(1,1,True)
    def show(i):
        x0=18+263*i
        y0=26
        def xy(q):
            return (x0+58*num(q[0]),y0+58*num(q[1]))
        def region(ps,color):
            poly([xy(q) for q in ps],color,color,.2)
        c.setFillColor(co(bg if not i else pale))
        c.rect(x0,y0,232,116,fill=1,stroke=0)
        if i:
            for p in polys:
                t=tuple(g(q)-f(q) for q in p)
                if max(t)>0:
                    region(p if min(t)>=0 else cut(p,t)[1],teal)
        else:
            # Affine interpolation on subdivisions that meet a visible contour.
            # This is only a drawing. The area bounds in partition.py are exact.
            def piece(t,fun,color,depth):
                vals=tuple(fun(p) for p in t)
                if max(vals)<=0:
                    return
                a,b,d=t
                if depth==0 or min(vals)>max(quad(sub(p,q)) for p,q in ((a,b),(a,d),(b,d)))/3:
                    region(t if min(vals)>=0 else cut(t,vals)[1],color)
                    return
                def mid(s,t):
                    return ((s[0]+t[0])/2,(s[1]+t[1])/2)
                A,B,D=mid(b,d),mid(a,d),mid(a,b)
                for v in ((a,D,B),(D,b,A),(B,A,d),(A,B,D)):
                    piece(v,fun,color,depth-1)
            for cell in polys:
                for t in triangle(cell):
                    piece(t,f,rust,3)
                    piece(t,g,teal,3)
        for j in (0,1,2,3,4):
            line(x0+j*58,y0,x0+j*58,y0+116,ash,.55)
            lab(x0+j*58,y0-12,str(j),9,slate)
        for j in (0,1,2):
            line(x0,y0+j*58,x0+232,y0+j*58,ash,.55)
            lab(x0-5,y0+j*58-3,str(j),9,slate,False,'r')
        lab(x0+116,y0+129,['Above the limiting line','Thin beats fat'][i],12,navy,True)
    show(0)
    show(1)
    c.save()


def crossing():
    start('Knot.pdf',137)
    def xy(x,y):
        return 123+48*x,26+39*y
    lab(122,120,'A moving break',12,navy,True)
    line(*xy(-1.9,0),*xy(2.1,0),slate)
    line(*xy(-1.9,0),*xy(0,0),teal,2)
    line(*xy(0,0),*xy(1.95,1.95),teal,2)
    line(*xy(-.69,0),*xy(1.25,1.94),rust,1.8)
    poly([xy(-.69,0),xy(0,0),xy(0,.69)],apr,rust,.8)
    for k in [-1.69,-.69,.31,1.31]:
        p,q=xy(k,0)
        line(p,q-4,p,q+4,slate)
    dot(*xy(-.69,0),rust)
    dot(*xy(0,0),teal)
    lab(125,10,'X',10,teal,True)
    lab(89,10,'tie',10,rust,True)
    lab(86,92,'added area',10,rust)
    line(89,88,110,43,rust,.7)
    line(258,8,258,127,ash)
    def xy(x,y):
        return 374+66*x,32+35*y
    lab(391,120,'Cost at one pair of breaks',12,navy,True)
    t=.28
    def F(q):
        a=(t-q)%1
        return q*q-a*a+a-1/6
    knots=[-1.40,t-1,t,t+1,1.35]
    for a,b in zip(knots,knots[1:]):
        line(*xy(a,F(a)),*xy(b,F(b)),teal,1.9)
    line(*xy(-1.4,0),*xy(1.6,0),slate,.65)
    for x in knots[1:-1]:
        dot(*xy(x,F(x)),rust if x==t else teal,2.5)
    lab(xy(t,0)[0],9,'minimum',10,rust,True)
    lab(474,19,'jump',9,slate)
    c.save()


def census_plot():
    start('Eight.pdf',150)
    wins=[(5,1),(189,0),(293,0),(397,0),(501,0),(709,0),(865,1),(931,1)]
    lab(15,128,'Every crossing through side 1000',13,navy,True,'l')
    for j in [0,1]:
        y0=87-47*j
        line(72,y0,503,y0,ash,1.3)
        lab(55,y0-3,('Fat','Thin')[j],10,slate,True,'r')
        color=rust if not j else teal
        for n,e in wins:
            if e!=j:
                continue
            x=72+431*n/1000
            dot(x,y0,color,3.5)
            lab(x,y0+9,str(n),10,color,True)
    for n in range(0,1001,200):
        x=72+431*n/1000
        lab(x,9,str(n),9,slate)
        line(x,20,x,23,slate)
    c.save()


if __name__=='__main__':
    points()
    phases()
    crossing()
    census_plot()
