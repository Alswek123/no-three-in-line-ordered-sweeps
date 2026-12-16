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


def hexes():
    start('Hexes.pdf', 176)
    for j, title in enumerate(('Two neighbouring edges', 'One full edge', 'No full edge')):
        ox, oy = (87+173*j), 88
        # The projection to the x,y-coordinate plane of the equal-radius case.
        P = [(ox+51*x, oy+51*y) for x, y in
             [(1,-1), (1,0), (0,1), (-1,1), (-1,0), (0,-1)]]
        lab(ox, 160, title, 11, teal, True)
        poly(P, pale, slate)
        S = [(0,1,5), (0,1,3), (0,2,4)][j]
        poly([P[i] for i in S], sea if j != 1 else apr, teal if j != 1 else rust)
        for i, (x, y) in enumerate(P):
            a, b = [(9,-8),(12,0),(0,11),(-10,7),(-12,0),(0,-11)][i]
            tag(i, x, y, a, b)
        lab(ox, 5, ['015   /   x and y','013   /   x only','024   /   alternating'][j], 10, slate)
    c.save()


def cap():
    start('Central.pdf', 175)
    lab(115,159,'Six vertices in (X,Y)',11,teal,True)
    lab(391,159,'Density of |X - Y|',11,teal,True)
    ox,oy=111,79
    P=[(ox+59*x,oy+59*y)for x,y in [(1,-1),(1,-.5),(-.5,1),(-1,1),(-1,.5),(.5,-1)]]
    poly(P,pale,slate)
    poly([P[i]for i in [0,1,2]],apr,rust)
    poly([P[i]for i in [0,4,5]],apr,rust)
    poly([P[i]for i in [0,2,4]],sea,teal)
    line(47,15,175,143,slate,.8,True)
    for i,(x,y)in enumerate(P):
        tag(i,x,y,*[(10,-6),(11,0),(3,9),(-10,5),(-11,0),(-3,-10)][i])
    lab(202,126,'X = Y',9,slate)
    lab(201,44,'012',9,rust,True)
    line(189,46,163,46,rust,.7)
    dot(163,46,rust,1.5)
    lab(35,28,'045',9,rust,True)
    line(47,28,145,28,rust,.7)
    dot(145,28,rust,1.5)
    lab(98,83,'024',9,teal,True)
    x,y,w,h=300,23,204,112
    line(x,y,x+w,y,slate)
    line(x,y,x,y+h+4,slate)
    for a in [0,1,1.5,2]:
        line(x+a*w/2,y-2,x+a*w/2,y+2,slate)
        lab(x+a*w/2,y-14,'3/2' if a==1.5 else str(a),10,slate)
    z=x+.75*w
    j=y+h*74/147
    k=y+h*48/49
    poly([(x,y),(x,j),(z,j),(z,y)],sea,None)
    poly([(z,y),(z,k),(x+w,y)],apr,None)
    line(x,y+h,x+w,y+h,navy,.85,True)
    lab(x-7,y+h-3,'1',10,navy,False,'r')
    line(x,j,z,j,teal,1.6)
    line(z,k,x+w,y,rust,1.6)
    line(z,y,z,k,slate,.65,True)
    lab(x+.31*w,j+7,'74/147',10,teal,True)
    lab(z-10,k-14,'48/49',10,rust,True,'r')
    line(z-9,k-10,z-1,k-2,rust,.7)
    c.save()


def octagons():
    start('Octagons.pdf',190)
    for i,t in enumerate((1.14,.5)):
        s=sqrt(4-t*t)
        u,v=2-s,2-t
        ox,oy=(130+260*i),93
        lab(ox,174,('Original vertices suffice','Four more points on the sides')[i],11,teal,True)
        L=[(t,v),(t,-v),(u,-s),(-u,-s)]
        L+=[(-a,-b)for a,b in L]
        if i:L.extend([(t,s/3),(-t,s/3),(t,-s/3),(-t,-s/3)])
        P=[(ox+x*88/t,oy+y*59/s)for x,y in L]
        poly(P[:8],pale,slate)
        if i:
            poly([P[k]for k in (2,3,10)],apr,rust)
            poly([P[k]for k in (0,9,11)],sea,teal)
        else:
            poly([P[k]for k in (0,1,2)],sea,teal)
            poly([P[k]for k in (0,6,7)],apr,rust)
        line(ox-94,oy,ox+94,oy,slate,.65,True)
        line(ox,oy-61,ox,oy+61,slate,.65,True)
        for j,(x,y)in enumerate(P):
            dx,dy=[(11,2),(11,-2),(4,-10),(-4,-10),(-11,-2),(-11,2),(-4,10),(4,10),
                   (11,0),(-11,0),(11,0),(-11,0)][j]
            tag('0123456789AB'[j],x,y,dx,dy,rust if j>=8 else navy)
        lab(ox,5,('012 and 067','09B and 23A')[i],10,slate)
    c.save()


if __name__ == '__main__':
    hexes()
    cap()
    octagons()
