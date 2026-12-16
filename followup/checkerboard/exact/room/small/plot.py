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
    c.setTitle('Seventeen points and a forced change of slope')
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



from basis31 import groups, b, sizes

def val(k):
    x,y,z,h=k.parts()
    w=4.576092348505452
    return (x+w*(y+w*z))/h

def xy(p):
    x,y=map(val,p)
    return (30+205*x,25+205*y)

def coord(tag):
    return xy(groups['-+'.index(tag[0])][int(tag[1])])

start('Points.pdf',257)
poly([(30,25),(235,25),(235,230),(30,230)],bg,ash)
for i,g in enumerate(groups):
    poly(list(map(xy,g[:sizes[i]])),pale if not i else '#fbf1e9',[teal,rust][i])
p = coord('-7')[0]
line(p,25,p,230,navy,0.85,True)
line(*coord('+0'),*coord('+1'),rust,2.4)
line(*coord('-1'),*coord('-2'),teal,2.4)
offsets = [[(-11,0),(-10,3),(0,12),(0,12),(10,5),(-11,0),(-10,0),(11,2),(-5,10)],
           [(-2,-11),(0,12),(11,2),(0,-11),(3,-11),(0,-11),(10,-1),(10,1)]]
for i,g in enumerate(groups):
    col=[teal,rust][i]
    for j,v in enumerate(g):
        x,y=xy(v)
        dx,dy=offsets[i][j]
        dot(x,y,col,3.5)
        if j>=sizes[i]:
            dot(x,y,'#ffffff',1.8)
        lab(x+dx,y+dy-3,str(j),10,col,True)
lab(91,172,'P-',12,teal,True)
lab(198,104,'P+',12,rust,True)
lab(55,220,'x = b',8.2,navy,False,'l')
lab(277,234,'Why point 7 in P- is necessary',14,navy,True,'l')
lab(277,212,'The orange edge from 0 to 1 must carry',10.6,navy,False,'l')
lab(277,198,'triangles for the density just above b.',10.6,navy,False,'l')
lab(277,170,'Profiles on the x-axis near b',10.5,slate,True,'l')
for j,Y in enumerate([110,48]):
    line(283,Y,492,Y,ash)
    line(375,Y-4,375,Y+44,navy,.75,True)
    if j==0:
        line(286,Y,375,Y,rust,2)
        line(375,Y,488,Y+34,rust,2)
        lab(286,Y+15,'P+   slope rises',10,rust,True,'l')
    else:
        line(286,Y+32,375,Y+32,teal,2)
        line(375,Y+32,488,Y+4,teal,2)
        lab(286,Y+10,'P-   slope falls',10,teal,True,'l')
    lab(375,Y-15,'b',10,navy,True)
lab(277,8,'Local profiles are schematic.',9,slate,False,'l')
c.showPage()
c.save()
