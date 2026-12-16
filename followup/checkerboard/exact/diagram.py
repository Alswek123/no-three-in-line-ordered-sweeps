"""Generate the vector diagram for page 2. Requires ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from coupling import vertices,links,projection,recover,a,b,q,scalar
from string import ascii_uppercase as abc

def value(x):
    x = scalar(x)
    w = 4.576092348501399
    return (x.x+x.y*w+x.z*w*w)/x.d

W = 294
c = Canvas("support.pdf",pagesize=(W,W),invariant=1,pageCompression=1)
c.setTitle("The 21 segments for the checkerboard problem")
c.setAuthor("OpenAI Codex")
c.setLineCap(1)
c.setLineJoin(1)
navy = "#162C42"
teal = "#007873"
red = "#B3512B"
grid = "#C8D6DC"
s = 244
x0,y0 = 28,26

def xy(x,y):
    return x0+s*x,y0+s*y

def region(P,light,dark):
    pts = [xy(*p) for p in P]
    p = c.beginPath()
    p.moveTo(*pts[0])
    for u in pts[1:]:
        p.lineTo(*u)
    p.close()
    c.setFillColor(HexColor(light))
    c.setStrokeColor(HexColor(dark))
    c.setLineWidth(.55)
    c.drawPath(p,fill=1,stroke=1)

def clip(poly,fn):
    ans = []
    for u,v in zip(poly,poly[1:]+poly[:1]):
        a0,b0 = fn(*u),fn(*v)
        if a0>=0:
            ans.append(u)
        if (a0<0) != (b0<0):
            ans.append(tuple(x+(y-x)*a0/(a0-b0) for x,y in zip(u,v)))
    return ans

a0,b0,q0 = map(value,(a,b,q))
square = [(0,0),(1,0),(1,1),(0,1)]
for l,h,light,dark in [(-a0,-b0,'#E2F3EF',teal),(b0,q0,'#FBECE4',red)]:
    P = square
    for f in [lambda x,y:x-y-l, lambda x,y:h-x+y,lambda x,y:x+y-b0,lambda x,y:q0-x-y]:
        P = clip(P,f)
    region(P,light,dark)
c.setStrokeColor(HexColor(grid))
c.setLineWidth(.39)
c.setDash(1.5,2)
for i in range(1,6):
    c.line(*xy(i/6,0),*xy(i/6,1))
    c.line(*xy(0,i/6),*xy(1,i/6))
c.setDash()
c.setStrokeColor(HexColor('#708491'))
c.setLineWidth(.7)
c.rect(x0,y0,s,s)
c.setFillColor(HexColor(navy))
c.setFont("Helvetica-Oblique",12)
c.drawString(x0+s+12,y0-4,'T')
c.drawString(x0-4,y0+s+9,'V')
c.setFont("Helvetica",9)
c.drawRightString(x0-7,y0-9,'0')
for j,lab in [(3,'1/2'),(6,'1')]:
    c.drawCentredString(x0+s*j/6,y0-13,lab)
    c.drawRightString(x0-8,y0+s*j/6-3,lab)
P = {tag:xy(value(x),value(y)) for tag,(x,y) in zip(abc,vertices)}
weights = recover([(projection(x),projection(y)) for x,y in links])
for (i,j),w in sorted(zip(links,weights),key=lambda e:e[1]):
    color = teal if i in "ABDFGIJ" else red
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(.78+7.2*value(w)**.65)
    c.line(*P[i],*P[j])
off = [(-10,0),(-14,2),(0,-12),(-10,2),(-11,10),(-11,7),(-1,10),(-1,-12),(10,-4),
       (9,6),(11,5),(-12,10),(11,0)]
for (key,(x,y)),(dx,dy) in zip(P.items(),off):
    c.setFillColor(HexColor(navy))
    c.setStrokeColor(HexColor('#FFFFFF'))
    c.setLineWidth(1.05)
    c.circle(x,y,3.2,stroke=1,fill=1)
    c.setFont('Helvetica-Bold',11)
    c.drawCentredString(x+dx,y+dy-3.6,key)
c.save()
