"""Optional manuscript figures. Python 3.10+ and ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import floor,cos,pi
from itertools import product
from fractions import Fraction
from small import example
from rankeuler import bound

navy,teal,rust,ink,grey,pale=map(HexColor,['#142F48','#006B68','#AF4825','#43576B','#CEDAD9','#EFF6F5'])
def fresh(file,w,h):
    global c
    c=Canvas(file+'.pdf',pagesize=(w,h),invariant=1)
    c.setTitle(file)
    c.setAuthor('OpenAI Codex')
def title(x,y,s,col=navy,r=10,heavy=False,align=0):
    c.setFillColor(col);c.setFont('Helvetica-Bold' if heavy else 'Helvetica',r)
    [c.drawString,c.drawCentredString,c.drawRightString][align](x,y,s)
def path(a,col=navy,lw=1):
    c.setStrokeColor(col);c.setLineWidth(lw)
    c.setLineJoin(1)
    p=c.beginPath();p.moveTo(*a[0])
    for pt in a[1:]:p.lineTo(*pt)
    c.drawPath(p)

def curves():
    fresh('Clipped',465,177)
    D=example(verbose=False)
    X=lambda z:35+295*z/1.8
    Y=lambda y:28+135*y
    for i in range(5):
        v=i/4
        title(29,Y(v)-3,format(v,'.2f'),ink,9,False,2)
        path([(X(0),Y(v)),(X(1.8),Y(v))],grey,.55)
    for i in [0,.3,.6,.9,1.2,1.5,1.8]:
        title(X(i),13,format(i,'.1f'),ink,9,False,1)
    c.setDash([3,2])
    path([(X(1),Y(0)),(X(1),Y(1))],grey)
    c.setDash([])
    title(X(1)+4,Y(.94),'z = 1',ink,8)
    for j,col in [(0,navy),(3,teal),(5,rust)]:
        ctr=D[j]
        curve=[]
        for u in range(361):
            z=u/200
            t=5**(-1-z)
            h=sum(float(b)*min(t,float(p)) for p,b in ctr.items())
            curve.append((X(z),Y(h)))
        path(curve,col,1.75)
    title(351,151,'Past points',navy,10,True)
    for i,(lab,col) in enumerate(zip(['None','Three','Five'],[navy,teal,rust])):
        y=128-19*i
        path([(351,y+2),(365,y+2)],col,1.9)
        title(372,y,lab,col,10,True)
    title(351,56,'Vertical axis',ink,9,True)
    title(351,43,'Retained mass',ink,9)
    title(351,23,'Horizontal axis',ink,9,True)
    title(351,10,'Cut exponent z',ink,9)
    c.save()

def controls():
    fresh('RanksPlot',460,173)
    saved={}
    def collect(t,old,new):
        if t-1 in (0,600,1800,2400):saved[t-1]=[v/10**18 for v in new]
    bound(Fraction('1.86'),192,3000,observe=collect)
    X=lambda z:32+310*z
    Y=lambda y:25+135*y
    for i in range(6):
        v=i/5
        title(24,Y(v)-3,f'{v:.1f}',ink,9,False,2)
        title(X(v),9,f'{v:.1f}',ink,9,False,1)
        path([(X(0),Y(v)),(X(1),Y(v))],grey,.55)
    title(363,142,'Progress t',navy,10,True)
    for k,(i,col) in enumerate(zip([0,600,1800,2400],[navy,teal,rust,HexColor('#9B7599')])):
        w=saved[i]
        path([(X(i/192),Y(w[min(i,191)])) for i in range(193)],col,1.6)
        path([(363,121-19*k),(377,121-19*k)],col,2)
        title(385,118-19*k,f'{i/3000:.1f}',col,10,True)
    title(363,29,'Horizontal axis',ink,9,True)
    title(363,15,'Rank q',ink,9)
    c.save()

def board():
    fresh('Mask',462,207)
    L=.7884116984369042;h=.0635047843677066
    a,b,f,e,g=L/2-h,L/2+h,L-h/2,L+h/2,1-L+h
    def shape(edges):
        poly=[(0.,0.),(1.,0.),(1.,1.),(0.,1.)]
        for A,B,C in edges:
            new=[]
            for (x,y),(z,u) in zip(poly,poly[1:]+poly[:1]):
                v=A*x+B*y-C;w=A*z+B*u-C
                if v<=0:new.append((x,y))
                if (v<0<w) or (v>0>w):new.append((x+(z-x)*v/(v-w),y+(u-y)*v/(v-w)))
            poly=new
        return poly
    base=[(-1,1,0),(1,1,1)]
    arm=base+[(-1,0,-b),(1,0,L),(0,1,a),(-1,1,-g),(1,-1,f)]
    groups=[(base+[(0,-1,-a),(1,0,b),(-1,-1,-f),(1,1,e)],rust),
            (arm+[(1,1,f)],teal),(arm+[(-1,-1,-e)],navy)]
    for i in [0,1]:
        u0=[112,347][i]; r=90
        if i==0:outer=[(-1,-1),(-1,1),(1,1),(1,-1)]
        else:outer=[(-1,0),(0,1),(1,0),(0,-1)]
        def fill(poly,col):
            p=c.beginPath()
            p.moveTo(u0+poly[0][0]*r,111+poly[0][1]*r)
            for x,y in poly[1:]:p.lineTo(u0+x*r,111+y*r)
            p.close()
            c.setFillColor(col);c.setStrokeColor(col);c.setLineWidth(.3)
            c.drawPath(p,stroke=1,fill=1)
        fill(outer,pale)
        for a1,b1 in [((-1,0),(1,0)),((0,-1),(0,1))]:
            path([(u0+x*r,111+y*r) for x,y in (a1,b1)],grey,.5)
        for edges,col in groups:
            for sx,sy,sw in product((1,-1),(1,-1),(0,1)):
                points=[]
                for x,y in shape(edges):
                    if sw:x,y=y,x
                    x=x*sx;y=y*sy
                    points.append((x,y) if i else (x+y,x-y))
                fill(points,col)
        path([(u0+x*r,111+y*r) for x,y in outer+outer[:1]],ink,.7)
        title(u0,5,['Original square','Sum and difference'][i],navy,10,True,1)
    c.save()

if __name__=='__main__':curves();controls();board()
