"""ReportLab figures used in Density.tex. Illustrations only, not certificate inputs."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
from field import A,B,F,E,W,H,g,Z,U,a,b,q,floor_n,K
from witness import middle,outer,area,cut
from energy import regions

ink='#163149'
teal='#086C68'
pale='#D9F0EB'
blue='#356893'
sand='#F9E7D0'
rust='#AB4D26'
light='#C6D2D7'
white='#FFFFFF'
def val(x):
    if isinstance(x,K):return floor_n(x,10**9)/10**9
    return x

def start(name,h):
    global c
    root=Path(__file__).resolve().parent/'fig'
    root.mkdir(exist_ok=True)
    c=canvas.Canvas(str(root/(name+'.pdf')),pagesize=(466,h),invariant=1,pageCompression=1)
    c.setTitle(name.title())
    c.setAuthor('OpenAI Codex')
    c.setLineJoin(1)

def square(x,y,r,sc=1):
    return lambda z,w:(x+r*val(z)/sc, y+r*val(w)/sc)

def segment(p,q,col=light,w=.6):
    c.setStrokeColor(HexColor(col));c.setLineWidth(w); c.line(*p,*q)

def txt(x,y,s,size=10,col=ink,side='center',font='Helvetica'):
    c.setFillColor(HexColor(col)); c.setFont(font,size)
    (c.drawCentredString if side=='center' else c.drawString if side=='left' else c.drawRightString)(x,y,s)

def path(m,P,fill=None,line=ink,width=.6):
    c.setLineWidth(width)
    if fill:c.setFillColor(HexColor(fill))
    if line:c.setStrokeColor(HexColor(line))
    b=c.beginPath()
    b.moveTo(*m(*P[0]))
    for xy in P[1:]: b.lineTo(*m(*xy))
    b.close()
    c.drawPath(b,fill=int(bool(fill)),stroke=int(bool(line)))

def frame(m,v=1):
    path(m,[(0,0),(v,0),(v,v),(0,v)],line=light)

def head(x,y,s):txt(x,y,s,9.2,ink,'center','Helvetica-Bold')
def save():c.showPage();c.save()

def contact():
    start('contact',206)
    M,T,Y=[v for j,v,p in regions()]
    u=square(28,13,173)
    v=square(265,13,173)
    head(114,193,'Signed square')
    head(351,193,'After folding')
    frame(u);frame(v)
    for x in [A,B]:
        segment(v(x,0),v(x,1));segment(v(0,x),v(1,x))
    segment(u(.5,0),u(.5,1));segment(u(0,.5),u(1,.5))
    for i in [-1,1]:
        for j in [-1,1]:
            h=lambda x,y:u((U+i*x)/2,(U+j*y)/2)
            for P in [T,Y]:
                path(h,P,pale,teal,.75)
                path(h,[(y,x) for x,y in P],pale,teal,.75)
            path(h,M,sand,rust,.75)
            c.setDash(2.4,2.5)
            segment(h(W-1,U),h(U,W-1),ink,.5)
            c.setDash()
    for P in [T,Y]:
        path(v,P,pale,teal)
        path(v,[(y,x) for x,y in P],pale,teal)
    path(v,M,sand,rust)
    for j,lab in [(A,'A'),(B,'B')]:
        txt(v(j,0)[0],2,lab,8)
        txt(257,v(0,j)[1]-3,lab,8)
    txt(*v(.79,.072),'Q',10,teal)
    txt(*v(.083,.78),'Q',10,teal)
    txt(*v(.5,.48),'M',9,rust)
    txt(446,10,'r',9,ink)
    txt(254,180,'s',9,ink)
    save()

def bands():
    start('bands',185)
    m=square(42,18,147,4)
    frame(m,4);head(115,173,'Magnification of the middle')
    V=((Z,K(3)),(K(3),Z),(K(4),Z),(K(4),U),(U,K(4)),(Z,K(4)))
    path(m,V,pale,teal)
    for i in [0,1]:
        Q=cut(V,1,0,U*7/10) if i==0 else cut(V,-1,0,-U*33/10)
        path(m,Q,sand,rust,.9)
    for k,v in [(0,'A'),(4,'B')]:
        txt(m(k,0)[0],5,v,8);txt(31,m(0,k)[1]-2,v,8)
    txt(54,129,'t',11,rust);txt(58,126,'0',6,rust)
    txt(175,31,'t',11,rust);txt(179,28,'0',6,rust)
    h=square(262,22,166)
    head(346,173,'Available width at fixed r')
    segment(h(0,0),h(1,0))
    segment(h(0,0),h(0,.8))
    path(h,[(0,0),(0,.366),(.25,.732),(.75,.732),(1,.366),(1,0)],pale,teal)
    for k in [0,.825]:
        t=.175
        Q=[(0,0),(0,.366),(.175,.6222),(.175,0)]
        path(h,Q if k==0 else [(1-x,y) for x,y in Q],sand,rust,.9)
    txt(253,79,'g/2',9,ink,'right')
    txt(253,141,'g',9,ink,'right')
    txt(262,9,'A',8);txt(428,9,'B',8)
    txt(345,9,'1/2',8);txt(440,19,'r',9)
    txt(334,78,'g t',10,teal);txt(342,76,'0',6,teal)
    txt(353,78,'+ t',10,teal);txt(361,76,'0',6,teal);txt(361,83,'2',6,teal)
    txt(345,65,'total shaded edge area',8,teal)
    save()

def centre():
    start('middle',202)
    m=square(42,16,165,4)
    v=((0,0),(2,0),(2,2),(0,2))
    frame(m,4);head(124,191,'The 28 admissible triangles')
    mm={t for t,p in middle()}
    z=0
    for i in range(4):
        for j in range(4):
            for p,r in zip(v,v[1:]+v[:1]):
                t=tuple((K(2*i+x)/2,K(2*j+y)/2) for x,y in (p,r,(1,1)))
                if not all(-1<=x-y<=1 for x,y in t):continue
                on=t in mm
                path(m,t,teal if on else '#ECF1F4',white if on else light,.45)
                x,y=m(sum((x for x,y in t),Z)/3,sum((y for x,y in t),Z)/3)
                txt(x,y-2.6,str(z),7.6,white if on else ink)
                z+=1
    for k in range(5):
        txt(m(k,0)[0],5,str(k),8);txt(32,m(0,k)[1]-3,str(k),8)
    txt(216,14,'U',9);txt(17,178,'V',9)
    f=square(262,16,165,4);frame(f,4)
    head(344,191,'Support of the uniform area law')
    for t in mm:path(f,t,teal,None)
    for s in [0.50,1.20,2.65,3.61]:
        segment(f(s,0),f(s,4),'#BC794C',.9)
    for k in range(5):
        txt(f(k,0)[0],5,str(k),8);txt(252,f(0,k)[1]-3,str(k),8)
    txt(437,14,'U',9);txt(237,178,'V',9)
    save()

def wings():
    start('outer',208)
    t=(q-b)/2
    u=(q+b)/2
    polygons=(((Z,b),(Z,a),(1-a,U),(q-1,U),(t,u)),((b,Z),(u,t),(U,q-1),(U,Z)))
    pts={p for tri,w in outer() for p in tri}
    m=square(26,18,167)
    n=square(252,18,167)
    for v in m,n:
        frame(v);txt(v(1,0)[0]+9,15,'u',9);txt(v(0,1)[0]-8,181,'v',9)
        txt(v(0,0)[0],6,'0',8)
        txt(v(1,0)[0],6,'1',8)
    head(110,195,'Nine corners generate the grid')
    head(334,195,'Density from 107 triangles')
    for z in polygons:path(m,z,pale,teal,1)
    for x in {x for z in polygons for x,y in z}:segment(m(x,Z),m(x,U),light,.45)
    for y in {y for z in polygons for x,y in z}:segment(m(Z,y),m(U,y),light,.45)
    for x,y in sorted(pts):
        d=(x,y) in polygons[0]+polygons[1]
        c.setFillColor(HexColor(rust if d else teal))
        c.circle(*m(x,y),2.6 if d else 1.55,fill=1,stroke=0)
    from reportlab.lib.utils import ImageReader
    from PIL import Image
    def colour(z):
        cols=['ffffff','D8ECE9','84C9BA','318D87','1E636A','143754','963922']
        z=max(0,min(6,z*6/10.361))
        t=min(5,int(z))
        a=bytes.fromhex(cols[t]);b0=bytes.fromhex(cols[t+1])
        return tuple(round(r+(s-r)*(z-t)) for r,s in zip(a,b0))
    T=[([(val(x),val(y)) for x,y in tri],val(w/area(tri))) for tri,w in outer()]
    N=550
    D=[[0.]*(N+1) for i in range(N)]
    from math import ceil
    for tri,w0 in T:
        for i in range(N):
            h=(i+.5)/N
            p=[x+(h-y)*(t-x)/(r-y) for (x,y),(t,r) in zip(tri,tri[1:]+tri[:1])
                   if min(y,r)<=h<max(y,r)]
            if len(p)==2:
                lo=max(0,ceil(min(p)*N-.5))
                hi=min(N,ceil(max(p)*N-.5))
                D[i][lo]+=w0;D[i][hi]-=w0
    colors=[colour(11*i/2048) for i in range(2049)]
    pixels=[]
    for row in D[::-1]:
        z=0
        for x in row[:-1]:
            z+=x;pixels.append(colors[min(2048,max(0,round(z*2048/11)))])
    pic=Image.new('RGB',(N,N));pic.putdata(pixels)
    c.drawImage(ImageReader(pic),252,18,167,167)
    for t in polygons:path(n,t,None,ink,.45)
    for i in range(160):
        c.setFillColorRGB(*(v/255 for v in colour(10.361*i/159)))
        c.rect(433,28+.88*i,7,1.1,stroke=0,fill=1)
    txt(443,27,'0',7,ink,'left');txt(443,164,'10.36',7,ink,'left')
    save()

if __name__=='__main__':
    contact();bands();centre();wings()
