"""ReportLab figures used in Palettes.tex. Illustrations only, not certificate inputs."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
ink='#163149'
teal='#086C68'
pale='#D9F0EB'
blue='#356893'
sand='#F9E7D0'
rust='#AB4D26'
light='#C6D2D7'
white='#FFFFFF'
def val(x):return x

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


def dot(p,r,col=ink):
    c.setFillColor(HexColor(col))
    c.circle(*p,r,fill=1,stroke=0)

def grid(m,n):
    for i in range(n):
        segment(m(i,0),m(i,n-1),light,.45)
        segment(m(0,i),m(n-1,i),light,.45)

def colouring():
    from itertools import combinations,product
    start('example',135)
    scheme=['01201','22010','01022','10122','22101']
    rows=[(x,y,int(scheme[y][x])) for x,y in product(range(5),repeat=2)]
    assert sum((a-x)*(v-y)==(b-y)*(u-x) for (x,y,i),(a,b,j),(u,v,k) in combinations(rows,3))==152
    for (x,y,i),(a,b,j),(u,v,k) in combinations(rows,3):
        if i==j==k:assert (a-x)*(v-y)!=(b-y)*(u-x)
    for q in range(4):
        m=square(16+117*q,12,83,4)
        grid(m,5)
        if q:
            head(57.5+117*q,114,'Class %s   /   %d'%(chr(64+q),sum(i==q-1 for _,_,i in rows)))
        else:head(57.5,114,'All 25 sites')
        for x,y,i in rows:
            if q and i!=q-1:
                dot(m(x,4-y),1.3,light)
                continue
            col=[teal,rust,blue][i]
            X,Y=m(x,4-y)
            if i==0:dot((X,Y),4.15,col)
            if i==1:path(lambda a,b:(a,b),[(X-3.7,Y-3.7),(X-3.7,Y+3.7),(X+3.7,Y+3.7),(X+3.7,Y-3.7)],col,None)
            if i==2:path(lambda a,b:(a,b),[(X,Y+5),(X+4.4,Y-3.5),(X-4.4,Y-3.5)],col,None)
    save()

def curves():
    start('curves',177)
    f=lambda t: (10/7-(2*t-1)+(2*t-1)**3/2)*2001/2000
    J=lambda x: 638*x**7/105-319*x**6/15+139*x**5/6+341*x**4/84-883*x**3/42+135*x**2/28+729*x/98
    L=lambda t:.61*(2001/2000)**2*J(t)/2
    for j in range(2):
        x0=[27,271][j]; y0=29; W=170; H=107; mx=[2,1][j]
        m=lambda x,y:(x0+x*W,y0+H*y/mx)
        head(x0+W/2,157,['Site weights','Upper coefficient of log n'][j])
        for t in (0,.5,1):
            segment(m(t,0),m(t,mx),light,.45)
            txt(m(t,0)[0],y0-13,'%g'%t,8.2)
        for k in range(5):
            z=mx*k/4
            segment(m(0,z),m(1,z),light,.45)
            txt(x0-5,m(0,z)[1]-2.8,'%g'%z,8.2,ink,'right')
        for fn,col in ([(lambda t:f(1-t),rust),(f,teal)] if not j else [(L,teal)]):
            for i in range(256):
                a=i/256
                b=(i+1)/256
                segment(m(a,fn(a)),m(b,fn(b)),col,1.55)
        if not j:
            c.setDash(2.4,2)
            segment(m(0,2001/1400),m(1,2001/1400),blue,.92)
            c.setDash()
            txt(28,5,'Forward',8.4,teal,'left','Helvetica-Bold')
            txt(111,5,'Mean',8.4,blue)
            txt(197,5,'Backward',8.4,rust,'right','Helvetica-Bold')
        else:
            c.setDash(2.4,2)
            segment(m(0,1),m(1,1),rust,.87)
            c.setDash()
            txt(357,5,'Forward column coordinate',8.4,ink)
    save()

def gaps():
    start('gaps',178)
    m=square(19,18,145,9)
    grid(m,10)
    for j in range(10):
        for i in range(10):dot(m(i,j),1.25,light)
    for i,col in [(2,teal),(5,blue),(8,rust)]:
        txt(m(i,0)[0],4,str(i),8.6,col,'center','Helvetica-Bold')
    for k in [-1,0,1,2,3]:
        segment(m(2,3+2*k),m(8,3),ink,.76)
        dot(m(2,3+2*k),3.2,teal)
        dot(m(5,3+k),2.8,blue)
    dot(m(8,3),4.6,rust)
    txt(201,149,'A pivot in column 8',11,ink,'left','Helvetica-Bold')
    for a,(col,name) in enumerate([(rust,'Pivot (8, 3)'),(blue,'Near site (5, 3 + t)'),(teal,'Far site (2, 3 + 2t)')]):
        dot((206,124-21*a),3.3,col)
        txt(219,121-21*a,name,10,ink,'left')
    txt(201,50,'For gaps 6 and 3, the common divisor is 3.',9.5,ink,'left')
    txt(201,33,'Five choices of t keep both sites on the grid.',9.5,ink,'left')
    txt(201,16,'The far height must be odd.',9.5,teal,'left','Helvetica-Bold')
    save()

if __name__=='__main__':
    colouring()
    curves()
    gaps()
