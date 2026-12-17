"""Optional vector figures. Python 3.10+ with ReportLab."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from math import sqrt, pi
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


def missing():
    fresh('Missing',465,174)
    X=lambda x:32+305*x/2
    Y=lambda y:27+134*y
    for j in range(5):
        y=j/4
        path([(X(0),Y(y)),(X(2),Y(y))],grey,.6)
        title(25,Y(y)-3,format(y,'.2f'),ink,9,False,2)
        title(X(j/2),11,format(j/2,'.1f'),ink,9,False,1)
    for e,col in [(1,teal),(2,rust)]:
        t=e*sqrt(1.5768233968738/6)
        c.setDash(3,3)
        path([(X(t),Y(0)),(X(t),Y(1))],col,.65)
        c.setDash([])
        path([(X(t+(2-t)*j/120),Y(1-(t/(t+(2-t)*j/120))**2)) for j in range(121)],col,2.1)
        c.setFillColor(col);c.circle(X(t),Y(0),2.6,fill=1,stroke=0)
    for j,(l,u,col) in enumerate([('Mixed parity','0.51264...',teal),('Both odd','1.02528...',rust)]):
        title(355,142-48*j,l,col,11,True)
        title(355,126-48*j,'Starts at '+u,ink,9.5)
    title(355,38,'Height divided',ink,9.5)
    title(355,24,'by B',ink,9.5)
    c.save()


def pairshift():
    fresh('PairShift',465,159)
    p=[(u+d,v) for u,v in zip([4,4,5,7],[-3,-1,1,3]) for d in (0,2)]
    shifted=[(u+[0,2,2,1][i//2],v) for i,(u,v) in enumerate(p)]
    for j in [0,1]:
        X=lambda x:20+237*j+x*13.2
        Y=lambda y:23+(y-1)*12.4
        title(X(0),144,['Original sites','A shift shared on each diagonal'][j],navy,11,True)
        for x in range(15):
            for y in range(1,11):
                if (x+y)%2:continue
                c.setFillColor(grey);c.circle(X(x),Y(y),1,fill=1,stroke=0)
        if j:
            for k in (26,34):
                path([(X(x),Y((k-x)/3)) for x in (4,14)],rust,1.15)
        for (u,v),(a,b) in zip(p,shifted):
            x,y=u+v,u-v
            if j and a!=u:
                path([(X(x),Y(y)),(X(a+b),Y(a-b))],ink,.6)
                c.setStrokeColor(ink);c.setLineWidth(.65)
                c.circle(X(x),Y(y),2.1,fill=0,stroke=1)
                x,y=a+b,a-b
            c.setFillColor(rust if j and x+3*y in (26,34) else teal)
            c.circle(X(x),Y(y),3.1,fill=1,stroke=0)
    title(20,5,'Eight points on one colour',ink,9.5)
    title(257,5,'Two parallel triples use the same three shifts',ink,9.5)
    c.save()


def frontier():
    fresh('Frontier',465,169)
    X=lambda x:48+402*(x-1.33)/.25
    Y=lambda y:25+128*(y-.45)/.56
    for x in (1.35,1.40,1.45,1.50,1.55):
        title(X(x),9,format(x,'.2f'),ink,9,False,1)
    for y in [.5,.6,.7,.8,.9,1.]:
        path([(X(1.33),Y(y)),(X(1.58),Y(y))],grey,.6)
        title(39,Y(y)-3,format(y,'.2f'),ink,9,False,2)
    z=[(1.3597,1),(1.4255,.9),(1.493,.8),(1.524,.75),(1.565,2/3),
       (1.5743,.6),(1.5767723,.5),(1.5768233968738,8/17)]
    for i,(x,y) in enumerate(z):
        xx=z[i+1][0] if i+1<len(z) else 1.58
        c.setFillColor(pale);c.rect(X(x),Y(y),X(xx)-X(x),Y(1.01)-Y(y),fill=1,stroke=0)
        path([(X(x),Y(y)),(X(xx),Y(y))],teal,1.15)
        if i:path([(X(x),Y(z[i-1][1])),(X(x),Y(y))],teal,1.15)
        c.setFillColor(teal);c.circle(X(x),Y(y),2.15,stroke=0,fill=1)
    title(337,135,'Ruled out',teal,10.5,True)
    title(65,66,'Weighted coverage',navy,10.5,True)
    title(65,51,'versus mass coefficient',ink,10)
    c.save()


if __name__=='__main__':
    missing()
    pairshift()
    frontier()
