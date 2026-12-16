"""Draw the vector figures using ReportLab. Run from this directory."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from mask import cells,eighteen
from shape import A,B,C,L
from itertools import product

navy,teal,red,ink,fog,grid='#173653','#00766D','#A74724','#293F52','#F3F7F8','#CFDCE1'
POINTS=set(map(tuple,eighteen()))
cols={'A':red,'B':teal,'C':navy}
fills={'A':'#F9DCC6','B':'#B3E1D3','C':'#BACEDE'}
f=lambda c:pdf.setFillColor(HexColor(c))
s=lambda c:pdf.setStrokeColor(HexColor(c))
def caption(x,y,t,c=ink,b=True,fs=10):
    pdf.setFont('Helvetica-Bold' if b else 'Helvetica',fs)
    f(c);pdf.drawCentredString(x,y,t)

def polygon(P,x,y,c,fill,scale):
    ps=[(x+scale*a,y+scale*b) for a,b in P]
    p=pdf.beginPath()
    p.moveTo(*ps[0])
    for v in ps[1:]:p.lineTo(*v)
    p.close()
    f(fill);s(c);pdf.setLineWidth(.72);pdf.drawPath(p,fill=1,stroke=1)

def board():
    global pdf
    pdf=Canvas('Atlas.pdf',pagesize=(468,266),invariant=1)
    pdf.setTitle('The sixteen polygons and an optimal set of size 28')
    M=216
    c=float(L)
    X,Y=115,132
    f(fog);s(grid)
    pdf.rect(7,24,M,M,stroke=1,fill=1)
    pdf.setLineWidth(.55);pdf.setDash(2.8,2)
    for a,b in product([-1,1],repeat=2):
        pdf.line(X+a*M/2,Y+b*(1-c)*M/(2*c),X+a*(1-c)*M/(2*c),Y+b*M/2)
    pdf.setDash()
    pdf.line(X,24,X,240);pdf.line(7,Y,223,Y)
    for name,P in [('A',A),('B',B),('C',C)]:
        for k in range(4):
            for flip in ([1,-1] if name=='C' else [1]):
                ps=[]
                for a,b in P:
                    u,v=float(a),float(b)*flip
                    for _ in range(k):u,v=-v,u
                    ps.append((u,v))
                polygon(ps,X,Y,cols[name],fills[name],M/(2*c))
    caption(115,251,'25.431% of the full square',fs=9.7)
    for name,x,t in [('A',10,'4 hexagons'),('B',84,'4 inner arms'),('C',159,'8 outer pieces')]:
        f(fills[name]);s(cols[name]);pdf.rect(x,5,7,7,stroke=1,fill=1)
        pdf.setFont('Helvetica',8.5);f(ink);pdf.drawString(x+10,5.5,t)
    x0,y0=245,24
    f(fog);pdf.rect(x0,y0,M,M,stroke=0,fill=1)
    P=POINTS
    for i,j,g in cells(18):
        f(fills[g[0]])
        pdf.rect(x0+12*i,y0+12*j,12,12,stroke=0,fill=1)
    s(grid);pdf.setLineWidth(.36)
    for j in range(19):
        pdf.line(x0,y0+12*j,x0+M,y0+12*j)
        pdf.line(x0+12*j,y0,x0+12*j,y0+M)
    for i,j in P:
        f(navy);pdf.circle(x0+6+12*i,y0+6+12*j,3.62,stroke=0,fill=1)
    caption(x0+108,251,'18 by 18     /     28 selected sites',fs=10)
    caption(x0+108,5.4,'Each of the 16 pieces contains a selected site.',b=False,fs=9)
    pdf.save()

def cover():
    global pdf
    pdf=Canvas('Fourteen.pdf',pagesize=(468,204),invariant=1)
    pdf.setTitle('An upper bound on the 18 by 18 board')
    for t,x in enumerate([24,262]):
        y=4;N=10; q=180
        f(fog);pdf.rect(x,y,q,q,fill=1,stroke=0)
        s(grid);pdf.setLineWidth(.4)
        for j in range(19):
            pdf.line(x,y+N*j,x+q,y+N*j)
            pdf.line(x+N*j,y,x+N*j,y+q)
        W=POINTS
        for i,j,g in cells(18):
            if bool(t)==(g[0]=='A'):continue
            f(fills[g[0]])
            pdf.circle(x+5+i*N,y+5+j*N,4.35,stroke=0,fill=1)
        pdf.setLineWidth(1)
        if not t:
            s(red)
            for i in (4,13):pdf.line(x+5+i*N,y,x+5+i*N,y+q)
        else:
            s(teal)
            for i in (5,7,11):
                a=i*N
                pdf.line(x+a,y,x+q,y+q-a);pdf.line(x,y+a,x+q-a,y+q)
                pdf.line(x,y+q-a,x+q-a,y);pdf.line(x+a,y+q,x+q,y+a)
        for i,j,g in cells(18):
            if bool(t)==(g[0]=='A') or (i,j) not in W:continue
            f(navy);pdf.circle(x+5+i*N,y+5+j*N,2.7,stroke=0,fill=1)
        caption(x+90,192,['Two columns for A','Twelve diagonals for B and C'][t])
    pdf.save()
if __name__=="__main__":board();cover()
