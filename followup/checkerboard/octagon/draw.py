"""Two vector diagrams for the octagon note. Only ReportLab is needed."""
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from itertools import combinations
from pathlib import Path

root=Path(__file__).resolve().parent
ink,blue,teal,grey,orange,soft,pale,red=map(HexColor,
 ('#132B45','#40566A','#00776F','#CBD7DB','#B64A23','#EFF5F6','#D4EEE7','#FBE6D7'))

P=((0,5),(0,15),(1,6),(1,16),(2,3),(2,19),(3,6),(3,10),(4,5),(4,15),(5,2),(5,22),(6,19),(7,20),(8,17),(9,2),(9,4),(10,1),(10,21),(11,20),(14,1),(15,22),(16,7),(17,0),(17,4),(18,17),(18,21),(19,14),(19,18),(20,3),(20,9),(21,14),(21,18),(22,7),(22,11))
Q=tuple(((x+y-5)//2,(x-y+17)//2) for x,y in P)

def triple(a,b,c):
 return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
assert len(P)==len(set(Q))==35
assert all((x+y)%2==1 and 0<=x<23 and 0<=y<23 and abs(x+y-22)<18 and abs(x-y)<18 for x,y in P)
assert all(0<=x<18 and 0<=y<18 and max(abs(x+y-17),abs(x-y))<=11 for x,y in Q)
for (a,b,c),(d,e,f) in zip(combinations(P,3),combinations(Q,3)):
 assert triple(a,b,c)==-2*triple(d,e,f)!=0

def begin(name,w,h):
 global cv
 cv=Canvas(str(root/(name+'.pdf')),pagesize=(w,h),invariant=1)
 cv.setTitle('Checkerboard | '+name)
 cv.setAuthor('OpenAI Codex')
def label(x,y,s,sz=10,color=ink,bold=False,pos=0):
 cv.setFillColor(color)
 cv.setFont('Helvetica-Bold' if bold else 'Helvetica',sz)
 (cv.drawCentredString if pos==0 else cv.drawString if pos==1 else cv.drawRightString)(x,y,s)
def rule(x,y,u,v,col=grey,l=.75):
 cv.setStrokeColor(col);cv.setLineWidth(l)
 cv.line(x,y,u,v)
def area(p,fill,stroke=None,l=1):
 path=cv.beginPath();path.moveTo(*p[0])
 for xy in p[1:]:path.lineTo(*xy)
 path.close()
 if fill is not None:cv.setFillColor(fill)
 if stroke is not None:cv.setStrokeColor(stroke);cv.setLineWidth(l)
 cv.drawPath(path,stroke=int(stroke is not None),fill=int(fill is not None))

def board(cx,n,clip,points,mapped):
 cy=112;scale=184/n;lim=n/2;h=(n-1)/2
 def xy(a,b):return (cx+a*scale,cy+b*scale)
 def cell(i,j):return xy(i-h,j-h)
 cv.setFillColor(soft)
 cv.rect(cx-92,cy-92,184,184,stroke=0,fill=1)
 l=clip-lim
 path=[xy(a,b) for a,b in ((-l,lim),(l,lim),(lim,l),(lim,-l),(l,-lim),(-l,-lim),(-lim,-l),(-lim,l))]
 area(path,pale)
 for i in range(n):
  for j in range(n):
   if mapped or (i+j)%2:
    cv.setFillColor(HexColor('#ADBFBE') if abs(i-h)+abs(j-h)<clip else grey)
    cv.circle(*cell(i,j),.72,fill=1,stroke=0)
 cv.setStrokeColor(grey);cv.setLineWidth(.75);cv.rect(cx-92,cy-92,184,184,stroke=1,fill=0)
 area(path,None,teal,.84)
 a=9
 if mapped:
  X,_=cell(a,0)
  rule(X,cy-92,X,cy+92,orange,1.18)
 else:
  rule(*xy(-10.5,11.5),*xy(11.5,-10.5),orange,1.18)
 for i,j in points:
  cv.setFillColor(orange if (i==a if mapped else i+j==23) else ink)
  cv.circle(*cell(i,j),2.6 if not mapped else 2.92,fill=1,stroke=0)
 label(cx,217,'18 by 18 clipped square' if mapped else '23 by 23 checkerboard',12,ink,True)
 label(cx,3,'Column 9 contains the marked pair' if mapped else 'The marked points have x + y = 23',10,blue)

begin('Boards',480,234)
board(109,23,18,P,False)
board(371,18,11.5,Q,True)
rule(216,112,261,112,teal,1.5)
area([(264,112),(256,116),(256,108)],teal)
label(240,124,'35 sites',10,teal,True)
cv.save()

begin('Bands',480,142)
x0,x1,y0=22,458,69
left,mid,right=95,240,385
cv.setFillColor(pale);cv.rect(left,y0,mid-left,35,stroke=0,fill=1)
cv.setFillColor(red);cv.rect(mid,y0,right-mid,35,stroke=0,fill=1)
rule(x0,y0,x1,y0,blue,1)
for x in (left,mid,right):rule(x,y0-5,x,112,grey,1)
rule(left,104,mid,69,teal,2)
rule(mid,69,right,104,orange,2)
rule(x0,104,left,104,teal,2)
rule(right,104,x1,104,orange,2)
for x,s in [(left,'L - w'),(mid,'L'),(right,'L + w')]:label(x,48,s,11,ink,True)
label(139,123,'Unused inner slots',11,teal,True)
label(341,123,'Occupied outer slots',11,orange,True)
label(240,22,'Distance of a diagonal from the centre, in units of board size',10,blue)
label(240,6,'The two costs increase at the same guaranteed rate until the cutoff w.',10,blue)
cv.save()
print('PASS both boards, 35 distinct sites and 6545 determinant identities')
