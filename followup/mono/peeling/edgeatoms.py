"""Independent triangle-to-halfspace conversion for a second angular enclosure."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'checkerboard'/'wide'))
from solid import expand,box,Q,ceil,require,setup,K
U,V=1<<23,1<<16
def make_edges():
 records=[]
 def coeff(a,s):
  l,h=box(a)
  A=((l+h)*s+Q)//(2*Q)
  require((A-1)*Q<=l*s<=h*s<=(A+1)*Q,'coefficient range')
  return A
 for t,w in expand():
  faces=[]
  for j in range(3):
   x,y=t[j];X,Y=t[(j+1)%3];p,q=t[(j+2)%3]
   a,b=Y-y,x-X
   h=a*x+b*y
   r=h-a*p-b*q
   require(r!=0,'collinear vertices')
   if r<0:a,b,h,r=-a,-b,-h,-r
   d=max(a,-a,b,-b)
   faces.extend([coeff(a/d,U),coeff(b/d,U),coeff(h/d,U)+2])
   if j==1:
    M=6*w/(r*r)
    aff=[coeff(-a*M,V),coeff(-b*M,V),coeff(h*M,V)+2]
  # The input radius below is an outer box, used only to limit work.
  v=[coeff(x,U) for p in t for x in p]
  records.append(' '.join(map(str,v+faces+aff)))
 require(len(records)==1400,'size')
 return (f'{U} {V} {len(records)}\n'+'\n'.join(records)+'\n').encode()
