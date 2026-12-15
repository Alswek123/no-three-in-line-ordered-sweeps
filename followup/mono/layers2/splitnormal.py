"""Weights for the reflected pair, using the halfspace enclosure."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'checkerboard'/'wide'))
from solid import expand,box,Q,ceil,require,setup,K
from hashlib import sha256
U,V=1<<23,1<<16
def make_edges(values=(114,79,38,156,114,145,142)):
 records=[]
 def coeff(a,s):
  l,h=box(a)
  A=((l+h)*s+Q)//(2*Q)
  require((A-1)*Q<=l*s<=h*s<=(A+1)*Q,'coefficient range')
  return A
 for t,w in expand():
  # Orbit pairs receive complementary weights. Ties can occur on boundary lines only.
  a=sum(x for x,y in t)
  b=sum(y for x,y in t)
  if all(max(x,-x)<K(1)/10 for x,y in t) or all(max(y,-y)<K(1)/10 for x,y in t):i=6
  else:
   x,y=sorted((max(a,-a),max(b,-b)))
   i=0 if 100*y<114 else 1 if 1000*x>735 else 2
   if a*b>0:i+=3
  c=values[i]
  require(a+b!=0 and c<500,'sign')
  w=w*(500+(c if a+b>0 else -c))/1000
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
if __name__=='__main__':
 setup()
 raw=make_edges()
 Path('splitnormal.dat').write_bytes(raw)
 print(sha256(raw).hexdigest())
