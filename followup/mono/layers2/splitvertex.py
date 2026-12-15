"""Weights for the reflected pair, using triangle strips."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from layers import bases,require,K,box,Q,ceil,area,setup
from hashlib import sha256
S=1<<23
B=1<<16
def make(values=(114,79,38,156,114,145,142)):
 rows=[]
 for tri,wt in bases():
  (x,y,z),(a,b,_),(c,d,_)=tri
  A=area(tri)
  # Density 3wt/abs(area) times beta0. Each image has mass wt/2.
  rate=3*wt/(A if A>0 else -A)
  g,h,z=rate*(b-d)/A,rate*(c-a)/A,rate*(a*d-b*c)/A
  for i,(X,Y,_) in enumerate(tri):
   require(g*X+h*Y+z==(rate if i==0 else 0),'affine interpolation')
  def fixed(x,l):
   u,v=box(x)
   k=(u+v)*l//(2*Q)
   require((k-1)*Q<=u*l<=v*l<=(k+1)*Q,'rounding')
   return k
  for sx in [-1,1]:
   for sy in [-1,1]:
    for flip in [False,True]:
     v=[(fixed(sx*X,S),fixed(sy*Y,S)) for X,Y,_ in tri]
     X=sum(a for a,b,c in tri)/3
     Y=sum(b for a,b,c in tri)/3
     if all(-K(1)/10<y<K(1)/10 for x,y,z in tri):i=6
     else:
      require(Y>0 and X>Y,'positive sector')
      i=0 if X<K(38)/100 else 1 if Y>K(245)/1000 else 2
      if sx==sy:i+=3
     require(X>max(Y,-Y) and 0<=values[i]<500,'weights')
     theta=K(500+sx*values[i])/1000
     p=(fixed(theta*sx*g,B),fixed(theta*sy*h,B))
     if flip:
      v=[t[::-1] for t in v]
      p=p[::-1]
     r=[u for pt in v for u in pt]+[*p,fixed(theta*z,B)+2]
     rows.append(' '.join(map(str,r)))
 require(len(rows)==1400,'triangle count')
 return (f'{S} {B} {len(rows)}\n'+'\n'.join(rows)+'\n').encode()
if __name__=='__main__':
 setup()
 blob=make()
 Path('splitvertex.dat').write_bytes(blob)
 print(sha256(blob).hexdigest())
