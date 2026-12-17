"""Two exact bounds for the integral cost. Check the arithmetic at the
stated pointwise thresholds. Use both C++ programs to check those thresholds.
Standard Python 3.10+.
"""
from hashlib import sha256
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path


TABLES = [
    ("pbonus", 1607179900, "8/17", "1.5768233968738",
     "0b3e5dd55d86e9259495b4b5c174cde413f22d276198e38ff475f9cdc569788d"),
    ("dm5", 2841300, "1", "1.3597",
     "92a4bc6344045651bc026908f15fe31462e3a17cde3b8bacbd018c07d6b39721"),
    ("dm0", 3023070, "9/10", "1.4255",
     "0ff3026197c3ce06e6ee3cd5691c139080d2d4532824291e43bc8874b61cfb96"),
    ("dm1", 3580200, "4/5", "1.493",
     "4b0a15b1eeb6f4740efa6c2cc9080f109af1db6fb0f1d76b98d7cc73a4d9e3da"),
    ("dm2", 4245550, "3/4", "1.524",
     "6613c26a3e83aa0bb26e597a8e1113152e48840897f46b354b76899bc2871f4b"),
    ("dm3", 8411080, "2/3", "1.565",
     "25a33156ef0a94c1c4b1dc6592766ee26a6b9f280471dae20c331fcc4b85c464"),
    ("dm4", 48486700, "3/5", "1.5743",
     "ffb128ca020d304530e6d2f1ade1b555a76fd212ee4cd0421d7abe4909da203d"),
]


def need(ok):
    if not ok:
        raise ValueError("verification failed")


def read(name, digest):
    f=Path(__file__).parent/(name+".dat")
    raw=f.read_bytes().replace(b'\r\n',b'\n')
    need(sha256(raw).hexdigest()==digest)
    head,A,B,*q=[list(map(int,t.split())) for t in raw.splitlines()]
    j,k,n,r=head
    need((j,k,n) in ((48,280,512),(36,128,104),(72,270,186),(48,210,180)))
    need(len(A)==len(B)==n+1 and len(q)==j and r==10**6)
    need(0<=min(A+B)<=max(A+B)<=10**10)
    for row in q:
        need(len(row)==k+1 and 0<=min(row)<=max(row)<=64000000)
    f=Q(2*sum(sum(a[1:])+sum(a[:-1]) for a in [A,B]),r*n)
    alt=4*sum(Q(v+v0,2*n*r) for a in [A,B] for v,v0 in zip(a,a[1:]))
    need(f==alt and f>0)
    return f,q


def trapezoid(q):
    n=64
    t=10**6*n
    unit=10**12
    cost=0
    for row in q:
        for p,r in zip(row,row[1:]):
            for i in range(n+1):
                z=p*(n-i)+r*i
                a=isqrt((unit*z)**2*z//t**3)+1
                cost+=a*(1 if i in (0,n) else 2)
    return Q(cost,2*n*unit*len(q)*(len(q[0])-1))


def antiderivative(q):
    # Rounding the integral on each span in units of 10^-14.
    R=10**14
    S=10**20
    total=0
    for row in q:
        for p,r in zip(row,row[1:]):
            a,b=sorted((p,r))
            if a==b:
                num=isqrt(a**3*S*S)+1
                den=S*10**9
            else:
                num=2*(isqrt(b**5*S*S)+1-isqrt(a**5*S*S))
                den=5*(b-a)*S*10**9
            total+=(num*R+den-1)//den
    return Q(total,len(q)*(len(q[0])-1)*R)


def risk(z,f,g,c):
    return 2*max(0,z*c-f)**3/((Q(355,113)*g)**2*c)


def density(lo):
    name="en1"
    f,q=read(name,"62ffed187b200765139999a27542d11833374a34cbc241dd1d227d2db3cb75b0")
    u=Path(__file__).parent/(name+".split")
    src=u.read_bytes().replace(b'\r\n',b'\n')
    need(sha256(src).hexdigest()=="94e9d715d588b0e172ddb8f07dec3cfe9e88d40b096d3d5c60a67c5c1c9fcd5d")
    head,*r=[list(map(int,t.split())) for t in src.splitlines()]
    j,k,w=head
    need(head==[48,210,3000000] and len(r)==2*j)
    need(all(len(t)==k+1 and 0<=min(t)<=max(t)<=64000000 for t in r))
    for i in range(j):
        need(q[i]==[2*x+4*y for x,y in zip(r[i],r[i+j])])
    tax=Q(w,10**6)
    z=Q(10218500,10**6)
    print(name,"Z",z,"F",f,"tax",tax)
    for method in (trapezoid,antiderivative):
        charge=Q()
        for e,weight,rows in [(1,2,r[:j]),(2,1,r[j:])]:
            for row in rows:
                # Here method([row]) integrates only over offsets [0,1].
                volume=4*e*e*method([row])
                ceiling=Q(3*e*e*max(row),10**6)-tax
                charge+=weight*max(volume,ceiling)/(3*j)
        base=z-f/lo-charge
        required=Q(355,113)**2/(4*lo*lo)
        bound=1-(base-required)/tax
        margin=base-tax*Q(13,100)-required
        need(bound<Q(87,100))
        print(" ",method.__name__,"charge",charge,"ceil(10^10 share)",-(-bound*10**10//1),
              "floor(10^10 margin)",margin*10**10//1)


def compare():
    def cubic(x):
        return 401*x**3-1744*x**2+2240*x-768
    lo=Q('1.5768233968738')
    hi=lo+Q(1,10**13)
    need(cubic(0)<0<cubic(1) and cubic(lo)>0>cubic(hi) and cubic(4)>0)
    # Upper and lower partial sums in Machin's formula.
    def atan(k,n):
        return sum(Q((-1)**i,(2*i+1)*k**(2*i+1)) for i in range(n))
    need(16*atan(5,9)-4*atan(239,4)<Q(355,113))
    for name,target,t,x,digest in TABLES:
        c=Q(x)
        theta=Q(t)
        z=Q(target,10**6)
        f,q=read(name,digest)
        print(name,"Z",z,"F",f,"theta",theta,"c",x)
        for method in (trapezoid,antiderivative):
            g=method(q)
            need(g>0)
            k=risk(z,f,g,c)
            print(" ",method.__name__,"G upper",g,"floor(10^10 theta K lower)",theta*k*10**10//1)
            need(theta*k>1)
            if name=="pbonus":
                need(c==lo and k>Q('2.12505835')>Q(17,8))
                need(k*c>Q('3.3508'))
                need(risk(z,f,g,Q("1.5767723"))>2)
                need(risk(z,f,g,Q("1.57682"))>Q("2.11659"))
                print("  floor(10^10 K lower)", k*10**10//1,"floor(10^10 c K lower)",c*k*10**10//1)
            if name=="dm5":
                need(theta*k>Q('1.000045'))
    density(lo)
    print("PASS costs and comparisons at all eight pointwise thresholds")


if __name__=='__main__':
    compare()
