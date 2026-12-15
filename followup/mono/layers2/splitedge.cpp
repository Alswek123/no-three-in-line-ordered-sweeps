// Two reflected orders. Triangles use edge halfspaces, rows use bit sets.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <thread>
#include <vector>
using namespace std;
using L=long long;
using U=uint64_t;
using Pos=pair<int,int>;
int share;
constexpr int E=1<<23,B=1<<16,H=1<<20,P=1<<17;
void check(bool b){if(!b){cerr<<"edge check failed\n";abort();}}
L ceilq(L a,L b){return a/b+int(a%b>0);}
L floorq(L a,L b){return -ceilq(-a,b);}
struct Coeff{L a,b,c;};
struct Atom{
    array<int,3> x,y;
    array<Coeff,3> normal;
    Coeff density;
};
vector<Atom> terms;
void load(const char* path){
    ifstream f(path);
    int a,b,n;
    check(bool(f>>a>>b>>n)&&a==E&&b==B&&n==1400);
    for(int i=0;i<n;i++){
        Atom t;
        for(int r=0;r<3;r++){
            check(bool(f>>t.x[r]>>t.y[r]));
            check(abs(L(t.x[r]))<=E/2&&abs(L(t.y[r]))<=E/2);
        }
        for(auto&v:t.normal){
            check(bool(f>>v.a>>v.b>>v.c));
            check(abs(v.a)<=E&&abs(v.b)<=E&&abs(v.c)<=E+3);
        }
        Coeff& g=t.density;
        check(bool(f>>g.a>>g.b>>g.c));
        for(L x:{g.a,g.b,g.c})check(-10000LL*B<=x&&x<=10000LL*B);
        terms.push_back(t);
    }
    string tail;check(!(f>>tail));
}
// Candidate triangular squares meet the bounding box and every filled halfplane.
vector<Pos> initial(int d){
    vector<unsigned char> flag(d*d,0);
    for(const Atom&t:terms){
        auto [l,r]=minmax_element(t.x.begin(),t.x.end());
        auto [p,q]=minmax_element(t.y.begin(),t.y.end());
        int x0=max<L>(-d/2,floorq(L(*l-1)*d,E)-1),x1=min<L>(d/2-1,floorq(L(*r+1)*d,E));
        int y0=max<L>(-d/2,floorq(L(*p-1)*d,E)-1),y1=min<L>(d/2-1,floorq(L(*q+1)*d,E));
        for(int x=x0;x<=x1;x++)for(int y=y0;y<=min(x,y1);y++){
            bool ok=true;
            for(auto v:t.normal){
                if(v.a*(x+(v.a<0))+v.b*(y+(v.b<0))>v.c*d)ok=false;
            }
            if(ok)flag[d*(x+d/2)+(y+d/2)]=1;
        }
    }
    vector<Pos> cells;
    for(int x=-d/2;x<d/2;x++)for(int y=-d/2;y<=x;y++)if(flag[(x+d/2)*d+(y+d/2)])cells.emplace_back(x,y);
    return cells;
}
// Each signed row has a list of possible x intervals.
vector<vector<Pos>> occupied(const vector<Pos>&cells,int d){
    vector<unsigned char> data(d*d,0);
    for(auto [a,b]:cells)for(int i:{0,1}){
        data[a+d/2+d*(b+d/2)]=1;swap(a,b);
    }
    vector<vector<Pos>> strips(d);
    for(int y=0;y<d;y++){
        for(int x=0;x<d;){
            int v=x;
            while(x<d&&data[d*y+x])x++;
            if(x!=v)strips[y].emplace_back(v-d/2,x-d/2);
            x++;
        }
    }
    return strips;
}
void mark(U *bits,int l,int r){
    if(l>=r)return;
    int a=l/64,b=(r-1)/64;
    U lower=~U(0)<<(l%64),upper=~U(0)>>(63-(r-1)%64);
    if(a==b)bits[a]|=lower&upper;
    else{
        bits[a]|=lower;bits[b]|=upper;
        for(int i=a+1;i<b;i++)bits[i]=~U(0);
    }
}
struct Pass{
    int n,m,d;
    const vector<vector<Pos>>&rows;
    vector<vector<Pos>> viable;
    vector<L> counts;
    vector<int> grid;
    vector<L> combined;
    Pass(int a,int b,int c,const vector<vector<Pos>>&s):n(a),m(b),d(c),rows(s),viable(2*m),counts(2*m),grid(2*m),combined(2*m){}
    // y = sign*v with 0 <= v <= 1/2.
    void paint(int j,int sign){
        for(auto&q:viable)q.clear();
        vector<U> old(2*m/64),cur(2*m/64);
        vector<int> start(2*m);
        for(int v=0;v<=d/2;v++){
            fill(cur.begin(),cur.end(),0);
            if(v<d/2)for(auto [a,b]:rows[sign==1?d/2+v:d/2-v-1]){
                int s=sign>0?j:-j-1; L low=L(a)*n+s*(v+(s<0));
                L high=L(b)*n+(s+1)*(v+(s>=0));
                int i=max<L>(0,m+ceilq(low*m,n*d)-1),k=min<L>(2*m,m+1+floorq(high*m,n*d));
                mark(cur.data(),i,k);
            }
            for(int t=0;t<2*m/64;t++){
                U diff=old[t]^cur[t];
                while(diff){
                    int a=countr_zero(diff),u=t*64+a;
                    if((cur[t]>>a)&1)start[u]=v*(H/d);
                    else viable[u].emplace_back(start[u],v*(H/d));
                    diff&=diff-1;
                }
            }
            old.swap(cur);
        }
    }
    void project(const Atom&t,int j,int sign){
        L mn=3LL*E*n,mx=-mn;
        bool ok=false;
        for(int k=0;k<3;k++){
            if(t.y[k]*sign>=-1)ok=true;
            L a=L(t.x[k])*n+L(t.y[k])*j;
            mn=min(mn,a+min(0,t.y[k])-2*n);
            mx=max(mx,a+max(0,t.y[k])+2*n);
        }
        if(!ok)return;
        int lo=max<L>(-m,floorq(mn*m,L(E)*n)-1);
        int hi=min<L>(m-1,floorq(mx*m,L(E)*n));
        if(hi<lo)return;
        L p[3],q[3],s[3];
        for(int k=0;k<3;k++){
            auto [A,D,C]=t.normal[k];
            p[k]=sign*(n*D-A*(j+(sign*A>0)));
            q[k]=(C*m-A*(lo+(A<0)))*n*(H/m);
            s[k]=A*n*(H/m);
        }
        auto [A,D,C]=t.density;
        L b=ceilq(sign*(D*n-A*(j+(sign*A<0))),n);
        for(int u=lo;u<=hi;u++){
            if(viable[u+m].empty())continue;
            L l=0,h=H/2;
            for(int k=0;k<3;k++){
                L a=q[k]-s[k]*(u-lo);
                if(p[k]>0)h=min(h,ceilq(a,p[k]));
                else if(p[k]<0)l=max(l,floorq(-a,-p[k]));
                else if(a<0)h=-1;
            }
            if(l>=h)continue;
            L g=C+ceilq(A*(u+(A>0)),m);
            for(auto [x,y]:viable[u+m]){
                if(x>=h)break;
                if(y<=l)continue;
                L r=max<L>(x,l),t0=min<L>(y,h);
                L first=max<L>(0,g+ceilq(b*r,H)),last=max<L>(0,g+ceilq(b*t0,H));
                counts[u+m]+=(t0-r)*(first+last);
            }
        }
    }
    L upper(L a,L b){
        int p=min<L>(2*m-1,m+floorq(a*m,n*d)),q=min<L>(2*m-1,m+floorq(b*m,n*d));
        check(0<=p&&p<=q);
        L best=0;
        for(int u=p;u<=q;u++)best=max(best,combined[u]);
        return best;
    }
    void add(int j,const vector<Pos>&cells,vector<L>&acc){
        fill(counts.begin(),counts.end(),0);
        for(int sign:{-1,1}){
            paint(j,sign);
            for(const auto&t:terms)project(t,j,sign);
        }
        for(int u=0;u<2*m;u++){
            L a=ceilq(counts[u],2LL*H*B/P);
            check(a>=0&&a<=32*P);
            grid[u]=int(a);
        }
        for(int u=0;u<2*m;u++){
            L a=grid[u],b=grid[2*m-1-u];
            combined[u]=share?ceilq((share-1)*a*a+(a+b)*(a+b),share):a*a;
        }
        for(size_t i=0;i<cells.size();i++){
            auto [a,b]=cells[i];
            for(int k:{0,1}){
                int v=b+(j<0),w=b+(j>=0);
                acc[i]+=upper(a*n+j*v+min(v,0),(a+1)*n+j*w+max(w,0));
                swap(a,b);
            }
        }
    }
};
int main(int argc,char**argv){
    check(argc==8);
    load(argv[1]);
    int th=atoi(argv[2]),n=atoi(argv[3]),m=atoi(argv[4]),d=atoi(argv[5]),goal=atoi(argv[6]);
    share=atoi(argv[7]);
    check(th>0&&th<=64&&100<=n&&n<=16384&&256<=m&&m<=16384&&H%m==0&&m%64==0);
    check(128<=d&&d<=4096&&H%d==0&&700<=goal&&goal<=8000);
    check(0<=share&&share<=10000);
    vector<int> angles;
    for(int j=0;j<n;j++){angles.push_back(j);angles.push_back(-j-1);}
    auto cells=initial(d);
    cout<<"polar "<<n<<" "<<m<<" "<<d<<" "<<goal<<" "<<share<<" "<<angles.size()<<endl;
    auto tick=chrono::steady_clock::now();
    L visits=0,largest=0;
    for(int i=0;i<240;i++){
        auto rows=occupied(cells,d);
        vector<vector<L>> sums(th,vector<L>(cells.size(),0));
        vector<thread> pool;
        atomic_int job=0;
        for(int q=0;q<th;q++)pool.emplace_back([&,q](){
            Pass stage(n,m,d,rows);
            while(true){
                int pos=job++;
                if(pos>=int(angles.size()))return;
                stage.add(angles[pos],cells,sums[q]);
            }
        });
        for(auto&t:pool)t.join();
        vector<Pos> next;
        U h=1000003;
        L x=0,low=L(1)<<62;
        for(size_t k=0;k<cells.size();k++){
            L a=0;
            for(auto&z:sums)a+=z[k];
            h=h*1000003+U(a);
            low=min(low,a);
            if(__int128_t(a)*608<__int128_t(goal)*n*P*P)x=max(x,a);
            else next.push_back(cells[k]);
        }
        visits+=cells.size();largest=max(largest,x);
        cout<<"step "<<i+1<<" "<<cells.size()<<" "<<next.size()<<" "<<x<<" "<<low<<" "<<h;
        cout<<" cost "<<.608*low/n/P/P<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-tick).count()<<endl;
        if(next.empty()){cout<<"PASS "<<i+1<<" "<<visits<<" "<<largest<<endl;return 0;}
        if(next.size()==cells.size()){cout<<"STUCK"<<endl;return 1;}
        cells.swap(next);
    }
    return 1;
}
