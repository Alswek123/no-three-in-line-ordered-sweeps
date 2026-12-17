// Lower bounds on the three closed pieces by angle integration on pivot triangles.
// clang++ -O3 -std=c++20 -pthread -ftrapv supports.cpp -o supports
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <thread>
#include <string>
#include <vector>
using namespace std;
using I=long long;
using W=__int128_t;
using U=unsigned long long;
template<class T>T down(T v,T d){return v/d-(v%d<0);}
template<class T>T up(T v,T d){return v/d+(v%d>0);}
void need(bool a,const char* e){if(!a){cerr<<e<<endl;exit(1);}}
constexpr I scale=1000000;
constexpr int Nmax=1200,Jmax=128,Kmax=640;
int N=128,J,K;
int Q[Jmax][2*Kmax+1];

void load(string f){
    ifstream in(f); I k;
    need(bool(in>>J>>K>>k)&&0<J&&J<=Jmax&&0<K&&K<=Kmax&&k==scale,"header");
    for(int j=0;j<J;j++)for(int i=0;i<=K;i++){
        int x; need(bool(in>>x)&&0<=x&&x<=64*scale,"value");
        Q[j][K-i]=Q[j][K+i]=x;
    }
    in>>ws;need(in.eof(),"end");
}
struct Pt{int x,y;};
Pt operator+(Pt a,Pt b){return {a.x+b.x,a.y+b.y};}
using Tri=array<Pt,3>;
using Vec=array<I,3>;
using Tot=array<W,3>;
// Coordinates are scaled by n. Recognize three slightly enlarged
// closed pieces. A triangle is discarded only if it misses all three.
bool relevant(const Tri &p,I n) {
    I xl=n, xh=0, yl=n, yh=0, sl=n, sh=0, dl=n, dh=0;
    for(auto P:p){
        I x=P.x,y=P.y;
        xl=min(xl,x);xh=max(xh,x);
        yl=min(yl,y);yh=max(yh,y);
        sl=min(sl,x+y);sh=max(sh,x+y);
        dl=min(dl,x-y);dh=max(dh,x-y);
    }
    I u=10000000;
    if(yh*u>=3307010*n && xl*u<=4577107*n &&
       sh*u>=7566593*n && sl*u<=8201641*n) return true;
    if(xl*u<=7884117*n && xh*u>=4577106*n && yl*u<=3307011*n &&
       dh*u>=2750930*n && dl*u<=7566594*n &&
       (sl*u<=7566594*n || sh*u>=8201640*n)) return true;
    return false;
}

// Twice the integral of a positive part. A negative jump requires rounding up.
I upper(I a,I b){
    if(a<=0&&b<=0)return 0;
    if(a>=0&&b>=0)return a+b;
    I c=max(a,b);
    return I(up<W>(W(c)*c,c-min(a,b)));
}
// Twice the integral of a line over [0,v/w], where 0<v<w.
I prefix(I a,I b,I v,I w){
    return I(down<W>((W(2)*a*w+W(b-a)*v)*v,W(w)*w));
}
void angle(Tot& t,const Tri &p,I den,bool sw,int sign){
    Vec l,s,r;
    for(int i=0;i<3;i++){
        I x=p[i].x,y=p[i].y;
        if(sw)swap(x,y);
        l[i]=2*J*K*x;
        s[i]=K*(sign*y-x);
    }
    for(int j=0;j<J;j++){
        I lo=l[0],hi=lo;
        for(int i=0;i<3;i++){
            r[i]=l[i]+s[i];
            lo=min({lo,l[i],r[i]});hi=max({hi,l[i],r[i]});
        }
        int k=int(min<I>(K-1,down<I>(lo,den)));
        need(k>=-K&&hi<=K*den,"projection");
        const int *q=Q[j]+K;
        I base=2*den*q[k],slope=q[k+1]-q[k];
        for(int i=0;i<3;i++)
            t[i]+=W(base)+W(l[i]+r[i]-2*k*den)*slope;
        // Include every interior knot of this signed projection interval.
        for(k++;k*den<hi;k++){
            I jump=q[k-1]+q[k+1]-2*q[k];
            if(!jump)continue;
            I m=k*den;
            if(jump<0){
                for(int i=0;i<3;i++)t[i]+=W(jump)*upper(l[i]-m,r[i]-m);
            }else{
                I a=l[0]+l[1]+l[2]-3*m,b=r[0]+r[1]+r[2]-3*m;
                if(a<=0&&b<=0)continue;
                for(int i=0;i<3;i++){
                    I u=l[i]-m,v=r[i]-m;
                    I lh=a>=0&&b>=0?u+v:(a>0?prefix(u,v,a,a-b):prefix(v,u,b,b-a));
                    t[i]+=W(jump)*lh;
                }
            }
        }
        l=r;
    }
}
I score(const Tri& a,I n){
    I den=2*J*n;
    if(!relevant(a,n))return -1;
    Tot z={};
    for(int i=0;i<3;i++){
        auto [x,y]=a[i];
        need(y>=0&&y<=x&&x+y<=n,"domain");

    }
    for(bool sw:{false,true})for(int sign:{1,-1})angle(z,a,den,sw,sign);
    I z0=I(down<W>(*min_element(z.begin(),z.end()),W(8)*J*den));
    need(z0>=0,"negative score");return z0;
}

int main(int argc,char**argv){
    need(argc==4,"usage: supports table target threads");
    load(argv[1]);I goal=stoll(argv[2]);int nt=stoi(argv[3]);
    need(1<=nt&&nt<=64&&goal>0&&goal<=10000*scale,"arguments");
    vector<Tri> list;
    for(int i=0;i<N;i++)for(int j=0;j<=i&&i+j<N;j++){
        int x=2*i,y=2*j;
        array<Pt,4> p={Pt{x,y},Pt{x+2,y},Pt{x+2,y+2},Pt{x,y+2}};
        for(int k=0;k<4;k++){
            auto within=[](Pt z){return z.x>=z.y&&z.x+z.y<=2*N;};
            if(within(p[k])&&within(p[(k+1)%4]))
                list.push_back({p[k],p[(k+1)%4],Pt{x+1,y+1}});
        }
    }
    need(list.size()==size_t(N*N),"tiling");
    cout<<"target "<<goal<<" N "<<N<<" J "<<J<<" K "<<K<<endl;
    I visits=0,leaves=0,best=I(1)<<58;
    for(I n=2*N;n<=I(4096)*N;n*=2){
        size_t sz=list.size();need(sz<=5000000,"list");
        vector<I> scores(sz);
        atomic<size_t> next(0);
        auto task=[&](){
            while(true){
                size_t i=next.fetch_add(1);
                if(i>=sz)break;
                scores[i]=score(list[i],n);
            }
        };
        vector<thread> pool;
        for(int i=1;i<nt;i++)pool.emplace_back(task);
        task();for(auto& w:pool)w.join();
        I cnt=0,dropped=0,low=I(1)<<58,worst=low;U hash=0;
        Tri pt{},wt{};
        vector<Tri> other;
        for(size_t j=0;j<sz;j++){
            auto p=list[j];I v=scores[j];
            hash=hash*1000003+U(v);
            if(v<0){need(v==-1,"invalid score");dropped++;continue;}
            if(v>=goal){
                cnt++;
                if(v<low){pt=p;low=v;}
                continue;
            }
            if(v<worst){wt=p;worst=v;}
            for(int l=0;l<3;l++)other.push_back({p[l]+p[l],p[l]+p[(l+1)%3],p[l]+p[(l+2)%3]});
            other.push_back({p[0]+p[1],p[1]+p[2],p[2]+p[0]});
        }
        cout<<"n "<<n<<" visited "<<sz<<" outside "<<dropped<<" accept "<<cnt<<" split "<<other.size()/4<<" digest "<<hash;
        if(cnt){
            cout<<" low "<<low;
            for(auto p:pt)cout<<" "<<p.x<<" "<<p.y;
        }
        if(!other.empty()){
            cout<<" failed "<<worst;
            for(auto p:wt)cout<<" "<<p.x<<" "<<p.y;
        }
        cout<<endl;
        visits+=sz;leaves+=cnt;best=min(best,low);
        if(other.empty()){
            cout<<"PASS visits "<<visits<<" leaves "<<leaves<<" lower "<<best<<endl;
            return 0;
        }
        if(n>=16*N&&other.size()>=600000)break;
        list.swap(other);
    }
    cerr<<"INCOMPLETE"<<endl;
    return 2;
}
