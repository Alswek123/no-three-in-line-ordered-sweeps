// Signed triangle-strip enclosures for the first residue class. All bounds integral.
#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <fstream>
#include <iostream>
#include <thread>
#include <utility>
#include <vector>
using namespace std;
using I=long long;
using W=__int128_t;

constexpr int S=1<<23, B=1<<16, P=1<<18;
void need(bool b){if(!b){cerr<<"check failed\n";abort();}}
I down(I a,I b){return a/b-(a%b<0);}
I up(I a,I b){return a/b+(a%b>0);}
struct Atom{
    array<int,3> x,y;
    I a,b,c;
};
vector<Atom> atoms;
void read(const char *path){
    int s,b,k;
    ifstream f(path);
    need(bool(f>>s>>b>>k)&&s==S&&b==B&&k==1400);
    for(int i=0;i<k;i++){
        Atom z;
        for(int r=0;r<3;r++){
            need(bool(f>>z.x[r]>>z.y[r]));
            need(abs(I(z.x[r]))<=S/2&&abs(I(z.y[r]))<=S/2);
        }
        need(bool(f>>z.a>>z.b>>z.c));
        for(I u:{z.a,z.b,z.c})need(-10000LL*B<=u&&u<=10000LL*B);
        atoms.push_back(z);
    }
    string tail;need(!(f>>tail));
}
using Span=pair<int,int>;
using Cell=pair<int,int>;
// Hit tests use the bounding box in four fixed normals. Signed y and x, no central fold.
vector<Cell> start_cells(int d){
    vector<unsigned char> marked(d*d);
    for(auto&t:atoms){
        auto [xl,xh]=minmax_element(t.x.begin(),t.x.end());
        auto [yl,yh]=minmax_element(t.y.begin(),t.y.end());
        int x0=max<I>(-d/2,down(I(*xl-1)*d,S)-1);
        int x1=min<I>(d/2-1,down(I(*xh+1)*d,S));
        int y0=max<I>(-d/2,down(I(*yl-1)*d,S)-1);
        int y1=min<I>(d/2-1,down(I(*yh+1)*d,S));
        int pl=S,ph=-S,ml=S,mh=-S;
        for(int j=0;j<3;j++){
            int a=t.x[j]+t.y[j],b=t.x[j]-t.y[j];
            pl=min(pl,a-2);ph=max(ph,a+2);ml=min(ml,b-2);mh=max(mh,b+2);
        }
        for(int x=x0;x<=x1;x++)for(int y=y0;y<=min(x,y1);y++){
            if(I(x+y)*S>I(ph)*d||I(x+y+2)*S<I(pl)*d)continue;
            if(I(x-y-1)*S>I(mh)*d||I(x-y+1)*S<I(ml)*d)continue;
            marked[(x+d/2)*d+(y+d/2)]=1;
        }
    }
    vector<Cell> cells;
    for(int x=-d/2;x<d/2;x++)for(int y=-d/2;y<=x;y++)
        if(marked[(x+d/2)*d+(y+d/2)])cells.emplace_back(x,y);
    return cells;
}
vector<vector<Span>> raster(const vector<Cell>&cells,int d){
    vector<unsigned char> data(d*d,0);
    vector<vector<Span>> ans(d);
    for(auto [a,b]:cells)for(int k:{0,1}){
        {int x=a,y=b;
            need(-d/2<=x&&x<d/2&&-d/2<=y&&y<d/2);
            data[(y+d/2)*d+(x+d/2)]=1;
        }
        swap(a,b);
    }
    for(int i=0;i<d;i++){
        for(int l=0;l<d;){
            if(!data[i*d+l]){l++;continue;}
            int r=l+1;
            while(r<d&&data[i*d+r])r++;
            ans[i].emplace_back(l-d/2,r-d/2);l=r;
        }
    }
    return ans;
}
template<class F> void minus_spans(const vector<Span>&a,const vector<Span>&b,F step){
    size_t j=0;
    for(auto [l,r]:a){
        while(l<r){
            while(j<b.size()&&b[j].second<=l)j++;
            if(j==b.size()||b[j].first>=r){step(l,r);break;}
            if(l<b[j].first)step(l,b[j].first);
            l=b[j].second;
        }
    }
}
struct Work{
    const int d,N,M;
    const vector<vector<Span>>&runs;
    vector<vector<Span>> live;
    vector<int> entering,table,Q;
    vector<I> win,score;
    vector<I> total;
    Work(int d_,int n_,int m_,const vector<vector<Span>>&r):d(d_),N(n_),M(m_),runs(r),
        live(2*M),entering(2*M),table(2*M),Q(2*M),win(2*M),score(2*M),total(2*M){}
    // For every bin of offsets, enclose all possible denoted y values by row strips.
    void intervals(int j){
        for(auto&v:live)v.clear();
        vector<Span> prev,now;
        for(int i=0;i<=d;i++){
            now.clear();
            int y=i-d/2;
            if(i<d)for(auto [a,b]:runs[i]){
                int v=y+int(j<0),w=y+int(j>=0);
                I lo=I(a)*N+j*v+min(0,v),hi=I(b)*N+j*w+max(0,w);
                int l=int(max<I>(0,M-1+up(lo*M,N*d)));
                int r=int(min<I>(2*M,M+1+down(hi*M,N*d)));
                if(l>=r)continue;
                if(!now.empty()&&now.back().second>=l)now.back().second=r;
                else now.emplace_back(l,r);
            }
            minus_spans(now,prev,[&](int l,int r){
                for(int u=l;u<r;u++)entering[u]=y*(S/d);
            });
            minus_spans(prev,now,[&](int l,int r){
                for(int u=l;u<r;u++)live[u].emplace_back(entering[u],y*(S/d));
            });
            prev.swap(now);
        }
    }
    // Extremal y of the rounded triangle in a vertical strip. Round toward the extreme vertex.
    template<bool low> static int ext(const array<int,3>&r,const array<int,3>&y,int a,int l,int h){
        if(l<=r[a]&&r[a]<=h)return y[a];
        int z=r[a]<l?l:h;
        int best=low?S:-S;
        for(int b=0;b<3;b++){
            if((r[a]<z&&z<=r[b])||(r[a]>z&&z>=r[b])){
                int t=y[a]+int(I(z-r[a])*(y[b]-y[a])/(r[b]-r[a]));
                best=low?min(best,t):max(best,t);
            }
        }
        // The third edge can beat both edges incident to vertex a.
        int b=(a+1)%3,c=(a+2)%3;
        if((low&&y[b]>y[c])||(!low&&y[b]<y[c]))swap(b,c);
        if((r[b]<z&&z<=r[c])||(r[b]>z&&z>=r[c])||r[b]==z){
            int t=y[b];
            if(r[b]!=z)t+=int(I(z-r[b])*(y[c]-y[b])/(r[c]-r[b]));
            best=low?min(best,t):max(best,t);
        }
        need(-S/2<=best&&best<=S/2);
        return best;
    }
    void project(int j){
        const int D=S/M;
        fill(total.begin(),total.end(),0);
        for(const Atom&t:atoms){
            const auto& y=t.y;
            int ia=int(min_element(y.begin(),y.end())-y.begin()),ib=int(max_element(y.begin(),y.end())-y.begin());
            int m=max(abs(y[ia]),abs(y[ib]))+1;
            array<int,3> r;
            for(int k=0;k<3;k++)r[k]=t.x[k]+int(down(I(2*j+1)*y[k],2*N));
            int e=int(up(m,2*N))+4;
            int l0=max(-M,int(down(*min_element(r.begin(),r.end())-e,D))-1);
            int h0=min(M-1,int(down(*max_element(r.begin(),r.end())+e,D)));
            if(h0<l0)continue;
            I b=t.b-down(t.a*(2*j+1),2*N);
            I c=t.c+1+up(abs(t.a)*m,I(2*N)*S);
            // A nominal line has x = z - (j+1/2)y/N. Relax both slope and offset.
            for(int u=l0;u<=h0;u++){
                if(live[M+u].empty())continue;
                int l=u*D-e,h=(u+1)*D+e;
                if(l>*max_element(r.begin(),r.end())||h<*min_element(r.begin(),r.end()))continue;
                int a=ext<true>(r,y,ia,l,h)-1,q=ext<false>(r,y,ib,l,h)+1;
                I g=c+up(t.a*(u+(t.a>0)),M);
                for(auto [aa,bb]:live[M+u]){
                    if(aa>=q)break;
                    if(bb<=a)continue;
                    int x=max(aa,a),z=min(bb,q);
                    I s=max<I>(0,g+up(b*x,S)),v=max<I>(0,g+up(b*z,S));
                    total[M+u]+=(s+v)*(z-x);
                }
            }
        }
        for(int u=0;u<2*M;u++){
            I a=up(total[u],2LL*S*B/P);
            need(0<=a&&a<=24*P);
            table[u]=int(a);
        }
    }
    // A fixed window long enough for every pivot square at this slope.
    void maxima(int j){
        int L=int(up(I(M)*(N+max(j+1,-j)),I(N)*d)+up(M,2*N)+1);
        for(int u=0;u<2*M;u++){
            I a=table[u];
            score[u]=a*a;
        }
        int a=0,b=0;
        for(int u=2*M-1;u>=0;u--){
            if(a<b&&Q[a]>=u+L)a++;
            while(a<b&&score[Q[b-1]]<=score[u])b--;
            Q[b++]=u;
            win[u]=score[Q[a]];
        }
    }
    I query(int j,int x,int y){
        int v=y+(j<0);
        I a=I(x)*N+j*v+min(0,v);
        int l=min(2*M-1,M+int(down(a*M,N*d)));
        need(l>=0);
        return win[l];
    }
    void evaluate(int j,const vector<Cell>&cells,vector<I>&scores){
        intervals(j);project(j);maxima(j);
        for(size_t i=0;i<cells.size();i++){
            auto [x,y]=cells[i];
            scores[i]+=query(j,x,y)+query(j,y,x);
        }
    }
};
int main(int argc,char**argv){
    need(argc==8);
    read(argv[1]);
    int nth=atoi(argv[2]),N=atoi(argv[3]),M=atoi(argv[4]);
    int d=atoi(argv[5]),goal=atoi(argv[6]),lo=atoi(argv[7]);
    need(nth>0&&nth<=64&&N>=100&&N<=32768&&M>=256&&M<=32768&&S%M==0);
    need(d>=16&&d<=4096&&S%d==0&&lo>=0&&lo<N);
    need(goal>=700&&goal<=2000);
    vector<int> js;
    for(int j=-N;j<N;j++)if(j>=lo||j< -lo)js.push_back(j);
    cout<<"strips "<<N<<" "<<M<<" "<<d<<" "<<goal<<" "<<lo<<" "<<js.size()<<endl;
    vector<Cell> cells=start_cells(d);
    auto start=chrono::steady_clock::now();
    I total=0,peak=0;
    for(int step=1;step<=300;step++){
        auto runs=raster(cells,d);
        vector<vector<I>> batch(nth,vector<I>(cells.size(),0));
        vector<thread> threads;
        atomic_int ix=0;
        for(int q=0;q<nth;q++)threads.emplace_back([&,q](){
            Work Wk(d,N,M,runs);
            while(true){
                int h=ix++;if(h>=int(js.size()))break;
                Wk.evaluate(js[h],cells,batch[q]);
            }
        });
        for(auto&w:threads)w.join();
        vector<Cell> next;
        I mx=0,lo=I(1)<<62;
        uint64_t hash=14695981039346656037ULL;
        for(size_t i=0;i<cells.size();i++){
            I v=0;
            for(int h=0;h<nth;h++)v+=batch[h][i];
            auto [x,y]=cells[i];
            for(I a:{I(x),I(y),v})hash=(hash^uint64_t(a))*1099511628211ULL;
            lo=min(lo,v);
            if(W(608)*v<W(goal)*N*P*P)mx=max(mx,v);
            else next.push_back(cells[i]);
        }
        total+=cells.size();peak=max(peak,mx);
        cout<<"round "<<step<<" "<<d<<" "<<cells.size()<<" "<<next.size()<<" "<<mx<<" "<<lo<<" "<<hash;
        cout<<" cost "<<(0.608*lo/N/P/P)<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
        if(next.empty()){cout<<"PASS "<<step<<" "<<total<<" "<<peak<<endl;return 0;}
        if(next.size()==cells.size()){cout<<"STUCK"<<endl;return 1;}
        cells.swap(next);
    }
    return 1;
}
