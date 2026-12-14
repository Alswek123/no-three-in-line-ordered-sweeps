// Certify upper bounds for the two angular integrals in directions.md.
// All decisions use integer arithmetic. Compile with -ftrapv.
// The driver layers.py constructs and validates the input in the cubic field.
#include <iostream>
#include <fstream>
#include <algorithm>
#include <utility>
#include <vector>
#include <array>
#include <thread>
#include <atomic>
#include <cstdint>
#include <string>
#include <cstdlib>
using namespace std;
using I=long long;
using W=__int128_t;
constexpr I P=1LL<<20;
void need(bool b){if(!b){cerr<<"check failed\n";abort();}}
I down(I a,I b){return a/b-(a%b<0);}
I up(I a,I b){return a/b+(a%b>0);}
struct Pair{I l,h;};
struct Atom{I w;array<Pair,3>x,y;};
vector<Atom> atoms;
I S;
constexpr int N=4800,M=4800;
vector<vector<int>> grid;
int read(const char *path){
    ifstream f(path);
    int k;
    need(bool(f>>S>>k)&&S==100000000000LL&&k>0&&k<100000);
    for(int i=0;i<k;i++){
        Atom z;
        need(bool(f>>z.w)&&z.w>0&&z.w<S);
        for(int r=0;r<3;r++){
            need(bool(f>>z.x[r].l>>z.x[r].h>>z.y[r].l>>z.y[r].h));
            for(auto v:{z.x[r],z.y[r]})need(-S<=v.l&&v.l<=v.h&&v.h<=S);
        }
        atoms.push_back(z);
    }
    string tail;
    need(!(f>>tail));
    return k;
}
Pair projection(Pair x,Pair y,I j){
    return {x.l+down(min(y.l*j,y.l*(j+1)),N),x.h+up(max(y.h*j,y.h*(j+1)),N)};
}
inline I upper_ratio(I val,I den){
    if(den<=0||val>=den)return P;
    if(val<=0)return 0;
    return (P*val+den-1)/den;
}
void row(int j){
    vector<I>D(M+1);
    for(int i=0;i<=M;i++)D[i]=S*i/M;
    vector<int> total(M),seen(M);
    for(const auto &tri:atoms){
        Pair z[3];
        for(int i=0;i<3;i++)z[i]=projection(tri.x[i],tri.y[i],j);
        I lo=min({z[0].l,z[1].l,z[2].l}),hi=max({z[0].h,z[1].h,z[2].h});
        if(hi<0||lo>S)continue;
        I width=max({z[0].l,z[1].l,z[2].l})-min({z[0].h,z[1].h,z[2].h});
        need(width>0);
        I H=up(tri.w*P,width);need(H>0&&H<200*P);
        int left=max<I>(0,down(M*lo,S)),right=min<I>(M-1,down(M*hi,S));
        // For each admissible knot order consider both spans by reflection.
        // Bound interiors, then extend by lower semicontinuity.
        for(int i=0;i<3;i++)for(int b=0;b<3;b++)if(i!=b){
            int c=3-i-b;
            auto a=z[i],v=z[b],w=z[c];
            if(a.l>v.h||a.l>w.h||v.l>w.h)continue;
            for(int sg:{1,-1}){
                Pair l=sg==1?a:Pair{-w.h,-w.l};
                Pair r=sg==1?v:Pair{-v.h,-v.l};
                Pair s=sg==1?w:Pair{-a.h,-a.l};
                int m=sg==1?i:c;
                int start=max<I>(left,down(M*(sg==1?l.l:-r.h),S));
                int end=min<I>(right,down(M*(sg==1?r.h:-l.l),S));
                if(start>end)continue;
                for(int u=start;u<=end;u++){
                    I x=sg==1?D[u]:-D[u+1]-1;
                    I y=sg==1?D[u+1]+1:-D[u];
                    I X=upper_ratio(y-l.l,r.l-l.l);
                    I f;
                    if(m==0){
                        I bot=s.h-l.h;
                        I Y=(x>l.h && bot>0)? min<I>(P,(x-l.h)*P/bot):0;
                        I T=2*P-Y;
                        f=(2*X<T)?X*(T-X):(T*T+3)/4;
                    }else if(b==0)f=X*X;
                    else f=X*upper_ratio(y-l.l,s.l-l.l);
                    need(f>=0&&f<=P*P);
                    // Round in two stages to stay in signed 64-bit.
                    I factor=(f+P-1)/P;
                    int val=int((H*factor+P-1)/P);
                    seen[u]=max(seen[u],val);
                }
            }
        }
        for(int i=left;i<=right;i++){
            total[i]+=seen[i];
            need(total[i]<=40*P);
            seen[i]=0;
        }
    }
    for(int r:total)need(r>=0&&r<=40*P);
    grid[j].swap(total);
}
vector<vector<vector<int>>> rm;
void make_tree(){
    rm.push_back(std::move(grid));
    for(int t=2;t<=M;t*=2){
        vector<vector<int>> next(N);
        auto &v=rm.back();
        for(int j=0;j<N;j++){
            next[j].resize(M);
            for(int i=0;i+t<=M;i++)next[j][i]=max(v[j][i],v[j][i+t/2]);
        }
        rm.push_back(std::move(next));
    }
}
I query(int j,I a,I b,I L){
    if(a<0){I v=a;a=min<I>(0,b)*(-1);b=max(-v,b);}
    need(0<=a&&a<=b&&b<=L);
    int l=min<I>(M-1,a*M/L),r=min<I>(M-1,b*M/L);
    need(l>=0&&l<=r);
    int p=31-__builtin_clz(unsigned(r-l+1));
    return max(rm[p][j][l],rm[p][j][r-(1<<p)+1]);
}
constexpr I MAXC=16384;
// One score is for the entire angular domain. The other uses
// [0,3/16] union [47/80,1], of length 3/5.
Pair score(I x,I y,I d){
    I full=0,part=0;
    for(int j=0;j<N;j++){
        for(int k:{0,1}){
            I a=query(j,N*x+j*y,N*(x+1)+(j+1)*(y+1),N*d);
            I b=query(j,N*x-(j+1)*(y+1),N*(x+1)-j*y,N*d);
            full+=a*a+b*b;
            if(j<900||j>=2820)part+=a*a+b*b;
            swap(x,y);
        }
    }
    return {full,part};
}

// A cell is retained whenever it can meet the support verified by layers.py.
bool possible(int x,int y,int d,int lo,int hi){
    if(y>x || 1000*x>hi*d || 1000*(x+1)<lo*d)return false;
    bool outer=(1000*(x-y-1)<=331*d && 1000*(x+y+2)>=457*d &&
        1000*(x+y)<=789*d && 1000*(x+1)>=228*d &&
        (1000*x<=379*d || 1000*(x+1)>=410*d));
    bool middle=(1000*(x+1)>=378*d && 1000*x<=411*d && 1000*y<=64*d);
    return outer||middle;
}

bool enough(Pair z){
    return W(608)*z.l<W(7000)*N*P*P && W(608)*z.h<W(3000)*N*P*P;
}

int main(int argc,char**argv){
    need(argc==5);
    int k=read(argv[1]);
    int nth=atoi(argv[2]),lo=atoi(argv[3]),hi=atoi(argv[4]);
    need(nth>0&&nth<=64&&0<=lo&&lo<hi&&hi<=500);
    grid.resize(N);
    atomic_int ix=0;
    vector<thread> workers;
    for(int z=0;z<nth;z++)workers.emplace_back([&](){
        while(true){int j=ix++;if(j>=N)break;row(j);}
    });
    for(auto &w:workers)w.join();
    make_tree();
    cout<<"layer "<<lo<<" "<<hi<<" atoms "<<k<<" bins "<<N<<" "<<M<<endl;
    using B=pair<int,int>;
    vector<B> jobs;
    for(int x=0;x<16;x++)for(int y=0;y<=x;y++)jobs.emplace_back(x,y);
    for(int d=32;d<=MAXC;d*=2){
        vector<Pair> scores(jobs.size(),Pair{0,0});
        workers.clear();ix=0;
        for(int z=0;z<nth;z++)workers.emplace_back([&](){
            while(true){
                int i=ix++;if(i>=int(jobs.size()))break;
                auto [x,y]=jobs[i];
                if(possible(x,y,d,lo,hi))scores[i]=score(x,y,d);
            }
        });
        for(auto&w:workers)w.join();
        I full=0,part=0;
        uint64_t digest=14695981039346656037ULL;
        vector<B> next;
        for(size_t j=0;j<jobs.size();j++){
            auto [x,y]=jobs[j];
            Pair z=scores[j];
            for(I v:{I(x),I(y),z.l,z.h})digest=(digest^uint64_t(v))*1099511628211ULL;
            if(enough(z)){
                full=max(full,z.l);part=max(part,z.h);
            }else{
                for(int s:{0,1})for(int t:{0,1})next.emplace_back(2*x+s,2*y+t);
            }
        }
        cout<<d<<" "<<jobs.size()<<" "<<next.size()/4<<" "<<full<<" "<<part<<" "<<digest<<endl;
        if(next.empty()){cout<<"PASS\n";return 0;}
        if(next.size()>100000)return 1;
        jobs.swap(next);
    }
    return 1;
}
