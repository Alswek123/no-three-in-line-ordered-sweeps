/* Four local rectangles, linked by the two integer diagonals.
 * Input: m and one or more rows U V F G a b c d.
 * Independent exact maximum by enumerating the two opposite rectangles
 * and intersecting ordered lists of compatible patterns for each neighbor.
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
struct Pattern {
    int size,need;
    int diag[2][7];
};
struct Bits {
    vector<uint64_t> v;
    Bits(size_t n=0):v((n+63)/64) {}
    void put(int x){ v[x/64]|=uint64_t(1)<<(x%64); }
};
static vector<Pattern> P;
static vector<int> choices[4];
static Bits allow[4];
static vector<Bits> adj[2][3];
static int m;
static void init(){
    for (unsigned w=0;w<(1u<<(m*m));++w){
        Pattern p{};
        int X[4]{},Y[4]{};
        bool ok=true;
        for(int i=0;i<m*m;++i) if((w>>i)&1u){
            int x=i/m,y=i%m;
            if(++X[x]>2 || ++Y[y]>2 || ++p.diag[0][x-y+m-1]>2 || ++p.diag[1][x+y]>2) {ok=false;break;}
            p.size++;
            p.need|=int(x==m-1)+2*int(y==m-1);
        }
        if(ok) P.push_back(p);
    }
    sort(P.begin(),P.end(),[](const auto& a,const auto& b){return a.size>b.size;});
    int n=int(P.size());
    for(int r=0;r<4;++r){
        allow[r]=Bits(n);
        for(int i=0;i<n;++i)if((r&P[i].need)==P[i].need){
            choices[r].push_back(i);
            allow[r].put(i);
        }
    }
    for(int k=0;k<2;++k)for(int d=-1;d<=1;++d){
        auto& v=adj[k][d+1];
        v.assign(n,Bits(n));
        for(int i=0;i<n;++i)for(int j=0;j<n;++j){
            bool ok=true;
            for(int a=max(d,0);a<2*m-1+min(d,0);++a)
                if(P[i].diag[k][a]+P[j].diag[k][a-d]>2){ok=false;break;}
            if(ok) v[i].put(j);
        }
    }
}
static int first(const Bits& a,const Bits& b,const Bits& c,int at_least){
    for(size_t i=0;i<a.v.size() && P[64*i].size>=at_least;++i){
        uint64_t z=a.v[i]&b.v[i]&c.v[i];
        if(z) return P[64*i+countr_zero(z)].size;
    }
    return -100;
}
static int solve(int u,int v,int f,int g,int a,int b,int c,int d){
    int best=0;
    auto cap=[](int t){return P[choices[t].front()].size;};
    for(int x:choices[u]){
        if(P[x].size+cap(g)+cap(v)+cap(f)<=best)break;
        const Bits& v1=adj[0][1+a][x];
        const Bits& f1=adj[1][1+c][x];
        int vh=first(v1,allow[v],allow[v],0),fh=first(f1,allow[f],allow[f],0);
        for(int y:choices[g]){
            int pairsize=P[x].size+P[y].size;
            if(pairsize+vh+fh<=best)break;
            int vs=first(v1,allow[v],adj[1][1-b][y],best+1-pairsize-fh);
            if(vs+pairsize+fh<=best)continue;
            int fs=first(f1,allow[f],adj[0][1-d][y],best+1-pairsize-vs);
            best=max(best,pairsize+vs+fs);
        }
    }
    return best;
}
int main(){
    if(!(cin>>m) || (m!=3 && m!=4))return 1;
    init();
    int u,v,f,g,a,b,c,d;
    while(cin>>u>>v>>f>>g>>a>>b>>c>>d){
        if(min({u,v,f,g})<0 || max({u,v,f,g})>3 ||
           min({a,b,c,d})<-1 || max({a,b,c,d})>1) return 2;
        cout<<solve(u,v,f,g,a,b,c,d)<<"\n";
    }
    return 0;
}
