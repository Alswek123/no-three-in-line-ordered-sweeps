// Symmetric differences of q+3 lines. Exact search for a counterexample.
// Points are canonical homogeneous vectors over the prime field.
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <ctime>
#include <cstdint>
#include <cassert>
using namespace std;
constexpr int Q=24,N=Q*Q+Q+1,L=Q+4;
struct V { int x,y,z; };
int q,n,m,cap,ix[Q][Q][Q],inv[Q],joinp[N][N],cnt[N],rays[N][Q+1],nr[N],rows[N][Q+1];
V vec[N],normal[Q][Q][Q],crossp[N][N];
int selected[L],used[N],basecost[N],conf[N][N],maskp[N];
unsigned long long frames[L],arcs[L],nodes[L],tests[L],counts[L];
int sk,ek,depth;
clock_t t0;
int addv(V u){
  assert(n<N);
  vec[n]=u;return n++;
}
int dot(V a,V b){return (a.x*b.x+a.y*b.y+a.z*b.z)%q;}
V cross(V a,V b){return {((a.y*b.z-a.z*b.y)%q+q)%q,((a.z*b.x-a.x*b.z)%q+q)%q,((a.x*b.y-a.y*b.x)%q+q)%q};}
void init(){
  for(int i=1;i<q;i++){
    for(int j=1;j<q;j++)if(i*j%q==1)inv[i]=j;
    assert(inv[i]);
  }
  addv({1,0,0});addv({0,1,0});addv({0,0,1});addv({1,1,1});
  for(int a=0;a<q;a++)for(int b=0;b<q;b++)if((a||b)&&(a!=1||b!=1))addv({a,b,1});
  for(int a=1;a<q;a++)addv({1,a,0});
  assert(n==q*q+q+1);
  for(int p=0;p<n;p++){
    V a=vec[p];
    for(int j=1;j<q;j++)ix[j*a.x%q][j*a.y%q][j*a.z%q]=p;
    for(int i=0;i<n;i++)if(!dot(a,vec[i]))rays[p][nr[p]++]=i;
    assert(nr[p]==q+1);
  }
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)if(a!=b){
    V w=cross(vec[a],vec[b]);crossp[a][b]=w;
    int u=ix[w.x][w.y][w.z];joinp[a][b]=u;
    assert(!dot(vec[u],vec[a])&&!dot(vec[u],vec[b]));
  }
}
void insertpoint(int p,int add){
  used[p]+=add;
  for(int i=0;i<=q;i++)cnt[rays[p][i]]+=add;
}
int cost(int p){
  int v=0;for(int i=0;i<=q;i++)v+=cnt[rays[p][i]]/2;
  return v;
}
bool canon(int k){
  frames[k]++;
  for(int i=0;i<k;i++)for(int j=0;j<k;j++)if(i!=j)
  for(int h=0;h<k;h++)if(h!=i&&h!=j){
    V a=crossp[selected[j]][selected[h]], b=crossp[selected[h]][selected[i]],c=crossp[selected[i]][selected[j]];
    for(int d=0;d<k;d++)if(d!=i&&d!=j&&d!=h){
      V w=vec[selected[d]];
      int u=inv[dot(a,w)],v=inv[dot(b,w)],s=inv[dot(c,w)];assert(u&&v&&s);
      int rem[L],nr=0;
      for(int x=0;x<k;x++)if(x!=i&&x!=j&&x!=h&&x!=d){
        V z=vec[selected[x]];
        int p=ix[dot(a,z)*u%q][dot(b,z)*v%q][dot(c,z)*s%q];
        assert(p>=4);
        if(p<selected[4])return false;
        rem[nr++]=p;
      }
      sort(rem,rem+nr);
      if(lexicographical_compare(rem,rem+nr,selected+4,selected+k))return false;
    }
  }
  return true;
}
struct Entry {int p,c;};
Entry can[L][N];
void extend(int k,int sz,int need,int budget){
  nodes[depth]++;
  assert(need>0);
  if(sz<need||budget<need)return;
  Entry *pool=can[k];
  int minsum=0;
  // stable counting sort by current cost
  int bucks[Q+1]={},starts[Q+1]={};Entry aux[N];
  for(int i=0;i<sz;i++){assert(0<pool[i].c&&pool[i].c<=q);bucks[pool[i].c]++;}
  int left=need;
  for(int a=1;a<=q;a++){
    int use=min(bucks[a],left);minsum+=a*use;left-=use;
    starts[a]=starts[a-1]+bucks[a-1];
  }
  if(minsum>budget)return;
  for(int i=0;i<sz;i++)aux[starts[pool[i].c]++]=pool[i];
  for(int i=0;i<=sz-need;i++){
    if(minsum>budget)break;
    if(i+need<sz)minsum+=aux[i+need].c-aux[i].c;
    int p=aux[i].p,newcap=budget-aux[i].c;
    selected[k]=p;
    if(need==1){
      insertpoint(p,1);
      int o=0,w=0; for(int a=0;a<n;a++){o+=cnt[a]%2;w+=((cnt[a]-1)*(cnt[a]-1))/4;}
      assert(o==4*w-m&&w<=cap);
      printf("EXAMPLE q=%d odd=%d cost=%d size=%d\n",q,o,w,k+1);
      for(int j=0;j<=k;j++){V x=vec[selected[j]];printf("[%d,%d,%d] ",x.x,x.y,x.z);}puts("");exit(2);
    }
    int newsize=0,limit=newcap-(need-2)*aux[i].c;
    for(int j=i+1;j<sz&&aux[j].c<=limit;j++){
      int a=aux[j].p;
      if(conf[p][a])continue;
      int c=aux[j].c+(cnt[joinp[p][a]]&1);
      if(c<=limit)can[k+1][newsize++]={a,c};
    }
    if(newsize>=need-1){
      insertpoint(p,1);extend(k+1,newsize,need-1,newcap);insertpoint(p,-1);
    }
  }
}
void check(int k){
  depth=k;
  int ncan=0;
  for(int i=0;i<n;i++)if(!used[i]){
    int c=cost(i);basecost[i]=c;
    if(!c||c>cap-(m-k-1))continue;
    maskp[i]=0;
    if(c==1)for(int j=0;j<k;j++)if(cnt[joinp[i][selected[j]]]==2)maskp[i]|=1<<j;
    for(int j=0;j<ncan;j++){
      int a=can[k][j].p;
      conf[a][i]=conf[i][a]=((maskp[i]&maskp[a])!=0 && cnt[joinp[i][a]]==0);
    }
    can[k][ncan++]={i,c};
  }
  tests[k]+=ncan;
  if(ncan>=m-k)extend(k,ncan,m-k,cap);
}
void explore(int k){
  arcs[k]++;
  if(k>=sk&&k<=ek)check(k);
  if(k>=ek||k>=q+1)return;
  for(int p=selected[k-1]+1;p<n;p++){
    if(cost(p))continue;
    selected[k]=p;
    if(!canon(k+1))continue;
    insertpoint(p,1);explore(k+1);insertpoint(p,-1);
  }
}
int main(int argc,char**argv){
  t0=clock();assert(argc>=2);
  q=atoi(argv[1]);assert(q<Q&&q>=5&&q%2==1);
  init();m=q+3;cap=q-2;
  sk=argc>=3?atoi(argv[2]):5;ek=argc>=4?atoi(argv[3]):q+1;
  if(argc>=5)cap=atoi(argv[4]);
  assert(m<=L);
  for(int i=0;i<4;i++){selected[i]=i;insertpoint(i,1);}
  explore(4);
  for(int i=4;i<=ek;i++)printf("k=%2d frames=%llu arcs=%llu candidates=%llu nodes=%llu\n",i,frames[i],arcs[i],tests[i],nodes[i]);
  printf("COMPLETED q=%d cap=%d arc=%d..%d time=%.2fs\n",q,cap,sk,ek,double(clock()-t0)/CLOCKS_PER_SEC);
}
