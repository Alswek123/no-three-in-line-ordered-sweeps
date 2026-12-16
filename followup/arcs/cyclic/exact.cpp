// Exact decision by a permutation search. C++17.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
constexpr int N=23;
using U=std::uint32_t;
int n,limit,divis,third,fourth;
int at[N],inv[N],quest[N];
int gcds[N];
std::vector<int> mult[N][N];
U zeros[N][N];
// At n <= 22, each unassigned site can complete at most C(21,2) triples.
unsigned char cost[N][N]{};
std::uint64_t counts[N]{};

int diff(int a,int b){return a>=b?a-b:a+n-b;}
int idx(U mask){return __builtin_ctz(mask);}
U bit(int k){return U(1)<<k;}

// Check some necessary conditions of a canonical choice.
// Normalize an ordered pair of unit abscissa difference. Use a smallest
// possible gcd for the ordinate difference. With that pair at (0,0),(1,d),
// prefer a lexicographically least next segment, allowing inversion too.
bool oriented(const int *a,int i,int j){
    int h=diff(j,i);
    if(gcds[h]!=1)return true;
    int d=diff(a[j],a[i]);
    if(gcds[d]!=divis)return gcds[d]>divis;
    int x=j+h;if(x>=n)x-=n;
    if(a[x]<0)return true;
    for(int factor:mult[d][divis]){
        int xx=x;
        for(int r=2;r<6 && at[r]>=0 && a[xx]>=0;r++){
            int v=factor*diff(a[xx],a[i])%n;
            if(v!=at[r]){
                if(v<at[r])return false;
                break;
            }
            xx+=h;if(xx>=n)xx-=n;
        }
    }
    return true;
}

bool canonical(int depth){
    // Test every relation with the newest point as one endpoint
    // or as the third representative of a normalized progression.
    int j=quest[depth-1],y=at[j];
    for(int l=0;l<depth-1;l++){
        int i=quest[l],u=at[i];
        if(!oriented(at,i,j)||!oriented(at,j,i)||
           !oriented(inv,u,y)||!oriented(inv,y,u))return false;
        int a=diff(2*i,j);if(a>=n)a-=n;
        int b=diff(2*u,y);if(b>=n)b-=n;
        if((at[a]>=0&&!oriented(at,a,i))||(inv[b]>=0&&!oriented(inv,b,u)))return false;
    }
    return true;
}

template<int step>
void adjust(int depth,U left){
    int x=quest[depth-1],y=at[x];
    for(int s=0;s<depth-1;s++){
        int a=quest[s],b=at[a],dx=diff(x,a),dy=diff(y,b);
        int k=(dx*b+n*n-dy*a)%n;
        for(U r=left;r;r&=r-1){
            int j=idx(r);
            for(U bad=zeros[dx][(k+dy*j)%n];bad;bad&=bad-1)cost[j][idx(bad)]+=step;
        }
    }
}

bool dfs(int depth,U left,U avail,int cash){
    counts[depth]++;
    if(!left){
        int actual=0;
        for(int i=0;i<n;i++)for(int j=0;j<i;j++)for(int k=0;k<j;k++)
            if(((i-j)*(at[k]-at[j])-(k-j)*(at[i]-at[j]))%n==0) ++actual;
        if(actual!=limit-cash)throw std::logic_error("witness count mismatch");
        std::cout<<"witness for "<<n<<" with at most "<<limit<<" triples";
        for(int i=0;i<n;i++)std::cout<<" "<<at[i];
        std::cout<<std::endl;
        return true;
    }
    // Lower-bound future cost both by row minima and by column minima.
    // Keep the original budget unchanged for the recursive step.
    const int allow=cash;
    int row=-1,worst=-1;
    int best[N],cols[N]={};
    U possibilities[N];
    for(U r=avail;r;r&=r-1)cols[idx(r)]=1000;
    for(U r=left;r;r&=r-1){
        int i=idx(r),lo=1000;
        for(U t=avail;t;t&=t-1){
            int j=idx(t),c=cost[i][j];
            lo=std::min(lo,c);cols[j]=std::min(cols[j],c);
        }
        best[i]=lo;
        cash-=lo;
        if(cash<0)return false;
    }
    int temp=allow;
    for(U r=avail;r;r&=r-1)temp-=cols[idx(r)];
    if(temp<0)return false;
    for(U r=left;r;r&=r-1){
        int i=idx(r),lo=best[i],total=0;
        U possible=0;
        for(U t=avail;t;t&=t-1){
            int j=idx(t),c=cost[i][j];
            if(c<=cash+lo&&c<=temp+cols[j])possible|=bit(j);
            total+=std::min(c,10);
        }
        if(!possible)return false;
        possibilities[i]=possible;
        int score=(n-__builtin_popcount(possible))*500+total;
        // Fix inputs 2 and 3 in order so the optional subproblems are disjoint.
        if(i<4)score+=100000-i*10000;
        if(score>worst){worst=score;row=i;}
    }
    for(U t=possibilities[row];t;t&=t-1){
        int j=idx(t);
        if(depth==2&&third>=0&&third!=j)continue;
        if(depth==3&&fourth>=0&&fourth!=j)continue;
        if((depth==2&&row!=2)||(depth==3&&row!=3))throw std::logic_error("prefix order");
        at[row]=j;inv[j]=row;quest[depth]=row;
        if(canonical(depth+1)){
            U nl=left^bit(row);
            adjust<1>(depth+1,nl);
            if(dfs(depth+1,nl,avail^bit(j),allow-cost[row][j]))return true;
            adjust<-1>(depth+1,nl);
        }
        at[row]=-1;inv[j]=-1;
    }
    return false;
}
}

int main(int argc,char**argv){
    if(argc<3)throw std::invalid_argument("n limit [second [third [fourth]]]");
    n=std::atoi(argv[1]);limit=std::atoi(argv[2]);
    int second=argc>=4?std::atoi(argv[3]):-1;
    third=argc>=5?std::atoi(argv[4]):-1;
    fourth=argc>=6?std::atoi(argv[5]):-1;
    if(fourth!=-1 && (third<1||second<1||fourth<1||fourth>=n||fourth==second||fourth==third))
        throw std::invalid_argument("invalid fourth value");
    if(n<6||n>=N||limit<0||limit>80)throw std::invalid_argument("range");
    if(second!=-1 && (second<1||second>=n||n%second!=0))
        throw std::invalid_argument("invalid second value");
    if(third!=-1 && (third<1||third>=n||third==second))
        throw std::invalid_argument("invalid third value");
    for(int i=0;i<n;i++){
        gcds[i]=std::gcd(n,i);
        for(int j=0;j<n;j++){
            zeros[i][(i*j)%n]|=bit(j);
            if(std::gcd(n,j)==1)mult[i][(i*j)%n].push_back(j);
        }
    }
    for(divis=1;divis<n;divis++)if(n%divis==0&&(second<0||second==divis)){
        std::fill(at,at+n,-1);std::fill(inv,inv+n,-1);
        std::fill(counts,counts+N,0);
        at[0]=inv[0]=0;at[1]=divis;inv[divis]=1;quest[0]=0;quest[1]=1;
        U left=(bit(n)-1)^bit(0)^bit(1);
        adjust<1>(2,left);
        if(dfs(2,left,(bit(n)-1)^bit(0)^bit(divis),limit))return 0;
        adjust<-1>(2,left);
        std::cout<<"excluded n "<<n<<" limit "<<limit<<" second "<<divis<<" third "<<third<<" counts";
        for(int i=2;i<=n;i++)std::cout<<" "<<counts[i];
        std::cout<<std::endl;
    }
}
