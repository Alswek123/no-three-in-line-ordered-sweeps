// Exclude eight full graphs after subtracting the affine interpolant at 0 and 1.
// Each bit mask represents possible ordinates at one unassigned input.
// At each branch forbid values completing a triple with the new and an old point.
#include <iostream>
#include <cstdint>
#include <vector>
#include <cstdlib>
using U=std::uint64_t;
int n;
U bad[36][36];
int x[36],y[36];
U hist[37];
bool dfs(int k,U left,U *can){
    hist[k]++;
    if(!left)return true;
    int size=n+1,j=-1;
    for(U a=left;a;a&=a-1){
        int b=__builtin_ctzll(a),nc=__builtin_popcountll(can[b]);
        if(nc<size){size=nc;j=b;}
    }
    x[k]=j;
    left^=U(1)<<j;
    for(U yy=can[j];yy;yy&=yy-1){
        int h=__builtin_ctzll(yy);
        y[k]=h;
        U next[36]{};
        bool ok=true;
        for(U r=left;r;r&=r-1){
            int b=__builtin_ctzll(r);
            U t=can[b];
            for(int z=0;z<k;z++){
                int u=(j-x[z]+n)%n;
                int w=(b-x[z]+n)%n;
                int rhs=(u*y[z]+(h-y[z])*w+n*n)%n;
                t&=~bad[u][rhs];
            }
            if(!t){ok=false;break;}
            next[b]=t;
        }
        if(ok&&dfs(k+1,left,next))return true;
    }
    return false;
}
int main(){
    for(int d : {9,10,14,15,16,21,24,33}){
        n=d;
        U full=(U(1)<<n)-1;
        for(int a=0;a<n;a++){
            for(int b=0;b<n;b++)bad[a][b]=0;
            for(int y0=0;y0<n;y0++)bad[a][(a*y0)%n]|=U(1)<<y0;
        }
        for(auto &v:hist)v=0;
        U can[36]{};
        for(int b=0;b<n;b++)can[b]=(b<2?1:full);
        bool yes=dfs(0,full,can);
        U total=0;for(auto m:hist) total+=m;
        std::cout<<n<<" "<<yes<<" "<<total<<" :";
        for(int i0=0;i0<=n;i0++)std::cout<<" "<<hist[i0];
        std::cout<<std::endl;
        if(yes) return 1;
    }
    return 0;
}
