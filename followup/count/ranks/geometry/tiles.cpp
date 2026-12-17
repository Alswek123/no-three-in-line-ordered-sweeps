// Separate checker based on chord deficits and a trapezoid sum.
// Coordinates u=x+y, v=x-y. Triangles start in the lower half of a square.
// clang++ -O3 -std=c++20 -ftrapv -pthread tiles.cpp -o tiles
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
#include <array>
#include <string>
#include <algorithm>
#include <atomic>
#include <thread>
namespace Cross {
using namespace std;
using Long = long long;
using Big = __int128;
using Point = pair<int,int>;
using Tile = array<Point,3>;
using Score = array<Big,3>;
int intervals,knots;
constexpr int width=160;
vector<vector<int>> profile;
void check(bool x){if(!x)abort();}
void read(string name){
    ifstream s(name);int scale;
    check(bool(s>>intervals>>knots>>scale));
    check(intervals==72 && knots==297 && scale==1000000);
    profile.resize(intervals);
    for(auto &z:profile){
        z.resize(knots+1);
        for(auto &v:z)check(bool(s>>v)&&0<=v&&v<=64000000);
    }
    s>>ws;check(s.eof());
}
// Necessary tests on the bounding rectangle in u,v coordinates.
// Slightly looser margins than in the other check.
bool keep(const Tile& t,int n){
    Long l=n,h=0,b=n,a=0;
    for(auto [u,v]:t){
        if(u<l)l=u;
        if(u>h)h=u;
        if(v<b)b=v;
        if(v>a)a=v;
    }
    constexpr Long D=1000000;
    Long m=n;
    if(h*D>=756659*m && l*D<=820165*m &&
       (h-b)*D>=661402*m && (l+b)*D<=915422*m)return true;
    if(a*D<275093*m || b*D>756660*m ||
       (l+b)*D>1576824*m || (h+a)*D<915421*m ||
       (l-a)*D>661403*m)return false;
    return l*D<=756660*m || h*D>=820164*m;
}
Long interp(const vector<int>& v,Long num,Long den){
    auto r=lldiv(llabs(num),den);
    if(!r.rem)return den*v[r.quot];
    return (den-r.rem)*v[r.quot]+r.rem*v[r.quot+1];
}
Long test(const Tile& t,int n,int divisions){
    if(!keep(t,n))return -1;
    int S=2*intervals*divisions;
    int m=2*n;
    Long den=Long(m)*S;
    Score z;
    Long x[3],y[3];
    for(int i=0;i<3;i++){
        auto [u,v]=t[i];
        check(0<=v&&v<=u&&u<=n);
        x[i]=u+v;y[i]=u-v;
        z[i]=0;
    }
    Big excess=0;
    for(int chart=0;chart<4;chart++){
        Long start[3],step[3];
        for(int i=0;i<3;i++){
            start[i]=(chart<2?x[i]:y[i])*S*knots;
            step[i]=((chart%2==0?1:-1)*(chart<2?y[i]:x[i])-(chart<2?x[i]:y[i]))*knots;
        }
        for(int j=0;j<intervals;j++){
            const auto &p=profile[j];
            Long last[3];
            for(int i=0;i<3;i++)last[i]=interp(p,start[i],den);
            for(int a=0;a<divisions;a++){
                Long l=start[0],h=l;
                for(int i=0;i<3;i++){
                    Long b=start[i];
                    Long c=b+step[i];
                    l=min(l,min(b,c));h=max(h,max(b,c));
                    start[i]=c;
                    Long now=interp(p,c,den);
                    z[i]+=last[i]+now;
                    last[i]=now;
                }
                // A chord defect bounds the Jensen gap of each convex hinge.
                // The even table has knots at every signed integer.
                int begin=int((l+den*knots)/den)-knots+1;
                for(int j0=begin;j0*den<h;j0++){
                    Long jump=p[abs(j0-1)]+p[abs(j0+1)]-2*p[abs(j0)];
                    if(jump>0){
                        Long delta=j0*den-l;
                        Long span=h-l;
                        Big numer=Big(2)*jump*delta*(span-delta);
                        excess+=(numer+span-1)/span;
                    }
                }
            }
        }
    }
    Big val=*min_element(z.begin(),z.end())-excess;
    check(val>=0);
    return Long(val/(Big(4)*S*den));
}

Point add(Point a,Point b){return {a.first+b.first,a.second+b.second};}
void prove(int threads,Long target){
    vector<Tile> todo;
    for(int u=0;u<width;u++)for(int v=0;v<=u;v++){
        Point a{u,v},b{u+1,v},c{u+1,v+1},d{u,v+1};
        if((u+v)%2==0){
            todo.push_back({a,b,c});
            if(u!=v)todo.push_back({a,c,d});
        }else{
            todo.push_back({a,b,d});
            todo.push_back({b,c,d});
        }
    }
    check(int(todo.size())==width*width);
    Long lowest=Long(1)<<60,tests=0,passed=0;
    cout<<"threshold "<<target<<" sectors "<<intervals<<endl;
    for(int n=width,k=4;n<=width*4096;n*=2,k=min(128,2*k)){
        vector<Long> scores(todo.size());
        atomic<size_t> j{0};
        auto job=[&](){
            for(;;){
                size_t i=j++;
                if(i>=todo.size())break;
                scores[i]=test(todo[i],n,k);
            }
        };
        vector<thread> pool;
        for(int i=1;i<threads;i++)pool.emplace_back(job);
        job();for(auto &q:pool)q.join();
        Long low=Long(1)<<60;
        int count=0,outside=0;
        vector<Tile> fresh;
        unsigned long long sum=0;
        for(size_t i=0;i<todo.size();i++){
            Long result=scores[i];
            sum=sum*8191+static_cast<unsigned long long>(result);
            if(result<0){check(result==-1);outside++;continue;}
            if(result>=target){low=min(low,result);count++;continue;}
            auto [a,b,c]=todo[i];
            auto A=add(b,c), B=add(a,c), C=add(a,b);
            fresh.push_back({A,B,C});fresh.push_back({add(a,a),B,C});
            fresh.push_back({A,add(b,b),C});fresh.push_back({A,B,add(c,c)});
        }
        tests+=todo.size();passed+=count;
        lowest=min(lowest,low);
        cout<<"n "<<n<<" r "<<k<<" visits "<<todo.size()<<" ignored "<<outside<<" accepted "<<count<<" low "<<low<<" digest "<<sum<<endl;
        if(fresh.empty()){
            cout<<"PASS visits "<<tests<<" leaves "<<passed<<" bound "<<lowest<<endl;
            return;
        }
        check(fresh.size()<=3000000);
        todo.swap(fresh);
    }
    cerr<<"incomplete\n";exit(2);
}
}
int main(int argc,char**argv){
    if(argc!=4){std::cerr<<"usage: tiles table target threads\n";return 1;}
    Cross::read(argv[1]);
    Cross::prove(std::stoi(argv[3]),std::stoll(argv[2]));
}
