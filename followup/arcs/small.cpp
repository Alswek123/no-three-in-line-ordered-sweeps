// Ordinary square, q = 1,...,5.  A finite reconstruction of local prices.
// Compile with a C++17 compiler. No input files, external libraries or solver.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

namespace {
using V = std::vector<int>;
struct Pattern { int left, right; };
struct Block {
    int u, v, n;
    V low, high, ordermax, weight;
    std::vector<Pattern> patterns;
};
using Data = std::array<Block,3>;
int pow3[12];
void require(bool ok) {
    if (!ok) {
        std::cerr << "check failed\n";
        std::exit(1);
    }
}

// Record every subset with four-direction line capacities. 'left' counts
// x+y and 'right' counts x+(v-1-y), using base 3 and the lowest level first.
struct Enumerate {
    Block& b;
    int row[6]{}, col[6]{}, sum[11]{}, dif[11]{};
    void run(int start, int left, int right) {
        b.patterns.push_back({left, right});
        for (int a = start; a < b.u*b.v; ++a) {
            int x = a / b.v, y = a % b.v;
            int i = x+y, j = x+b.v-1-y;
            if (row[x]==2 || col[y]==2 || sum[i]==2 || dif[j]==2) continue;
            ++row[x]; ++col[y]; ++sum[i]; ++dif[j];
            run(a+1, left+pow3[i], right+pow3[j]);
            --row[x]; --col[y]; --sum[i]; --dif[j];
        }
    }
};

void init(Block& b, int q, int h) {
    b.u=q+(h>=1); b.v=q+(h==2); b.n=b.u+b.v-1;
    int length=pow3[b.n];
    b.low.assign(length,-2*q);
    b.weight.resize(length);
    for (int a=0; a<length; ++a) {
        int w=-4*(b.u+b.v);
        for (int s=a; s>0; s/=3) w+=5*(s%3);
        b.weight[a]=w;
    }
    Enumerate{b}.run(0,0,0);
}

// Maximum low value on all profiles below each cap, digit by digit.
void maxima(Block& b) {
    V& z=b.ordermax;
    z=b.low;
    for (int k=0; k<b.n; ++k) {
        int step=pow3[k];
        for (int i=0; i<pow3[b.n]; ++i) {
            if ((i/step)%3) z[i]=std::max(z[i],z[i-step]);
        }
    }
}

// Every possible partner is included. Delta is the partner's first level
// minus this first level, in steps of p. Only impossible shifts are dropped.
void update_high(Data& data, int q) {
    for (auto& b : data) maxima(b);
    for (auto& b : data) {
        b.high.assign(b.low.size(),2*q);
        for (auto& c : data) for (int delta=-1; delta<=1; ++delta) {
            int diff=c.n-b.n;
            if (std::abs(2*delta+diff)>2 || (std::abs(diff)==2 && delta==0)) continue;
            for (int x=0; x<pow3[b.n]; ++x) {
                int cap=pow3[c.n]-1;
                for (int j=0; j<c.n; ++j) {
                    int i=j+delta;
                    if (i>=0 && i<b.n) cap-=((x/pow3[i])%3)*pow3[j];
                }
                b.high[x]=std::min(b.high[x],-c.ordermax[cap]);
            }
        }
    }
}

// A search for prices. Only the final inequalities below are needed.
void fit(Data& data, int q) {
    for (int it=0; it<25; ++it) {
        update_high(data,q);
        bool changed=false;
        for (auto& b : data) for (auto [x,y] : b.patterns) {
            int w=b.weight[x];
            if (b.low[x]+b.high[y]<w) { b.low[x]=w-b.high[y]; changed=true; }
            if (b.low[y]+b.high[x]<w) { b.low[y]=w-b.high[x]; changed=true; }
        }
        if (!changed) break;
    }
}

void verify(int q) {
    Data data;
    for (int h=0; h<3; ++h) init(data[h],q,h);
    fit(data,q);
    update_high(data,q);
    std::uint64_t patterns=0, profiles=0;
    for (auto& b : data) {
        patterns+=b.patterns.size(); profiles+=b.low.size();
        for (std::size_t j=0; j<b.low.size(); ++j) {
            int rev=0;
            for (int i=0; i<b.n; ++i) rev=3*rev+(int(j)/pow3[i])%3;
            require(b.low[j]==b.low[rev] && b.high[j]==b.high[rev]);
            require(-2*q<=b.low[j] && b.low[j]<=2*q);
            require(-2*q<=b.high[j] && b.high[j]<=2*q);
        }
        for (auto [x,y] : b.patterns) {
            require(b.weight[x]==b.weight[y]);
            require(b.low[x]+b.high[y]>=b.weight[x]);
            require(b.high[x]+b.low[y]>=b.weight[x]);
        }
    }
    std::cout<<"PASS q "<<q<<" patterns "<<patterns<<" profiles "<<profiles<<"\n";
}
}

int main() {
    pow3[0]=1;
    for (int i=1; i<=11; ++i) pow3[i]=3*pow3[i-1];
    for (int q=1; q<=5; ++q) verify(q);
}
