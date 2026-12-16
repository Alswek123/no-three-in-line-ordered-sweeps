// Small exact computations for the even part of a cyclic sumset.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Mask = std::uint32_t;
using Byte = std::uint8_t;
using std::vector;
static int pop(Mask x) { return __builtin_popcount(x); }
static Mask shift(Mask x, int i, int m, Mask full) {
    return ((x << i) | (x >> (m-i))) & full;
}

int main() {
    for (int m=1; m<=30; ++m) {
        Mask full=(Mask(1)<<m)-1;
        vector<Byte> cap(full+1);
        Mask even=0;
        for (int i=0; i<m; i+=2) even|=Mask(1)<<i;
        for (Mask x=1; x<=full; ++x) {
            Mask y=x, s=0;
            while (y) {
                int i=__builtin_ctz(y);
                s|=shift(x,i,m,full);
                if (s==full) break;
                y&=y-1;
            }
            int w=pop(x);
            cap[s]=std::max(cap[s],static_cast<Byte>(w));
            if (m%2==0 && pop(s)==2*w-1 && pop(s&even)<w) {
                bool period=false;
                for (int d=1;d<=m/2;++d) if (m%d==0 && shift(s,d,m,full)==s) period=true;
                if (!period) throw std::logic_error("critical parity");
            }
        }
        for (Mask bit=1; bit<=full; bit*=2)
            for (Mask i=0; i<=full; i+=2*bit)
                for (Mask j=i; j<i+bit; ++j)
                    cap[j+bit]=std::max(cap[j+bit],cap[j]);
        vector<int> best(2*m+1,m);
        for (Mask s=0; s<=full; ++s) {
            int t=cap[s]+cap[shift(s,m-1,m,full)];
            best[t]=std::min(best[t],pop(s));
        }
        for (int t=2*m-1;t>=0;--t) best[t]=std::min(best[t],best[t+1]);
        std::cout << m;
        for (int k=1;k<=2*m;++k) std::cout << " " << best[k];
        std::cout << std::endl;
    }
}
