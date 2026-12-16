// All relevant supports up to translation, with at most nine elements.
// A branch stops exactly when it already uses k even residues. The
// consecutive set shows that a cost of k is always available for k<=m.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>

using Mask = unsigned __int128; // Clang or GCC extension

int pop(Mask x) {
    return __builtin_popcountll(static_cast<std::uint64_t>(x))+
           __builtin_popcountll(static_cast<std::uint64_t>(x>>64));
}
struct Search {
    int m;
    std::set<Mask> sets[2][10];
    Mask full;
    explicit Search(int n) : m(n), full((Mask(1)<<m)-1) {
        for (int p : {0,1}) extend(p,0,0,0,0);
    }

    Mask rotate(Mask x, int t) const {
        return t==0 ? x : ((x<<t)|(x>>(m-t)))&full;
    }

    void extend(int p, int start, int size, Mask used, Mask sums) {
        if (pop(sums)>=9) return;
        sets[p][size].insert(sums);
        // Translate so that a member of the larger half is zero.
        if (size==(p?4:9)) return;
        for (int i=start; i<((!p && !size)?1:m); ++i) {
            Mask next=used|(Mask(1)<<i);
            extend(p,i+1,size+1,next,sums|rotate(next,(i+p)%m));
        }
    }

    int best(int k) const {
        int value=std::min(k,m);
        for (int a=k;a>=k-a;--a) {
            for (auto x : sets[0][a]) {
                if (pop(x)>=value) continue;
                for (auto y : sets[1][k-a]) {
                    int u=pop(x|y);
                    if (u<value) value=u;
                }
            }
        }
        return value;
    }
};

int main() {
    for (int m=1;m<=100;++m) {
        Search s(m);
        std::cout << m;
        for (int k=1;k<=std::min(9,2*m);++k) std::cout << ' ' << s.best(k);
        std::cout << std::endl;
    }
}
