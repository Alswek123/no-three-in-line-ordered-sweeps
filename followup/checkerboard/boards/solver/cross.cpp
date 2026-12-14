#include "allpairs.hpp"
#include "tight.hpp"
using Coord = array<uint64_t, 4>;
using second::backward;
using second::check;
using second::Sig;
using second::Tuple;
Coord normalized(Tuple t) {
    auto [a, b, c, d] = t;
    auto u = backward(c, 22), v = backward(d, 21), ax = backward(a, 22), bx = backward(b, 22);
    return min({Coord{a, b, c, d}, Coord{b, a, c, v}, Coord{bx, ax, u, d}, Coord{ax, bx, u, v}});
}
Sig vacancy(Sig val, int length, bool flip) {
    Sig d = 0;
    for (int i = 0; i < length; i++) {
        int cnt = sel(val, flip ? i : length - 1 - i, length);
        check(cnt >= 0 && cnt <= 2);
        d = 3 * d + 2 - cnt;
    }
    return d;
}
int main() {
    vector<Coord> left, right;
    {
        Tables base;
        left.reserve(3800000);
        for (int i = 0; i < int(base.u.size()); i++)
            for (int j = 0; j < int(base.v.size()); j++)
                base.gen(i, j, [&](Four z) {
                    left.push_back(normalized({vacancy(z.x, 22, false), vacancy(z.y, 22, false),
                                               vacancy(z.u, 22, false), vacancy(z.v, 21, true)}));
                });
    }
    cout << "primary emitted " << left.size() << endl;
    sort(left.begin(), left.end());
    left.erase(unique(left.begin(), left.end()), left.end());
    cout << "primary orbits " << left.size() << endl;
    right.reserve(3800000);
    second::enumerate(second::board(22, 0), [&](auto t, int spare) {
        if (second::canonical(t))
            right.push_back(normalized(t));
    });
    sort(right.begin(), right.end());
    cout << "secondary canonical " << right.size() << endl;
    check(adjacent_find(right.begin(), right.end()) == right.end());
    check(left == right);
    cout << "PASS exact equality as sorted tuple sets" << endl;
}
