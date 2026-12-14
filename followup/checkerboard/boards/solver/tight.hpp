#pragma once
#include "independent.hpp"
#include <tuple>
namespace second {
Sig backward(Sig a, int m) {
    Sig b = 0;
    for (int i = 0; i < m; i++) {
        b = 3 * b + a % 3;
        a /= 3;
    }
    return b;
}
bool canonical(Tuple f, int n = 22) {
    // The two signed moments of each image must remain nonnegative.
    auto moment = [](Sig f, int m) {
        int a = 0;
        for (int i = 0; i < m; i++) {
            a -= int(f % 3) * (2 * i + 1 - m);
            f /= 3;
        }
        return a;
    };
    bool u = moment(f.u, n) == 0, v = moment(f.v, n - 1) == 0;
    if (!u && !v)
        return true;
    auto t = make_tuple(f.x, f.y, f.u, f.v);
    if (v && make_tuple(f.y, f.x, f.u, backward(f.v, n - 1)) < t)
        return false;
    if (u && make_tuple(backward(f.y, n), backward(f.x, n), backward(f.u, n), f.v) < t)
        return false;
    if (u && v &&
        make_tuple(backward(f.x, n), backward(f.y, n), backward(f.u, n), backward(f.v, n - 1)) < t)
        return false;
    return true;
}
template <int Side, int W> struct TightWalk : Walk<W> {
    using Parent = Walk<W>;
    using Parent::d;
    using Parent::expanded;
    using Parent::init;
    using Parent::placed;
    using Parent::quota;
    using Parent::visits;
    using typename Parent::Mask;
    static constexpr int half = 2 * Side, cuts = 4 * Side - 1;
    static_assert(half <= 64 && (Side * Side / 2 + 63) / 64 == W);
    static_assert(Side == 22 || Side == 28);
    using Parent::Parent;
    struct Open {
        Sig a, b;
    };
    inline void undo1(int p) {
        placed.pop_back();
        for (auto t : d.cells[p].at)
            quota[t]++;
    }
    inline Mask take(Mask available, Mask used, int p, Open &h, int room) {
        Mask avail = available & d.within[room];
        const auto &s = d.cells[p].at;
        for (int j = 0; j < 6; ++j) {
            int r = s[j];
            if (--quota[r] == 0) {
                avail.remove(d.lines[r]);
                if (j < 2)
                    h.a ^= Sig(1) << r;
                else if (j < 4)
                    h.b ^= Sig(1) << (r - half);
            }
        }
        auto t = used & d.touch[p];
        auto base = d.conflicts.data() + p * (Side * Side / 2);
        for (int i = 0; i < W; i++) {
            auto z = t.words[i];
            while (z) {
                avail.remove(base[64 * i + countr_zero(z)]);
                z &= z - 1;
            }
        }
        placed.push_back(p);
        return avail;
    }
    bool walk(Mask available, Mask used, int money, int left, Open h) {
        visits++;
        if (!left) {
            check(!money);
            return true;
        }
        int opt = 100000, k = -1;
        for (int t = 0; t < 2; t++) {
            int delta = half * t;
            Sig scan = delta ? h.b : h.a;
            while (scan) {
                int j = delta + countr_zero(scan);
                scan &= scan - 1;
                int m = (available & d.lines[j]).count();
                int q = quota[j];
                if (m < q)
                    return false;
                int value = m - q;
                if (value < opt) {
                    opt = value;
                    k = j;
                }
            }
        }
        if (left < (Side == 22 ? 21 : 28)) {
            for (int j = cuts; j < cuts + 13; j++)
                if ((available & d.lines[j]).count() < quota[j])
                    return false;
        }
        expanded++;
        Mask pool = d.lines[k] & available;
        bool one = quota[k] == 1;
        for (int i; (i = pool.pop()) != -1;) {
            int sub = money - d.cells[i].price;
            Open first = h;
            Mask avail = take(available, used, i, first, sub);
            Mask X = used;
            X.insert(i);
            if (one) {
                if (walk(avail, X, sub, left - 1, first))
                    return true;
            } else {
                Mask subCandidates = pool & avail;
                for (int j; (j = subCandidates.pop()) != -1;) {
                    int rest = sub - d.cells[j].price;
                    Open second = first;
                    Mask more = take(avail, X, j, second, rest);
                    Mask Y = X;
                    Y.insert(j);
                    if (walk(more, Y, rest, left - 2, second))
                        return true;
                    undo1(j);
                }
            }
            undo1(i);
        }
        return false;
    }
    bool run(Job v) {
        check(d.b.n == Side && d.b.e == 0);
        visits = expanded = 0;
        if (!init(v.t))
            return false;
        Mask a = d.within[v.spare];
        Open h{};
        for (int i = 0; i < cuts + 13; i++) {
            if (!quota[i])
                a.remove(d.lines[i]);
            else if (i < half)
                h.a |= Sig(1) << i;
            else if (i < cuts)
                h.b |= Sig(1) << (i - half);
        }
        return walk(a, Mask{}, v.spare, d.b.k, h);
    }
};
using Tight = TightWalk<22, 4>;
} // namespace second
