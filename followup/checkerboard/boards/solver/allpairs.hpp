#pragma once
#include "profiles.hpp"
#include <functional>
#include <utility>
using L = uint64_t;
struct Row {
    L bits;
    unsigned cost;
};
struct Four {
    L x, y, u, v;
};
L reverse22(L a) {
    L b = 0;
    for (int i = 0; i < 22; i++) {
        b = 4 * b + (a & 3);
        a >>= 2;
    }
    return b;
}
struct Tables {
    V u = tab(Q, 22, true), v = tab(R, 21, true);
    map<int, map<pair<int, int>, vector<Row>>> rows;
    Tables() {
        for (auto a : tab(P, 22, false))
            rows[a.s][{a.s2, a.even}].push_back({a.occ, unsigned(a.cost)});
        for (auto &[s, m] : rows)
            for (auto &[k, q] : m)
                sort(q.begin(), q.end(),
                     [](auto &a, auto &b) { return tie(a.cost, a.bits) < tie(b.cost, b.bits); });
    }
    template <class F> int gen(int i, int j, F act) const {
        const auto &a = u[i], &b = v[j];
        int rem = 112 - a.cost - b.cost, total = 0;
        if (rem < 0)
            return 0;
        int sx = a.s + b.s, sy = a.s - b.s;
        int sq = 2 * (a.s2 + b.s2);
        if (!rows.count(sx) || !rows.count(sy))
            return 0;
        auto &r = rows.at(sx), &c = rows.at(sy);
        bool flipU = reverse22(a.occ) == a.occ, flipV = (reverse22(b.occ) >> 2) == b.occ;
        for (auto &[key, t] : r) {
            auto [sqx, e] = key;
            if (t[0].cost > rem || (e - a.even - b.even) % 2)
                continue;
            int z = (a.even + b.even + e - 34) / 2;
            if (z < 0 || z > e || z > a.even || z > b.even)
                continue;
            auto f = c.find({sq - sqx, e});
            if (f == c.end() || f->second[0].cost > rem)
                continue;
            for (auto x : t) {
                if (x.cost + f->second[0].cost > rem)
                    break;
                for (auto y : f->second) {
                    if (x.cost + y.cost > rem)
                        break;
                    if (flipV && x.bits > y.bits)
                        continue;
                    if (flipU && x.bits > reverse22(y.bits))
                        continue;
                    if (flipV && flipU && x.bits > reverse22(x.bits))
                        continue;
                    act(Four{x.bits, y.bits, a.occ, b.occ});
                    total++;
                }
            }
        }
        return total;
    }
};
