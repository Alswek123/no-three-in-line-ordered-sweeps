#pragma once
// Enumerate unused slots. The total number and total price of the vacancies bound the recursion.
// All moment coordinates have the same physical centre. The last projection is y-x.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
#include <map>
#include <numeric>
#include <limits>
#include <cstdlib>

namespace second {
using namespace std;
using Sig = uint64_t;
using Prices = vector<int>;
void check(bool ok) {
    if (!ok) {
        cerr << "invariant failure\n";
        abort();
    }
}
struct Board {
    int n, e, k, pay;
    Prices axis, plus, minus;
    int U() const { return int(plus.size()); }
    int V() const { return int(minus.size()); }
    int sum(int x, int y) const { return (x + y - e) / 2; }
    int diff(int x, int y) const { return (y - x + V() - 1) / 2; }
    int loss(int x, int y) const {
        return axis[x] + axis[y] + plus[sum(x, y)] + minus[diff(x, y)] - pay;
    }
    int slack() const {
        check(n >= 3 && n <= 40 && (e == 0 || e == 1) && 0 < k && k <= 2 * n && 0 < pay);
        check(int(axis.size()) == n && U() == n - e && V() == n - ((n - 1 - e) % 2));
        int cost = 0;
        for (auto ptr : {&axis, &axis, &plus, &minus}) {
            for (auto v : *ptr) {
                check(v >= 0);
                cost += 2 * v;
            }
        }
        for (int y = 0; y < n; y++)
            for (int x = 0; x < n; x++)
                if ((y + x) % 2 == e)
                    check(loss(x, y) >= 0);
        return cost - k * pay;
    }
};
const Board boards[] = {
#include "scores.inc"
};
const Board &board(int n, int e) {
    for (auto &b : boards)
        if (b.n == n && b.e == e)
            return b;
    cerr << "unsupported size or colour\n";
    exit(2);
}
struct Tuple {
    Sig x, y, u, v;
};
struct Pattern {
    Sig digits;
    int cost, moment, square, even;
};
// The trits are *vacancies*, not populations, in order of increasing index.
template <class Emit> void vacancies(const Prices &w, int k, int bound, Emit emit) {
    int n = int(w.size());
    vector<int> ord(n), prefix(n + 1, 0);
    iota(ord.begin(), ord.end(), 0);
    sort(ord.begin(), ord.end(), [&](int a, int b) { return w[a] != w[b] ? w[a] > w[b] : a < b; });
    vector<Sig> pw(n);
    int full = 0;
    Sig width = 1;
    for (int i = 0; i < n; i++) {
        prefix[i + 1] = prefix[i] + 2 * w[ord[i]];
        pw[i] = width;
        check(width <= numeric_limits<Sig>::max() / 3);
        width *= 3;
        int p = 2 * i + 1 - n;
        full += 2 * p * p;
    }
    auto visit = [&](auto &self, int pos, int missing, Pattern a) -> void {
        if (missing == 0) {
            emit(a);
            return;
        }
        if (missing > 2 * (n - pos))
            return;
        int mincost = prefix[n] - prefix[n - missing / 2];
        if (missing % 2)
            mincost += w[ord[n - 1 - missing / 2]];
        if (a.cost + mincost > bound)
            return;
        int i = ord[pos], q = 2 * i + 1 - n;
        for (int m = 0; m <= 2 && m <= missing; m++) {
            if (a.cost + m * w[i] > bound)
                break;
            self(self, pos + 1, missing - m,
                 Pattern{a.digits + pw[i] * m, a.cost + m * w[i], a.moment - m * q,
                         a.square - m * q * q, a.even - (i % 2 == 0 ? m : 0)});
        }
    };
    if (2 * n >= k && bound >= 0)
        visit(visit, 0, 2 * n - k, Pattern{0, 0, 0, full, 2 * ((n + 1) / 2)});
}

template <class Emit> uint64_t enumerate(const Board &b, Emit emit) {
    int budget = b.slack();
    struct Cell {
        Sig code;
        int price;
    };
    using Key = pair<int, int>;
    map<int, map<Key, vector<Cell>>> index;
    uint64_t size = 0;
    vacancies(b.axis, b.k, budget, [&](const Pattern &t) {
        index[t.moment][{t.even, t.square}].push_back({t.digits, t.cost});
        ++size;
    });
    for (auto &[s, row] : index)
        for (auto &[p, v] : row)
            sort(v.begin(), v.end(), [](Cell a, Cell b) {
                return a.price != b.price ? a.price < b.price : a.code < b.code;
            });
    vector<Pattern> A, B;
    vacancies(b.plus, b.k, budget, [&](Pattern t) {
        if (t.moment >= 0)
            A.push_back(t);
    });
    vacancies(b.minus, b.k, budget, [&](Pattern t) {
        if (t.moment >= 0)
            B.push_back(t);
    });
    cout << "marginals " << size << " " << A.size() << " " << B.size() << endl;
    uint64_t total = 0, diag = 0;
    for (const auto &a : A)
        for (const auto &p : B) {
            int room = budget - a.cost - p.cost;
            if (room < 0)
                continue;
            auto left = index.find(a.moment - p.moment), right = index.find(a.moment + p.moment);
            if (left == index.end() || right == index.end())
                continue;
            int pairSquare = 2 * (a.square + p.square);
            auto before = total;
            for (const auto &[xy, X] : left->second) {
                if (X[0].price > room)
                    continue;
                int xEven = xy.first;
                int yEven = b.e ? b.k - xEven : xEven;
                auto f = right->second.find({yEven, pairSquare - xy.second});
                if (f == right->second.end())
                    continue;
                auto &Y = f->second;
                for (auto x : X) {
                    if (x.price + Y[0].price > room)
                        break;
                    for (auto y : Y) {
                        if (x.price + y.price > room)
                            break;
                        emit(Tuple{x.code, y.code, a.digits, p.digits}, room - x.price - y.price);
                        ++total;
                    }
                }
            }
            diag += (total != before);
        }
    cout << "projections " << diag << " " << total << endl;
    return total;
}
} // namespace second
