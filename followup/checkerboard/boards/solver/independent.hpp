#pragma once
#include "deficits.hpp"
#include <bit>
#include <mutex>
#include <thread>
#include <chrono>
#include <atomic>

namespace second {
template <int W> struct Set {
    Sig words[W]{};
    void insert(int x) { words[x >> 6] |= Sig(1) << (x & 63); }
    bool has(int x) const { return (words[x >> 6] >> (x & 63)) % 2; }
    int count() const {
        int n = 0;
        for (auto x : words)
            n += popcount(x);
        return n;
    }
    Set operator&(const Set &b) const {
        Set t;
        for (int i = 0; i < W; i++)
            t.words[i] = words[i] & b.words[i];
        return t;
    }
    void remove(const Set &b) {
        for (int i = 0; i < W; i++)
            words[i] &= ~b.words[i];
    }
    int pop() {
        for (int i = 0; i < W; i++)
            if (auto &t = words[i]; t) {
                int z = countr_zero(t);
                t &= t - 1;
                return 64 * i + z;
            }
        return -1;
    }
};
struct Site {
    int x, y, price;
    array<int, 6> at;
};

template <int W> struct Data {
    using Mask = Set<W>;
    const Board &b;
    int cuts, points;
    vector<Site> cells;
    vector<Mask> lines, conflicts, touch, within;
    Data(const Board &a) : b(a) {
        int n = b.n, offset = 2 * n + b.U();
        cuts = offset + b.V();
        int d = b.slack();
        check(0 <= d && d < 10000 && cuts <= 160);
        vector<int> idx(n * n, -1);
        lines.resize(cuts + 13);
        within.resize(d + 1);
        for (int y = n - 1; y >= 0; y--)
            for (int x = 0; x < n; x++)
                if ((x + y) % 2 == b.e) {
                    int u = b.sum(x, y), v = b.diff(x, y);
                    int h = int(cells.size());
                    idx[y * n + x] = h;
                    cells.push_back({x,
                                     y,
                                     b.loss(x, y),
                                     {x, n + y, 2 * n + u, offset + v, cuts + 2 * (u % 2) + v % 2,
                                      cuts + 4 + x % 3 * 3 + y % 3}});
                    check(h < 64 * W);
                    for (int r : cells.back().at)
                        lines[r].insert(h);
                    for (int j = cells.back().price; j <= d; j++)
                        within[j].insert(h);
                }
        points = int(cells.size());
        touch.resize(points);
        conflicts.resize(points * points);
        auto in = [&](int x, int y) { return x >= 0 && x < n && y >= 0 && y < n; };
        // Primitive steps in the coloured lattice. Only the first point emits the entire line.
        for (int dx = 1; dx < n; dx++)
            for (int dy = 1 - n; dy < n; dy++) {
                if (!dy || abs(dy) == dx || gcd(dx, abs(dy)) != 1)
                    continue;
                int s = (dx + dy) % 2 ? 2 : 1, tx = s * dx, ty = s * dy;
                if (2 * tx >= n || 2 * abs(ty) >= n)
                    continue;
                for (auto &p : cells) {
                    if (in(p.x - tx, p.y - ty) || !in(p.x + 2 * tx, p.y + 2 * ty))
                        continue;
                    Mask l;
                    vector<int> ids;
                    for (int x = p.x, y = p.y; in(x, y); x += tx, y += ty) {
                        int z = idx[y * n + x];
                        check(z >= 0);
                        l.insert(z);
                        ids.push_back(z);
                    }
                    for (int u : ids)
                        for (int v : ids)
                            if (u != v) {
                                check(!touch[u].has(v));
                                touch[u].insert(v);
                                conflicts[points * u + v] = l;
                            }
                }
            }
        // Audit geometry without referring to the generation procedure.
        for (int i = 0; i < points; i++)
            for (int j = i + 1; j < points; j++) {
                auto &p = cells[i];
                auto &q = cells[j];
                int x = q.x - p.x, y = q.y - p.y;
                if (!x || !y || abs(x) == abs(y)) {
                    check(!touch[i].has(j));
                    continue;
                }
                for (int t = 0; t < points; t++)
                    if (t != i && t != j) {
                        auto &z = cells[t];
                        check(conflicts[i * points + j].has(t) ==
                              (x * (z.y - p.y) == y * (z.x - p.x)));
                    }
            }
    }
};

struct Job {
    Tuple t;
    int spare;
};

template <int W> struct Walk {
    using Mask = Set<W>;
    const Data<W> &d;
    int8_t quota[174]{};
    Sig visits, expanded;
    vector<int> placed;
    explicit Walk(const Data<W> &a) : d(a) { placed.reserve(d.b.k); }
    // Compute the four intersection sizes modulo 2 and nine modulo 3.
    bool init(Tuple t) {
        auto &b = d.b;
        int pos = 0, which = 0, pi[4]{}, tr[4][3]{};
        for (auto [m, v] :
             array<pair<int, Sig>, 4>{{{b.n, t.x}, {b.n, t.y}, {b.U(), t.u}, {b.V(), t.v}}}) {
            int cnt = 0;
            for (int j = 0; j < m; j++) {
                int h = 2 - int(v % 3);
                v /= 3;
                quota[pos++] = h;
                cnt += h;
                if (!(j & 1))
                    pi[which] += h;
                tr[which][j % 3] += h;
            }
            check(cnt == b.k && v == 0);
            which++;
        }
        int both = ((b.V() - 1 - b.e) / 2) % 2 ? b.k - pi[1] : pi[1];
        int a = pi[2] + pi[3] + both - b.k;
        if (a % 2 || a < 0)
            return false;
        int z = a / 2;
        if (z > pi[2] || z > pi[3] || z > both)
            return false;
        quota[pos++] = z;
        quota[pos++] = pi[2] - z;
        quota[pos++] = pi[3] - z;
        quota[pos++] = both - z;
        for (int x = 0; x < 3; x++)
            for (int y = 0; y < 3; y++) {
                int u = (2 * (x + y - b.e) + 6) % 3, v = (2 * (y - x + b.V() - 1) + 6) % 3;
                int num = tr[0][x] + tr[1][y] + tr[2][u] + tr[3][v] - b.k;
                if (num < 0 || num % 3)
                    return false;
                quota[pos++] = num / 3;
            }
        check(pos == d.cuts + 13);
        return true;
    }
    Mask select(Mask avail, Mask used, int p, int money) {
        Mask a = avail & d.within[money];
        for (int r : d.cells[p].at)
            if (--quota[r] == 0)
                a.remove(d.lines[r]);
        auto danger = used & d.touch[p];
        auto blocked = d.conflicts.data() + p * d.points;
        for (int i = 0; i < W; i++) {
            auto t = danger.words[i];
            while (t) {
                a.remove(blocked[64 * i + countr_zero(t)]);
                t &= t - 1;
            }
        }
        placed.push_back(p);
        return a;
    }
    void undo(int p) {
        placed.pop_back();
        for (int r : d.cells[p].at)
            ++quota[r];
    }
    bool branch(Mask avail, Mask used, int money, int left) {
        ++visits;
        if (left == 0) {
            check(!money);
            return true;
        }
        int best = -1, score = 10000;
        for (int r = d.cuts - 1; r >= 0; r--) {
            int want = quota[r];
            if (!want)
                continue;
            int c = (d.lines[r] & avail).count();
            if (c < want)
                return false;
            int s = want == 1 ? c : c * (c - 1) / 2;
            if (s < score)
                score = s, best = r;
        }
        for (int r = d.cuts; r < d.cuts + 13; r++)
            if (quota[r] > (avail & d.lines[r]).count())
                return false;
        ++expanded;
        check(best >= 0);
        Mask candidates = d.lines[best] & avail;
        bool single = quota[best] == 1;
        for (int i; (i = candidates.pop()) != -1;) {
            int sub = money - d.cells[i].price;
            Mask a = select(avail, used, i, sub);
            Mask add = used;
            add.insert(i);
            if (single) {
                if (branch(a, add, sub, left - 1))
                    return true;
            } else {
                Mask second = a & candidates;
                for (int j; (j = second.pop()) != -1;) {
                    int rest = sub - d.cells[j].price;
                    Mask next = select(a, add, j, rest);
                    Mask picks = add;
                    picks.insert(j);
                    if (branch(next, picks, rest, left - 2))
                        return true;
                    undo(j);
                }
            }
            undo(i);
        }
        return false;
    }
    bool run(Job v) {
        visits = expanded = 0;
        if (!init(v.t))
            return false;
        Mask allowed = d.within[v.spare];
        for (int i = 0; i < d.cuts + 13; ++i)
            if (!quota[i])
                allowed.remove(d.lines[i]);
        return branch(allowed, Mask{}, v.spare, d.b.k);
    }
    void witness() {
        check(int(placed.size()) == d.b.k);
        for (int i = 0; i < d.b.k; i++) {
            auto p = d.cells[placed[i]];
            cout << p.x << "," << p.y << " ";
            for (int j = 0; j < i; j++) {
                auto q = d.cells[placed[j]];
                check(p.x != q.x || p.y != q.y);
                for (int k = 0; k < j; k++) {
                    auto z = d.cells[placed[k]];
                    check((q.x - p.x) * (z.y - p.y) != (z.x - p.x) * (q.y - p.y));
                }
            }
        }
        cout << endl;
    }
};
} // namespace second
