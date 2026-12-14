// Integer lower bounds on a continuous family of paired angular tests.
// See README.md for units, proof and the role of the floating-point proposals.
// verify.py supplies one checked record per invocation and verifies coverage.
#include <algorithm>
#include <array>
#include <utility>
#include <cmath>
#include <iostream>
#include <vector>
#include <cstdlib>
#include <cstdint>
using namespace std;
using I = int64_t;
using W = __int128_t;
constexpr int D = 1000000;
constexpr I S = 10000000;
void need(bool t) {
    if (!t) {
        cerr << "check failed\n";
        exit(2);
    }
}
I down(I a, I b) {
    need(b > 0);
    return a / b - (a % b < 0);
}
struct Range {
    I l, h;
    I width() const { return h - l; }
    I center() const { return (h + l) / 2; }
    bool zero() const { return l <= 0 && 0 <= h; }
    I rad() const { return max(abs(l), abs(h)); }
};
Range operator-(Range a, Range b) {
    return {a.l - b.h, a.h - b.l};
}
Range operator+(Range a, Range b) {
    return {a.l + b.l, a.h + b.h};
}
Range operator*(I a, Range b) {
    return a >= 0 ? Range{a * b.l, a * b.h} : Range{a * b.h, a * b.l};
}
using Box = array<Range, 6>;
struct Point {
    I x, y;
    I norm() const { return max(abs(x), abs(y)); }
};
I dot(Point u, Point v) {
    return u.x * v.x + u.y * v.y;
}
I det(Point u, Point v) {
    return u.x * v.y - u.y * v.x;
}
Point ray(int j, int k) {
    if (j <= k)
        return {k, j};
    if (j <= 3 * k)
        return {2 * k - j, k};
    return {-k, 4 * k - j};
}
struct Cost {
    // constant c and slopes a,b in the two scalar arguments
    I c, a, b;
};
struct Course {
    int k;
    I least;
    vector<I> h;
    void load(istream &in, int z) {
        k = z;
        least = 100000000;
        for (int j = 0; j < 4 * k; j++) {
            I a;
            need(bool(in >> a) && a > 0 && a <= 100000000);
            least = min(least, a);
            h.push_back(a);
        }
    }
    pair<int, I> value(Point u) const {
        I m = u.norm(), j;
        if (abs(u.x) >= abs(u.y))
            j = (u.x >= 0 ? u.y : -u.y) * k;
        else
            j = 2 * k * m - (u.y >= 0 ? u.x : -u.x) * k;
        j += 4 * k * m;
        int a = (j / m) % (4 * k);
        I b = j % m;
        return {a, (m - b) * h[a] + b * h[(a + 1) % (4 * k)]};
    }
    Cost propose(Range x, Range y) const {
        I M = max(x.rad(), y.rad());
        if (!M)
            return {1000 * S, 0, 0};
        Cost fallback = {min<I>(least * D / M, 1000 * S), 0, 0};
        if (x.zero() && y.zero())
            return fallback;
        Point p[4] = {{x.l, y.l}, {x.h, y.l}, {x.h, y.h}, {x.l, y.h}};
        Point u = p[0], v = u;
        for (int i = 1; i < 4; i++) {
            if (det(u, p[i]) < 0)
                u = p[i];
            if (det(v, p[i]) > 0)
                v = p[i];
        }
        I delta = det(u, v);
        need(delta >= 0);
        for (auto t : p)
            need(det(u, t) >= 0 && det(t, v) >= 0);
        if (delta == 0) {
            auto [l, g] = value(u);
            return {I(min<W>(W(g) * D / u.norm() / M, 1000 * S)), 0, 0};
        }
        auto [l, g] = value(u);
        auto [r, f] = value(v);
        if (r < l)
            r += 4 * k;
        if (r == l && dot(u, v) <= 0)
            return fallback;
        if (r - l >= 2 * k)
            return fallback;
        I m = u.norm(), n = v.norm();
        I minval = min(g / m, f / n);
        for (int s = l + 1; s <= r; s++)
            minval = min(minval, h[s % (4 * k)]);
        fallback.c = min<I>(minval * D / M, 1000 * S);
        if (!minval || !g || !f)
            return fallback;
        // Equalize the supporting inequality at the extreme rays, then scale.
        double w0 = double(m) * m / g, w1 = double(n) * n / f;
        double a = (w0 * v.y - w1 * u.y) / delta, b = (w1 * u.x - w0 * v.x) / delta;
        double dc = (a * (x.l + x.h) + b * (y.l + y.h)) / (2. * D);
        if (dc <= 1e-12)
            return fallback;
        double mul = 1;
        for (int i = l + 1; i <= r; i++) {
            auto t = ray(i % (4 * k), k);
            mul = min(mul, h[i % (4 * k)] * abs(a * t.x + b * t.y) / (k * k));
        }
        if (mul <= 0)
            return fallback;
        a *= mul / (dc * dc);
        b *= mul / (dc * dc);
        if (!(abs(a) < 1e10 && abs(b) < 1e10))
            return fallback;
        Point grad = {llround(a), llround(b)};
        I ug = dot(u, grad), vg = dot(v, grad);
        if (ug <= 0 || vg <= 0)
            return fallback;
        double t = min(double(g) * ug / (m * m), double(f) * vg / (n * n));
        for (int i = l + 1; i <= r; i++) {
            auto d = ray(i % (4 * k), k);
            t = min(t, double(h[i % (4 * k)]) * abs(dot(grad, d)) / k);
        }
        if (!(t > 0 && t < 1.e22))
            return fallback;
        I c = I(2 * sqrt(t));
        need(0 <= c && c <= 200000000000LL);
        if (W(c) * c * m * m > W(4) * g * ug || W(c) * c * n * n > W(4) * f * vg)
            return fallback;
        for (int i = l + 1; i <= r; i++) {
            auto d = ray(i % (4 * k), k);
            if (W(c) * c * k > W(4) * h[i % (4 * k)] * abs(dot(grad, d)))
                return fallback;
        }
        if (2 * c * D - grad.x * (x.l + x.h) - grad.y * (y.l + y.h) < 2 * fallback.c * D)
            return fallback;
        return {c, -grad.x, -grad.y};
    }
    // A separate integer cross-check. Uses determinant cones for every knot.
#ifdef AUDIT
    void audit(Cost z, Range x, Range y) const {
        I M = max(x.rad(), y.rad());
        if (!M)
            return;
        if (x.zero() && y.zero()) {
            need(z.a == 0 && z.b == 0 && z.c * M <= least * D);
            return;
        }
        Point p[4] = {{x.l, y.l}, {x.h, y.l}, {x.h, y.h}, {x.l, y.h}};
        auto test = [&](Point v, I numerator) {
            I m = v.norm();
            // numerator is g(v)*m in coefficient units
            if (z.a || z.b) {
                I d = -(v.x * z.a + v.y * z.b);
                need(d > 0 && W(z.c) * z.c * m * m <= W(4) * d * numerator);
            } else
                need(W(z.c) * m * M <= W(numerator) * D);
        };
        for (auto t : p) {
            bool seen = false;
            for (int j = 0; j < 4 * k; j++) {
                auto s = ray(j, k), u = ray(j + 1, k);
                I a = det(s, t), b = det(t, u);
                if ((a >= 0 && b >= 0) || (a <= 0 && b <= 0)) {
                    need(abs(a) + abs(b) == t.norm());
                    test(t, abs(b) * h[j] + abs(a) * h[(j + 1) % (4 * k)]);
                    seen = true;
                    break;
                }
            }
            need(seen);
        }
        for (int j = 0; j < 4 * k; j++) {
            auto v = ray(j, k);
            // The line in direction v intersects the rectangle iff det spans 0.
            I mn = det(v, p[0]), mx = mn;
            for (auto t : p) {
                mn = min(mn, det(v, t));
                mx = max(mx, det(v, t));
            }
            if (mn <= 0 && mx >= 0) {
                if (!x.zero() && v.x * x.l < 0)
                    v = {-v.x, -v.y};
                if (!y.zero() && v.y * y.l < 0)
                    v = {-v.x, -v.y};
                test(v, k * h[j]);
            }
        }
    }
#endif
    Cost bound(Range x, Range y) const {
        Cost z = propose(x, y);
#ifdef AUDIT
        audit(z, x, y);
#endif
        return z;
    }
};
struct Price {
    int k;
    vector<I> h;
    void load(istream &in, int z) {
        k = z;
        for (int j = 0; j <= k; j++) {
            I a;
            need(bool(in >> a) && a >= 0 && a <= 100000000);
            h.push_back(a);
        }
    }
    // Evaluate the even price at t/(2D), scaled by 2D.
    I eval(I t) const {
        I w = abs(t) * k;
        need(w <= 2 * D * k);
        I j = min<I>(w / (2 * D), k - 1), b = w - j * (2 * D);
        return (2 * D - b) * h[j] + b * h[j + 1];
    }
    Cost bound(Range t) const {
        I l = eval(t.l), r = eval(t.h);
        I a = t.width() ? (r - l) / t.width() : 0;
        I c = down(min(l - a * t.l, r - a * t.h), D);
        int j0 = -down(-t.l * k, 2 * D), j1 = down(t.h * k, 2 * D);
        for (int j = j0; j <= j1; j++)
            c = min(c, 2 * h[abs(j)] + down(-2 * a * j, k));
#ifdef AUDIT
        // Test a shifted secant separately using every linear segment endpoint.
        need(c * D + a * t.l <= l && c * D + a * t.h <= r);
        for (int j = -k; j <= k; j++)
            if (t.l * k <= 2 * D * j && 2 * D * j <= t.h * k)
                need(c * k + 2 * a * j <= 2 * k * h[abs(j)]);
#endif
        return {c, a, 0};
    }
};
I nodes = 0;
Course first, second1;
Price margin1, margin2;
int edgeA, edgeB;
I goal;
struct Affine {
    I base = 0;
    array<I, 6> a = {};
    array<double, 6> influence = {};
    void add(int ix, I v) {
        a[ix] += v;
        influence[ix] += abs(double(v));
    }
    void chart(const Course &co, const Box &b, int px) {
        for (int t : {0, 1})
            for (int s : {-1, 1})
                for (int v : {-1, 1}) {
                    Range x = s * b[t] - b[px], y = v * b[1 - t] - b[px + 1];
                    Cost z = co.bound(x, y);
                    base += z.c;
                    add(t, s * z.a);
                    add(1 - t, v * z.b);
                    add(px, -z.a);
                    add(px + 1, -z.b);
                    if (!z.a && !z.b) {
                        double r = max<I>(1, max(x.rad(), y.rad())), g = (z.c + 0.01 * S) * D / r;
                        for (int j : {0, 1, px, px + 1})
                            influence[j] += g;
                    }
                }
    }
    void marg(const Price &m, const Box &b, int i, int j) {
        auto z = m.bound(i * b[0] + j * b[1]);
        base += z.c;
        add(0, i * z.a);
        add(1, j * z.a);
    }
};

using Costs = array<I, 4>;
struct Item {
    Range u, v;
    Costs lower;
    array<I, 2> pick;
    double impact;
    int dim;
};
I trials = 0;
Costs values(Affine &f, Box &b) {
    I c = f.base * D;
    for (int i = 2; i < 6; i++)
        c += f.a[i] * (f.a[i] >= 0 ? b[i].l : b[i].h);
    I z = c + f.a[0] * b[0].l + f.a[1] * b[1].l, u = f.a[0] * b[0].width(),
      v = f.a[1] * b[1].width();
    return {z, z + u, z + v, z + u + v};
}
// Each list partitions one pivot box. Store the four corner minima.
struct Group {
    const Course &co;
    int ix;
    Box b;
    vector<Item> list;
    Costs keys;
    array<int, 4> who;
    void push(Range p, Range q) {
        b[ix] = p;
        b[ix + 1] = q;
        Affine f;
        f.chart(co, b, ix);
        trials++;
        double x = (p.width() < 2) ? 0 : (f.influence[ix] + .01 * S) * p.width();
        double y = (q.width() < 2) ? 0 : (f.influence[ix + 1] + .01 * S) * q.width();
        Item u = {p,
                  q,
                  values(f, b),
                  {f.a[ix] >= 0 ? p.l : p.h, f.a[ix + 1] >= 0 ? q.l : q.h},
                  max(x, y),
                  x > y ? 0 : 1};
        list.push_back(u);
    }
    void init() {
        if (co.k)
            push(b[ix], b[ix + 1]);
        else
            list.push_back(Item{});
        update();
    }
    void update() {
        keys = list[0].lower;
        who = {};
        for (size_t i = 1; i < list.size(); i++)
            for (int j = 0; j < 4; j++)
                if (list[i].lower[j] < keys[j]) {
                    keys[j] = list[i].lower[j];
                    who[j] = int(i);
                }
    }
    Item &pick(int j) { return list[who[j]]; }
    void split(int j) {
        Item rem = pick(j);
        need(rem.dim == 0 ? rem.u.width() >= 2 : rem.v.width() >= 2);
        pick(j) = list.back();
        list.pop_back();
        Range a = rem.u, b0 = rem.v;
        if (rem.dim == 0) {
            I u = a.center();
            push({a.l, u}, b0);
            push({u, a.h}, b0);
        } else {
            I v = b0.center();
            push(a, {b0.l, v});
            push(a, {v, b0.h});
        }
        update();
    }
};
void checkBox(Box b, bool core) {
    if (b[0].h < b[1].l)
        return;
    nodes++;
    need(nodes <= 10000000 && trials <= 50000000);
    Affine f;
    f.marg(margin1, b, 2, 0);
    f.marg(margin1, b, 0, 2);
    f.marg(margin2, b, 1, 1);
    f.marg(margin2, b, 1, -1);
    auto fixed = values(f, b);
    Course none{0};
    Group left{first, 2, b}, right{core ? second1 : none, 4, b};
    left.init();
    right.init();
    I wide = max(b[0].width(), b[1].width());
    for (int k = 0;; k++) {
        I minval = goal * D;
        int j = -1;
        for (int i = 0; i < 4; i++) {
            I v = left.keys[i] + right.keys[i] + fixed[i];
            if (v < minval) {
                minval = v;
                j = i;
            }
        }
        if (j < 0)
            return; // all four corners meet the target
        auto &L = left.pick(j);
        auto &R = right.pick(j);
        // All remaining choices here only control which rectangle we bisect.
        if (wide >= 2 && (k <= 6 ? k % 3 == 0 : k % 8 == 0)) {
            Box c = b;
            c[2] = {L.pick[0], L.pick[0]};
            c[3] = {L.pick[1], L.pick[1]};
            c[4] = {R.pick[0], R.pick[0]};
            c[5] = {R.pick[1], R.pick[1]};
            Affine f0;
            f0.chart(first, c, 2);
            if (core)
                f0.chart(second1, c, 4);
            trials += 1 + core;
            auto g = values(f0, c);
            if (g[j] + fixed[j] < goal * D)
                break;
        }
        if (wide >= 2 && ((k > 200 && wide > 5000) || max(L.impact, R.impact) < S * wide * 2.5))
            break;
        if (L.impact + R.impact <= 0 || k > 2500) {
            need(false);
        }
        if (L.impact > R.impact)
            left.split(j);
        else
            right.split(j);
    }
    int a = b[0].width() >= b[1].width() ? 0 : 1;
    need(b[a].width() >= 2);
    auto a0 = b;
    a0[a].h = b[a].l = b[a].center();
    checkBox(a0, core);
    checkBox(b, core);
}
int main() {
    auto &file = cin;
    int k, b, r;
    need(bool(file >> k >> b >> r >> edgeA >> edgeB));
    need(1 <= k && k <= 32 && 0 <= b && b <= 32 && 1 <= r && r <= 32);
    need(edgeA == 910000 && edgeB == 220000);
    Box box{};
    for (int i = 2; i < 6; i++)
        need(bool(file >> box[i].l >> box[i].h));
    for (int i = 2; i < 6; i++)
        need(0 <= box[i].l && box[i].l <= box[i].h && box[i].h <= D);
    need(bool(file >> goal) && 0 < goal && goal <= 1000000000);
    first.load(file, k);
    second1.load(file, b);
    margin1.load(file, r);
    margin2.load(file, r);
    file >> ws;
    need(file.eof());
    if (b) {
        box[0] = {edgeA, D};
        box[1] = {0, edgeB};
        checkBox(box, false);
        box[0] = {0, edgeA};
        box[1] = {0, edgeA};
        checkBox(box, true);
        box[0] = {edgeA, D};
        box[1] = {edgeB, D};
        checkBox(box, true);
    } else {
        box[0] = box[1] = {0, D};
        checkBox(box, false);
    }
    cout << "PASS " << nodes << " " << trials << "\n";
}
