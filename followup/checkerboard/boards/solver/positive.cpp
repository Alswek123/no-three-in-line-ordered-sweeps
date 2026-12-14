#include "choose.hpp"
#include "tight.hpp"
#include <set>
using namespace second;
struct Config {
    int n, e;
    vector<pair<int, int>> selected;
};
Config known[] = {
#include "known.inc"
};
int main(int argc, char **argv) {
    for (auto &u : known) {
        auto b = board(u.n, u.e);
        b.k = int(u.selected.size());
        Data<5> data(b);
        multiset<int> x, y, s, d;
        int spare = 0;
        Set<5> yes;
        for (auto [i, j] : u.selected) {
            x.insert(i);
            y.insert(j);
            s.insert(b.sum(i, j));
            d.insert(b.diff(i, j));
            spare += b.loss(i, j);
            for (int k = 0; k < data.points; k++) {
                const auto &p = data.cells[k];
                if (p.x == i && p.y == j)
                    yes.insert(k);
            }
        }
        check(yes.count() == b.k);
        auto enc = [&](auto &row, int m) {
            Sig z = 0;
            for (int p = m - 1; p >= 0; --p) {
                check(row.count(p) <= 2);
                z = z * 3 + 2 - row.count(p);
            }
            return z;
        };
        Tuple t{enc(x, b.n), enc(y, b.n), enc(s, b.U()), enc(d, b.V())};
        Job profile{t, spare};
        cout << b.n << " " << b.e << " " << b.k << " " << spare << endl;
        Walk<5> a(data);
        check(a.init(t));
        check(a.branch(yes, {}, spare, b.k));
        a.witness();
        if (b.n == 22) {
            Data<4> exact(b);
            Tight r(exact);
            check(r.run(profile));
            cout << "fast 22 test " << r.visits << endl;
            r.witness();
        }
        if (b.n == 22) {
            prepare();
            auto occ = [](const multiset<int> &m, int n, bool rev) {
                uint64_t s = 0;
                for (int i = 0; i < n; i++)
                    s = s * 4 + m.count(rev ? n - 1 - i : i);
                return s;
            };
            Search primary;
            check(primary.solve(
                {occ(x, 22, false), occ(y, 22, false), occ(s, 22, false), occ(d, 21, true)}, b.k));
            cout << "primary control " << primary.nodes << endl;
            show(primary.solution);
        }
        if (argc > 1) {
            Walk<5> z(data);
            check(z.run(profile));
            cout << z.visits << " visited" << endl;
            z.witness();
        }
    }
    cout << "OK" << endl;
}
