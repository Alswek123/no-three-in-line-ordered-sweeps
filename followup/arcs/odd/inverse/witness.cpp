// Direct, two-way incidence tests. No conic or tangent counting formula is
// used to check the parity of an affine line or of a covered point.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using std::pair;
using std::vector;
using Bit = std::uint8_t;

static void require(bool ok) {
    if (!ok) throw std::runtime_error("incidence test failed");
}

struct Prime {
    int q;
    explicit Prime(int p) : q(p) {
        require(q > 2 && q < 30000);
        for (int d = 2; d * d <= q; ++d) require(q % d != 0);
    }
    int plus(int x, int y) const { return x + y >= q ? x + y - q : x + y; }
    int neg(int x) const { return x ? q - x : 0; }
    int mul(int x, int y) const { return (x * y) % q; }
};

// Coefficients in base p. The relation is t^e = polynomial, with
// the low coefficients encoded as the least significant digits.
// The loop checking that t runs through every nonzero residue proves
// directly that this quotient ring is a field.
template<int p, int order, int block, int polynomial>
struct Extension {
    static constexpr int q = order;
    vector<int> power, logt, negated;
    vector<std::array<int, block>> sums;
    static int sum_digits(int x, int y) {
        int r = 0;
        for (int place = 1; x || y; x /= p, y /= p, place *= p)
            r += ((x % p + y % p) % p) * place;
        return r;
    }
    Extension() : power(2 * q), logt(q, -1), negated(q), sums(block) {
        static_assert(block * block >= q);
        for (int i = 0; i < block; ++i)
            for (int j = 0; j < block; ++j) sums[i][j] = sum_digits(i, j);
        for (int i = 0; i < q; ++i) {
            for (int j = 0; j < p-1; ++j) negated[i] = plus(negated[i], i);
            require(plus(negated[i], i) == 0);
        }
        int r = 1;
        for (int k = 0; k < q - 1; ++k) {
            require(r > 0 && r < q && logt[r] == -1);
            logt[r] = k;
            power[k] = power[k + q - 1] = r;
            int a = (p * r) / q;
            r = p * r % q;
            for (int i = 0; i < a; ++i) r = plus(r, polynomial);
        }
        require(r == 1);
    }
    int plus(int x, int y) const {
        return sums[x % block][y % block] + block * sums[x / block][y / block];
    }
    int neg(int x) const { return negated[x]; }
    int mul(int x, int y) const {
        return x && y ? power[logt[x] + logt[y]] : 0;
    }
};

// In a point (x,y), x=q represents the point at infinity of slope y.
// Slope q denotes the vertical direction. The last line is infinity.
struct Points {
    int q;
    vector<pair<int,int>> affine;
    vector<Bit> ideal;
    explicit Points(int order) : q(order), ideal(q + 1) {}
    void add(int x, int y) {
        require(0 <= x && x <= q && 0 <= y && y <= q);
        if (x == q) {
            require(!ideal[y]);
            ideal[y] = 1;
        } else {
            require(y < q);
            affine.emplace_back(x, y);
        }
    }
};

template<class Field>
static void verify(const Field& f, Points points, int size, int weight) {
    int q = f.q;
    auto& p = points.affine;
    std::sort(p.begin(), p.end());
    require(std::adjacent_find(p.begin(), p.end()) == p.end());
    int ideal = int(std::count(points.ideal.begin(), points.ideal.end(), Bit{1}));
    require(int(p.size()) + ideal == size);
    bool infinity = (ideal % 2) != 0;
    vector<pair<int,int>> lines;
    vector<Bit> odd(q), vertical(q, points.ideal[q]);
    for (auto a : p) vertical[a.first] ^= 1;
    for (int m = 0; m < q; ++m) {
        std::fill(odd.begin(), odd.end(), points.ideal[m]);
        for (auto a : p) odd[f.plus(a.second, f.neg(f.mul(m, a.first)))] ^= 1;
        for (int b = 0; b < q; ++b) if (odd[b]) lines.emplace_back(m, b);
    }
    int actual = int(lines.size()) + int(infinity)
                 + int(std::count(vertical.begin(), vertical.end(), Bit{1}));
    require(actual == weight);
    if (size % 2 == 0) {
        vector<Bit> at_infinity(q + 1, Bit(infinity));
        for (auto line : lines) at_infinity[line.first] ^= 1;
        for (auto bit : vertical) at_infinity[q] ^= bit;
        require(at_infinity == points.ideal);
        auto it = p.begin();
        for (int x = 0; x < q; ++x) {
            std::fill(odd.begin(), odd.end(), vertical[x]);
            for (auto line : lines) odd[f.plus(f.mul(line.first, x), line.second)] ^= 1;
            while (it != p.end() && it->first == x) {
                odd[it->second] ^= 1;
                ++it;
            }
            require(std::find(odd.begin(), odd.end(), Bit{1}) == odd.end());
        }
        require(it == p.end());
    }
    std::cout << "q=" << q << " size=" << size << " odd-lines=" << actual
              << (size % 2 ? " forward" : " two-way") << " OK\n" << std::flush;
}

static void seven_prime() {
    Prime f(8467);
    int q = f.q;
    Points s(q);
    vector<Bit> square(q);
    for (int x = 0; x < q; ++x) {
        square[f.mul(x, x)] = 1;
        if (x != 1) s.add(x, f.mul(x, x));
    }
    s.add(q, q);
    int need[2] = {3, 2};
    for (int x = 0; x < q; ++x) {
        int d = f.plus(f.mul(x, x), q - 1);
        if (d != 0 && need[square[d]] > 0) {
            --need[square[d]];
            s.add(x, 1);
        }
    }
    require(!need[0] && !need[1]);
    verify(f, s, q + 5, 7 * q - 9);
}

template<class Field>
static void divisor(int h) {
    Field f;
    int q = f.q;
    Points s(q);
    for (int x = h; x < q; ++x) s.add(x, f.mul(x, x));
    s.add(q, q);
    for (int m = 0; m < h; ++m) s.add(q, m);
    verify(f, s, q + 1, (2*h+1)*q - h*h);
}

static void staircase(int q, int d) {
    Prime f(q);
    for (int b = 0; b <= d; ++b) {
        // Add b points on the translated parabola. Greedily choose
        // deletions while avoiding used tangents and joins of pairs.
        vector<pair<int,int>> r;
        for (int i = 0; i < b; ++i)
            r.emplace_back(3*i, f.plus(f.mul(3*i, 3*i), q-1));
        vector<Bit> removed(q);
        for (int x = 0; int(r.size()) < d && x < q; ++x) {
            int y = f.mul(x, x);
            bool ok = true;
            for (auto a : r) {
                if (f.plus(a.second, y) == f.mul(2*x % q, a.first)) ok = false;
                for (auto c : r) if (a != c) {
                    int det = (a.first-x)*(c.second-y) - (a.second-y)*(c.first-x);
                    if (det % q == 0) ok = false;
                }
            }
            if (ok) {
                removed[x] = 1;
                r.emplace_back(x, y);
            }
        }
        require(int(r.size()) == d);
        Points s(q);
        s.add(q, q);
        for (int x = 0; x < q; ++x) if (!removed[x]) s.add(x, f.mul(x, x));
        for (int i = 0; i < b; ++i) s.add(r[i].first, r[i].second);
        verify(f, s, q + 1 - d + 2*b, (d+1)*(q+1-d) - 2*b);
    }
}

int main() {
    staircase(487, 2);
    staircase(2063, 4);
    seven_prime();
    divisor<Extension<3, 19683, 243, 41>>(3);
    divisor<Extension<5, 78125, 625, 7>>(5);
    divisor<Extension<3, 59049, 243, 31>>(9);
    std::cout << "PASS direct incidence examples\n";
}
