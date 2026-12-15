// Alternative check for the high end by direct incidence and XOR.
// Use a polarity so that point and line ids have identical coordinates.
#ifdef NDEBUG
#error Turn on assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using I = uint64_t;
int wt(I n) { return __builtin_popcountll(n); }
struct Mask {
  I x[3] = {};
  void put(int k) { x[k / 64] |= I(1) << (k % 64); }
  int w() const { return wt(x[0]) + wt(x[1]) + wt(x[2]); }
  Mask operator^(Mask b) const {
    return {x[0] ^ b.x[0], x[1] ^ b.x[1], x[2] ^ b.x[2]};
  }
  Mask operator|(Mask b) const {
    return {x[0] | b.x[0], x[1] | b.x[1], x[2] | b.x[2]};
  }
  Mask operator&(Mask b) const {
    return {x[0] & b.x[0], x[1] & b.x[1], x[2] & b.x[2]};
  }
};
struct Plane {
  int h, j, k, bound, how[134] = {};
  using Point = array<int, 3>;
  vector<Point> p;
  Mask rows[133], full;
  vector<int> rep[12];
  long long nodes = 0;
  Plane() {
    for (int y = 0; y < 11; y++)
      for (int x = 0; x < 11; x++)
        p.push_back({x, y, 1});
    for (int a = 0; a < 11; a++)
      p.push_back({1, a, 0});
    p.push_back({0, 1, 0});
    for (int i = 0; i < 133; i++) {
      full.put(i);
      for (int l = 0; l < 133; l++)
        if (inner_product(p[i].begin(), p[i].end(), p[l].begin(), 0) % 11 == 0)
          rows[i].put(l);
      assert(rows[i].w() == 12);
    }
    bool orbit[2048] = {};
    for (int s = 2047; s >= 0; s--)
      if (!orbit[s]) {
        rep[wt(s)].push_back(s);
        for (int i = 1; i <= 10; i++)
          for (int a = 0; a < 11; a++) {
            int c = 0;
            for (int x = 0; x < 11; x++)
              if ((s >> x) & 1)
                c |= 1 << ((x * i + a) % 11);
            orbit[c] = true;
          }
      }
  }
  // count[b] records lines carrying at least b selected affine points.
  // Points at infinity affect the parity mask separately.
  struct State {
    Mask even, count[13];
    void push(const Mask &row, int highest) {
      even = even ^ row;
      for (int b = highest; b >= 1; b--)
        count[b] = count[b] | (count[b - 1] & row);
    }
  };
  Mask directions;
  void search(const State &S, int t, int *left, int length) {
    nodes++;
    int e = S.even.w();
    if (t == 0) {
      if (e <= bound)
        how[e]++;
      return;
    }
    int gap = e - bound;
    if (length < t || 12 * t < gap)
      return;
    Mask banned = S.count[j] | (S.count[h - 1] & directions);
    int score[111], sorted[111], c = 0;
    int off[14] = {};
    for (int a = 0; a < length; a++) {
      int r = left[a];
      if ((banned & rows[r]).w())
        continue;
      int d = (S.even & rows[r]).w();
      score[c++] = 16 * r + d;
      off[d]++;
    }
    if (c < t)
      return;
    int total = 0, s = 0;
    for (int d = 12; d >= 0; d--) {
      int m = off[d];
      off[d] = s;
      total += d * max(0, min(m, t - s));
      s += m;
    }
    // |o(R)| >= t(13-t) and at most total current even lines
    // are covered by the remaining points.
    int need = max(gap, (gap + t * (13 - t) + 1) / 2);
    if (total < need)
      return;
    for (int a = c - 1; a >= 0; a--)
      sorted[off[score[a] % 16]++] = score[a] / 16;
    for (int i = 0; i + t <= c && total >= need; i++) {
      int r = sorted[i];
      State V = S;
      V.push(rows[r], j);
      search(V, t - 1, sorted + i + 1, c - i - 1);
      if (i + t < c)
        total += (S.even & rows[sorted[i + t]]).w() - (S.even & rows[r]).w();
    }
  }
  void go(int n, int e) {
    k = n;
    bound = e;
    int K = (12 * n + bound - 133) / 2;
    int pool[110];
    int sz = 0;
    for (int y = 10; y >= 0; y--)
      for (int x = 10; x > 0; x--)
        pool[sz++] = 11 * y + x;
    for (h = min(k - 2, 12); h >= 3; h--) {
      if (k == 18 && h == 3)
        continue;
      int m = k - h;
      if (h / 2 + h * ((m + 1) / 2) > K || h / 2 + h * m - m * (m - 1) / 2 > K)
        continue;
      for (j = min({m, h, 11}); j >= 2; j--) {
        if (j == 2 && h / 2 + h * m + m * (m - 1) / 2 - 2 * h * (m / 2) > K)
          continue;
        for (int b = 0; b < 2; b++)
          if (h - b <= 11 && j + b <= h) {
            for (int A : rep[j])
              for (int D : rep[h - b]) {
                State T{};
                T.even = full;
                T.count[0] = full;
                directions = {};
                if (b)
                  directions = rows[132];
                for (int i = 0; i < 11; i++)
                  if ((D >> i) & 1)
                    directions = directions | rows[i + 121];
                if (b)
                  T.even = T.even ^ rows[132];
                for (int i = 0; i < 11; i++) {
                  if ((D >> i) & 1)
                    T.even = T.even ^ rows[121 + i];
                  if ((A >> i) & 1)
                    T.push(rows[11 * i], j);
                }
                search(T, m - j, pool, 110);
              }
          }
      }
      printf("k %d h %d cumulative visits %lld\n", k, h, nodes);
      fflush(stdout);
    }
    printf("DONE k=%d bound=%d reached", k, bound);
    for (int i = 0; i <= bound; i++)
      if (how[i])
        printf(" %d", i);
    puts("");
    fflush(stdout);
  }
};
int main() {
  for (auto t : {pair{10, 43}, pair{12, 33}, pair{14, 31}, pair{18, 19}}) {
    Plane p;
    p.go(t.first, t.second);
    for (int z = 0; z <= t.second; z++) {
      bool expected =
          (t.first == 14 && (z == 23 || z == 27)) || (t.first == 18 && z == 15);
      assert(bool(p.how[z]) == expected);
    }
  }
}
