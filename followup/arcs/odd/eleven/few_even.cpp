// Exhaustive search for even point sets with few even lines in PG(2,11).
// Normalization by a maximal line and a largest line in the affine remainder.
#ifdef NDEBUG
#error keep assertions enabled
#endif
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <vector>
using namespace std;
constexpr int v = 133, B = 121;
int joinl[v][v], point[v][12], line[v][12], len[v], nl[v], cnt[v], limit[v],
    chosen[24];
int n, tar, h, j, vert;
long long nodes[24], roots = 0, examples[134];

int opts[12][2048], no[12];
int pop(int m) {
  int k = 0;
  while (m) {
    m &= m - 1;
    k++;
  }
  return k;
}
void addinc(int x, int l) {
  point[x][len[x]++] = l;
  line[l][nl[l]++] = x;
}
void init() {
  for (int x = 0; x < 11; x++)
    for (int y = 0; y < 11; y++) {
      int p = x * 11 + y;
      for (int a = 0; a < 11; a++)
        addinc(p, a * 11 + (y + 121 - a * x) % 11);
      addinc(p, B + x);
    }
  for (int a = 0; a < 12; a++) {
    for (int b = 0; b < 11; b++)
      addinc(B + a, 11 * a + b);
    addinc(B + a, 132);
  }
  for (int i = 0; i < v; i++) {
    assert(len[i] == 12 && nl[i] == 12);
    for (int a : line[i])
      for (int b : line[i])
        if (a != b) {
          assert(!joinl[a][b]);
          joinl[a][b] = i + 1;
        }
  }
  for (int a = 0; a < v; a++)
    for (int b = 0; b < v; b++)
      if (a != b)
        assert(--joinl[a][b] >= 0);
  // One representative for each affine equivalence class of subsets.
  for (int s = 0; s < 2048; s++) {
    bool ok = true;
    for (int a = 1; a <= 10; a++)
      for (int b = 0; b < 11; b++) {
        int z = 0;
        for (int i = 0; i < 11; i++)
          if ((s >> i) & 1)
            z |= 1 << ((a * i + b) % 11);
        if (z < s)
          ok = false;
      }
    if (ok) {
      int k = pop(s);
      opts[k][no[k]++] = s;
    }
  }
}
void add(int p, int sign) {
  for (int a : point[p])
    cnt[a] += sign;
}
void leaf() {
  int e = 0;
  int t[13] = {};
  for (int a : cnt) {
    e += !(a & 1);
    t[a]++;
  }
  assert(e <= tar);
  if (++examples[e] == 1) {
    printf("REACHED %d\n", e);
    printf("EXAMPLE n=%d even=%d h=%d j=%d b=%d points", n, e, h, j, vert);
    for (int i = 0; i < n; i++)
      printf(" %d", chosen[i]);
    printf(" profile");
    for (int i = 0; i < 13; i++)
      printf(" %d", t[i]);
    puts("");
    fflush(stdout);
  }
}
struct Candidate {
  int p, a;
};
// a of the 12 pencil lines are even. At most t-1 odd ones can be
// encountered by a second remaining point. Charge the other odd lines.
inline int profit(int a, int t) { return min(a, 2 * a + t - 13); }
void visit(int t, int excess, Candidate *data, int size) {
  nodes[t]++;
  if (size < t || excess > 12 * t)
    return;
  int hist[13] = {};
  for (int k = 0; k < size; k++)
    hist[data[k].a]++;
  int left = t, score = 0, off[13], top = 0;
  for (int a = 12; a >= 0; a--) {
    int use = min(hist[a], left);
    score += use * profit(a, t);
    left -= use;
    off[a] = top;
    top += hist[a];
  }
  if (excess > score)
    return;
  Candidate sorted[v];
  for (int k = 0; k < size; k++) {
    auto z = data[k];
    sorted[off[z.a]++] = z;
  }
  for (int i = 0; i <= size - t; i++) {
    if (score < excess)
      break;
    int p = sorted[i].p, a = sorted[i].a;
    if (i + t < size)
      score += profit(sorted[i + t].a, t) - profit(a, t);
    int need = excess + 12 - 2 * a;
    chosen[n - t] = p;
    if (t == 1) {
      assert(need <= 0);
      add(p, 1);
      leaf();
      add(p, -1);
      continue;
    }
    if (need > 12 * (t - 1))
      continue;
    Candidate pool[v];
    int nc = 0;
    for (int l = i + 1; l < size; l++) {
      auto r = sorted[l];
      // Preserve all row capacities, including the one at infinity.
      int g = joinl[p][r.p];
      if (cnt[g] + 1 >= limit[g])
        continue;
      pool[nc++] = {r.p, r.a + (cnt[g] % 2 ? 1 : -1)};
    }
    if (nc >= t - 1) {
      add(p, 1);
      visit(t - 1, need, pool, nc);
      add(p, -1);
    }
  }
}
void start(int is, int as) {
  roots++;
  int size = 0;
  for (int a = 0; a < 11; a++)
    if ((is >> a) & 1)
      chosen[size++] = B + a;
  if (vert)
    chosen[size++] = 132;
  for (int a = 0; a < 11; a++)
    if ((as >> a) & 1)
      chosen[size++] = a;
  assert(size == h + j);
  // H at infinity and A on x=0, with independent affine coordinate changes.
  for (int i = 0; i < size; i++)
    add(chosen[i], 1);
  int even = 0;
  for (int d = 0; d < 12; d++) {
    int inn = d == 11 ? vert : (is >> d) & 1;
    for (int b = 0; b < 11; b++)
      limit[d * 11 + b] = min(h, j + inn);
  }
  limit[132] = h;
  for (int l = 0; l < v; l++) {
    assert(cnt[l] <= limit[l]);
    even += !(cnt[l] & 1);
  }
  Candidate pool[v];
  int nc = 0;
  for (int p = 11; p < 121; p++) {
    int a = 0;
    bool valid = true;
    for (int l : point[p]) {
      if (cnt[l] == limit[l])
        valid = false;
      a += !(cnt[l] & 1);
    }
    if (valid)
      pool[nc++] = {p, a};
  }
  if (size < n)
    visit(n - size, even - tar, pool, nc);
  else if (even <= tar)
    leaf();
  for (int i = 0; i < size; i++)
    add(chosen[i], -1);
}
int main(int argc, char **argv) {
  assert(argc == 2);
  n = atoi(argv[1]);
  switch (n) {
  case 10:
    tar = 43;
    break;
  case 12:
    tar = 33;
    break;
  case 14:
    tar = 31;
    break;
  case 18:
    tar = 19;
    break;
  default:
    return 1;
  }
  int lo = n == 18 ? 4 : 3, hi = min(12, n - 2);
  int minj = 2, maxj = 11;
  init();
  int K = (12 * n - v + tar) / 2;
  int pairs = n * (n - 1) / 2;

  for (h = hi; h >= lo; h--) {
    int m = n - h;
    if (K * (h % 2 ? h : h - 1) < pairs)
      continue;
    if (h / 2 + h * ((m + 1) / 2) > K || h / 2 + h * m - m * (m - 1) / 2 > K)
      continue;
    for (j = min({m, h, maxj}); j >= minj; j--) {
      if (m - 1 > 12 * (j - 1))
        continue;
      if (j == 2 && h / 2 + h * m + m * (m - 1) / 2 - 2 * h * (m / 2) > K)
        continue;
      for (vert = 0; vert <= 1; vert++) {
        if (j + vert > h || h - vert > 11)
          continue;
        fill(nodes, nodes + 24, 0LL);
        roots = 0;

        for (int x = 0; x < no[h - vert]; x++)
          for (int y = 0; y < no[j]; y++) {
            start(opts[h - vert][x], opts[j][y]);
          }
        printf("h=%d j=%d b=%d roots=%lld nodes", h, j, vert, roots);
        for (int k = n - h - j; k >= 1; k--)
          printf(" %lld", nodes[k]);
        puts("");
        fflush(stdout);
      }
    }
  }
  printf("DONE n=%d cap=%d h=%d..%d j=%d..%d reached", n, tar, lo, hi, minj,
         maxj);
  for (int i = 0; i <= tar; i++)
    if (examples[i])
      printf(" %d:%lld", i, examples[i]);
  puts("");
}
