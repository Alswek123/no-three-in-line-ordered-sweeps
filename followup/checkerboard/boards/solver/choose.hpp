#pragma once
#include <array>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <algorithm>
#include <bit>
#include "allpairs.hpp"
constexpr int N = 242, M = 87;
using U = uint64_t;
int xco(int p) {
    return p / 11;
}
int yco(int p) {
    return p % 11 * 2 + (p / 11) % 2;
}
struct alignas(32) Bits {
    U w[4];
    Bits operator&(const Bits &b) const {
        return {w[0] & b.w[0], w[1] & b.w[1], w[2] & b.w[2], w[3] & b.w[3]};
    }
    Bits operator|(const Bits &b) const {
        return {w[0] | b.w[0], w[1] | b.w[1], w[2] | b.w[2], w[3] | b.w[3]};
    }
    Bits operator-(const Bits &b) const {
        return {w[0] & ~b.w[0], w[1] & ~b.w[1], w[2] & ~b.w[2], w[3] & ~b.w[3]};
    }
    bool test(int p) const { return w[p / 64] >> (p % 64) & 1; }
    void set(int p) { w[p / 64] |= U(1) << (p % 64); }
    void clear(int p) { w[p / 64] &= ~(U(1) << (p % 64)); }
    int size() const { return popcount(w[0]) + popcount(w[1]) + popcount(w[2]) + popcount(w[3]); }
    int first() const {
        for (int j = 0; j < 4; j++)
            if (w[j])
                return j * 64 + countr_zero(w[j]);
        return -1;
    }
};
Bits full, lines[M], other[N], ban[N][N];
int inc[N][4], need[32][3];
void prepare() {
    for (int i = 0; i < N; i++) {
        int x = xco(i), y = yco(i);
        inc[i][0] = x;
        inc[i][1] = 22 + y;
        inc[i][2] = 44 + (x + y) / 2;
        inc[i][3] = 66 + 10 + (x - y) / 2;
        full.set(i);
        for (auto k : inc[i])
            lines[k].set(i);
    }
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++) {
            int x = xco(i), y = yco(i), dx = xco(j) - x, dy = yco(j) - y;
            if (!dx || !dy || abs(dx) == abs(dy))
                continue;
            for (int k = 0; k < N; k++)
                if (k != i && k != j && dx * (yco(k) - y) == dy * (xco(k) - x)) {
                    ban[i][j].set(k);
                    other[i].set(j);
                }
        }
    for (int i = 0; i < 32; i++) {
        need[i][0] = 10000;
        need[i][1] = i < 1 ? -1 : 2 * (i - 1);
        need[i][2] = i < 2 ? -1 : 2 * (i - 2) + int(i > 2);
    }
}
struct Search {
    int8_t demand[M];
    Bits solution{};
    uint64_t nodes = 0, limit = 200000000000ULL;
    uint64_t hist[40]{};
    bool aborted = false;
    int choose(const Bits &poss) const {
        int val = 10000, best = -1;
        for (int k = 0; k < M; k++) {
            int n = demand[k];
            if (!n)
                continue;
            int c = (poss & lines[k]).size();
            int t = need[c][n];
            if (t < 0)
                return -1;
            if (t < val) {
                best = k;
                val = t;
            }
        }
        return best;
    }
    bool dfs(Bits poss, Bits picked, int goal) {
        if (!goal) {
            solution = picked;
            return true;
        }
        if (++nodes > limit) {
            aborted = true;
            return false;
        }
        hist[goal]++;
        int k = choose(poss);
        if (k < 0)
            return false;
        Bits a = poss & lines[k];
        int count = a.size(), n = demand[k];
        while (count >= n) {
            int p = a.first();
            a.clear(p);
            poss.clear(p);
            count--;
            auto next = poss;
            for (auto l : inc[p])
                if (--demand[l] == 0)
                    next = next - lines[l];
            auto hits = picked & other[p];
            for (int j = 0; j < 4; j++) {
                U s = hits.w[j];
                while (s) {
                    int t = 64 * j + countr_zero(s);
                    next = next - ban[p][t];
                    s &= s - 1;
                }
            }
            auto used = picked;
            used.set(p);
            if (dfs(next, used, goal - 1))
                return true;
            for (auto l : inc[p])
                demand[l]++;
            if (aborted)
                return false;
        }
        return false;
    }
    bool solve(Four f, int size = 34) {
        nodes = 0;
        aborted = false;
        auto poss = full;
        for (int i = 0; i < M; i++) {
            int n = i < 22   ? sel(f.x, i)
                    : i < 44 ? sel(f.y, i - 22)
                    : i < 66 ? sel(f.u, i - 44)
                             : sel(f.v, i - 66, 21);
            demand[i] = n;
            if (!n)
                poss = poss - lines[i];
        }
        return dfs(poss, Bits{}, size);
    }
};
void show(Bits b) {
    for (int i = 0; i < N; i++)
        if (b.test(i))
            cout << xco(i) << "," << yco(i) << " ";
    cout << endl;
}
