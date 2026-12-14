#pragma once
#include <iostream>
#include <tuple>
#include <vector>
#include <array>
#include <algorithm>
#include <map>
#include <unordered_map>
#include <cstdint>
using namespace std;
using I = long long;
using Arr = array<int, 22>;
Arr P{63, 48, 35, 24, 15, 8, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 15, 24, 35, 48, 63};
Arr Q{0, 0, 0, 22, 40, 54, 67, 80, 92, 100, 104, 104, 100, 92, 80, 67, 54, 40, 22, 0, 0, 0};
Arr R{0, 0, 24, 44, 60, 72, 85, 99, 109, 115, 117, 115, 109, 99, 85, 72, 60, 44, 24, 0, 0, 0};
struct Profile {
    uint64_t occ;
    int cost, s, s2, even;
};
using V = vector<Profile>;
V tab(Arr price, int n, bool reflect) {
    V a;
    auto visit = [&](auto &rec, int z, int total, int cost, int s, int s2, int even, uint64_t occ,
                     uint64_t rev) -> void {
        if (cost > 112 || total > 34 || total + 2 * (n - z) < 34)
            return;
        if (z == n) {
            if (!reflect || occ <= rev)
                a.push_back({occ, cost, s, s2, even});
            return;
        }
        int x = 2 * z - (n - 1);
        for (int i = 0; i <= 2; i++)
            rec(rec, z + 1, total + i, cost + (2 - i) * price[z], s + i * x, s2 + i * x * x,
                even + (z % 2 == 0 ? i : 0), occ * 4 + i, rev + (uint64_t(i) << (2 * z)));
    };
    visit(visit, 0, 0, 0, 0, 0, 0, 0, 0);
    return a;
}
int costpoint(int i, int j) {
    return P[i] + P[j] + Q[(i + j) / 2] + R[10 + (i - j) / 2] - 187;
}
int sel(uint64_t a, int t, int n = 22) {
    return int(a >> (2 * (n - 1 - t)) & 3);
}
using Key = array<int, 3>;
