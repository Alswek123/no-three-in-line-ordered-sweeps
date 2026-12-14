#include "choose.hpp"
#include <atomic>
#include <thread>
#include <mutex>
#include <chrono>
#include <iomanip>
using namespace chrono;

void require(bool ok) {
    if (!ok) {
        cerr << "verification failed" << endl;
        exit(2);
    }
}
U mix(U h, U x) {
    return (h ^ x) * 0x100000001b3ULL;
}
U profile(U h, Four f) {
    return mix(mix(mix(mix(h, f.x), f.y), f.u), f.v);
}
int main(int argc, char **argv) {
    int nt = argc > 1 ? atoi(argv[1]) : 1;
    int start = argc > 2 ? atoi(argv[2]) : 0;
    int step = argc > 3 ? atoi(argv[3]) : 1;
    int cnt = argc > 4 ? atoi(argv[4]) : 9000;
    constexpr int groups = 8192;
    require(nt >= 1 && nt <= 128 && 0 <= start && start < groups && 1 <= step && step <= groups &&
            cnt > 0 && cnt <= 10000);
    for (int i = 0; i < N; i++)
        require(costpoint(xco(i), yco(i)) >= 0);
    int total = 0;
    for (auto &a : {P, P, Q, R})
        for (int w : a)
            total += 2 * w;
    require(total - 34 * 187 == 112);
    prepare();
    Tables t;
    vector<Four> tasks;
    tasks.reserve(3800000);
    U task_hash = 0xcbf29ce484222325ULL;
    int diagonal = 0;
    for (int i = 0; i < int(t.u.size()); i++)
        for (int j = 0; j < int(t.v.size()); j++) {
            int n = t.gen(i, j, [&](Four f) {
                tasks.push_back(f);
                task_hash = profile(task_hash, f);
            });
            diagonal += (n > 0);
        }
    require(diagonal == 1066 && tasks.size() == 3727980);
    cout << "profiles " << diagonal << " " << tasks.size() << " " << task_hash << endl;
    int loops = min(cnt, 1 + (groups - 1 - start) / step);
    atomic<int> cursor(0);
    mutex lock;
    int finished = 0, processed = 0;
    U nodes = 0;
    auto begun = steady_clock::now();
    auto worker = [&]() {
        Search s;
        s.limit = ~U(0);
        for (;;) {
            int iter = cursor++;
            if (iter >= loops)
                return;
            int b = start + step * iter;
            U h = 0xcbf29ce484222325ULL, nn = 0, peak = 0;
            int seen = 0;
            for (size_t i = b; i < tasks.size(); i += groups) {
                auto f = tasks[i];
                if (s.solve(f)) {
                    lock_guard<mutex> done(lock);
                    cout << "FOUND " << i << " block " << b << endl;
                    show(s.solution);
                    exit(3);
                }
                require(!s.aborted);
                ++seen;
                nn += s.nodes;
                peak = max(peak, s.nodes);
                h = mix(profile(h, f), s.nodes);
            }
            lock_guard<mutex> done(lock);
            cout << "block " << b << " " << seen << " " << nn << " " << peak << " " << h << endl;
            nodes += nn;
            processed += seen;
            finished++;
            if (finished <= 3 || finished % 20 == 0 || finished == loops) {
                double seconds = duration<double>(steady_clock::now() - begun).count();
                cerr << finished << "/" << loops << " cases " << processed << " nodes " << nodes
                     << " seconds " << fixed << setprecision(1) << seconds << " rate "
                     << processed / seconds << endl;
            }
        }
    };
    vector<thread> pool;
    for (int k = 0; k < nt; k++)
        pool.emplace_back(worker);
    for (auto &w : pool)
        w.join();
    require(finished == loops);
    if (loops == groups)
        require(processed == int(tasks.size()));
    cout << (loops == groups ? "COMPLETE " : "PARTIAL ") << loops << " " << processed << " "
         << nodes << endl;
    return 0;
}
