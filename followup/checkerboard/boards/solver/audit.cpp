#include "tight.hpp"
#include <iomanip>

using namespace second;
using namespace std::chrono;
Sig checksum(Sig h, Sig a) {
    h += a;
    h = (h ^ (h >> 30)) * 0xbf58476d1ce4e5b9ULL;
    h = (h ^ (h >> 27)) * 0x94d049bb133111ebULL;
    return h ^ (h >> 31);
}
template <int N, int W>
int replay(const Board &b, int jobs, int size, int start, int step, int limit) {
    cout << "board " << b.n << " " << b.e << " target " << b.k << " groups " << size << endl;
    check(b.n == N && b.e == 0);
    Data<W> data(b);
    vector<Job> todo;
    Sig signature = 0;
    auto all = enumerate(b, [&](Tuple t, int spare) {
        if (!canonical(t, N))
            return;
        for (Sig z : {t.x, t.y, t.u, t.v, Sig(spare)})
            signature = checksum(signature, z);
        todo.push_back({t, spare});
    });
    if constexpr (N == 22)
        check(all == 7810053 && todo.size() == 3721089);
    else
        check(all == 41799 && todo.size() == 11128);
    all = todo.size();
    cout << "universe " << all << " digest " << signature << endl;
    atomic<int> next{0};
    mutex out;
    Sig total = 0, feasible = 0, states = 0, expanded = 0;
    int iterations = min(limit, 1 + (size - 1 - start) / step), done = 0;
    auto begin = steady_clock::now();
    auto worker = [&] {
        TightWalk<N, W> s(data);
        for (;;) {
            int k = next++;
            if (k >= iterations)
                return;
            int index = start + k * step;
            Sig count = 0, nodes = 0, passed = 0, ex = 0, peak = 0, h = index + 1;
            for (size_t i = index; i < todo.size(); i += size) {
                if (s.run(todo[i])) {
                    lock_guard<mutex> print(out);
                    cout << "WITNESS " << i << endl;
                    s.witness();
                    exit(3);
                }
                count++;
                passed += s.visits > 0;
                nodes += s.visits;
                ex += s.expanded;
                peak = max(peak, s.visits);
                h = checksum(checksum(h, s.visits), s.expanded);
            }
            lock_guard<mutex> print(out);
            cout << "chunk " << index << " " << count << " " << passed << " " << nodes << " " << ex
                 << " " << peak << " " << h << endl;
            total += count;
            feasible += passed;
            states += nodes;
            expanded += ex;
            if (++done <= 3 || done % 16 == 0 || done == iterations) {
                double elapsed = duration<double>(steady_clock::now() - begin).count();
                cerr << done << "/" << iterations << " " << total << " " << states << " " << fixed
                     << setprecision(2) << elapsed << " secs " << total / elapsed << " cases/s"
                     << endl;
            }
        }
    };
    vector<thread> pool;
    for (int i = 0; i < jobs; i++)
        pool.emplace_back(worker);
    for (auto &t : pool)
        t.join();
    check(iterations == done);
    if (done == size)
        check(total == all);
    cout << (done == size ? "EXCLUDED " : "PARTIAL ") << done << " " << total << " " << feasible
         << " " << states << " " << expanded << endl;
    return 0;
}
int main(int argc, char **argv) {
    if (argc < 3) {
        cerr << "audit n e [threads groups first stride count]\n";
        return 1;
    }
    auto &b = board(atoi(argv[1]), atoi(argv[2]));
    int jobs = argc > 3 ? atoi(argv[3]) : 1,
        size = argc > 4 ? atoi(argv[4]) : (b.n == 22 ? 8192 : 256);
    int start = argc > 5 ? atoi(argv[5]) : 0, step = argc > 6 ? atoi(argv[6]) : 1,
        limit = argc > 7 ? atoi(argv[7]) : size;
    check(1 <= jobs && jobs <= 128 && size > 0 && size <= 1000000 && 0 <= start && start < size &&
          step > 0 && step <= size && limit > 0);
    if (b.n == 22)
        return replay<22, 4>(b, jobs, size, start, step, limit);
    if (b.n == 28)
        return replay<28, 7>(b, jobs, size, start, step, limit);
    return 1;
}
