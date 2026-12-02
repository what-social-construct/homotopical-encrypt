// Exact scalar list census for RS[16,8] on F_17^x at five errors.
// Build with c++ -O3 -std=c++17 and run without arguments (about 416 MiB).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <unordered_map>
#include <vector>

namespace {
constexpr int field = 17;
constexpr int sites = 16;
constexpr int checks = 8;
constexpr int radius = 5;
using Syndrome = std::array<int, checks>;
using Sites = std::array<Syndrome, sites>;

int inverse(int value) {
    for (int i = 1; i < field; ++i) {
        if ((value * i) % field == 1) return i;
    }
    std::abort();
}

class Census {
    Sites columns{};
    std::array<int, field> inverses{};
    // Projective representatives with first nonzero entry at j form a
    // chart of size 17^(7-j); chartStart[j] is its array offset.
    std::array<int, checks> chartStart{};
    std::vector<uint8_t> multiplicity;

    void record(const Syndrome& raw) {
        int pivot = 0;
        while (pivot < checks && raw[pivot] == 0) ++pivot;
        if (pivot == checks) std::abort(); // Every <=5 columns are independent.
        int suffix = 0;
        const int scale = inverses[raw[pivot]];
        for (int j = pivot + 1; j < checks; ++j)
            suffix = field * suffix + (raw[j] * scale) % field;
        uint8_t& count = multiplicity[chartStart[pivot] + suffix];
        if (count >= 7) std::abort();
        ++count;
        ++atLeast[count];
        if (count == 5) {
            Syndrome normalized{};
            for (int j = pivot; j < checks; ++j)
                normalized[j] = (raw[j] * scale) % field;
            heavy.push_back(normalized);
        }
    }

    void enumerate(int firstSite, int remaining, bool firstCoefficient,
                   const Syndrome& syndrome) {
        if (remaining == 0) {
            record(syndrome);
            return;
        }
        for (int i = firstSite; i <= sites - remaining; ++i) {
            Syndrome next = syndrome;
            // Quotient by common nonzero scaling of the error array.
            const int lastCoefficient = firstCoefficient ? 1 : field - 1;
            for (int coefficient = 1; coefficient <= lastCoefficient; ++coefficient) {
                for (int j = 0; j < checks; ++j) {
                    next[j] += columns[i][j];
                    if (next[j] >= field) next[j] -= field;
                }
                enumerate(i + 1, remaining - 1, false, next);
            }
        }
    }

public:
    std::array<uint64_t, 8> atLeast{};
    std::vector<Syndrome> heavy;

    Census() {
        for (int i = 1; i < field; ++i) inverses[i] = inverse(i);
        int chartSize = 1;
        for (int j = 1; j < checks; ++j) chartSize *= field;
        int total = 0;
        for (int j = 0; j < checks; ++j) {
            chartStart[j] = total;
            total += chartSize;
            chartSize /= field;
        }
        multiplicity.resize(total);
        for (int i = 0; i < sites; ++i) {
            columns[i][0] = 1;
            for (int j = 1; j < checks; ++j)
                columns[i][j] = (i + 1) * columns[i][j - 1] % field;
        }
    }

    void run() {
        for (int weight = 1; weight <= radius; ++weight)
            enumerate(0, weight, true, Syndrome{});
    }

    int maxHeavyOnLine() const {
        int maximum = 0;
        for (const Syndrome& anchor : heavy) {
            int pivot = 0;
            while (anchor[pivot] == 0) ++pivot;
            // Two other points project to the same projective direction modulo
            // the anchor precisely when the three points are collinear.
            std::unordered_map<int, int> directions;
            for (const Syndrome& point : heavy) {
                if (point == anchor) continue;
                Syndrome delta{};
                for (int j = 0; j < checks; ++j)
                    delta[j] = (point[j] - point[pivot] * anchor[j] + field * field) % field;
                int first = 0;
                while (delta[first] == 0) ++first;
                int direction = 0;
                for (int j = 0; j < checks; ++j) {
                    if (j == pivot) continue;
                    direction = field * direction + delta[j] * inverses[delta[first]] % field;
                }
                maximum = std::max(maximum, 1 + ++directions[direction]);
            }
        }
        return maximum;
    }
};
} // namespace

int main() {
    Census census;
    census.run();
    const std::array<uint64_t, 8> expected{
        0, 235399176, 53505720, 4808552, 146600, 1200, 16, 0
    };
    uint64_t total = 0;
    for (int i = 1; i <= 7; ++i) {
        std::cout << "projective syndromes with at least " << i
                  << " list entries: " << census.atLeast[i] << '\n';
        total += census.atLeast[i];
    }
    const int maxCollinear = census.maxHeavyOnLine();
    std::cout << "projective errors enumerated: " << total
              << "\nmaximum heavy points on one line: " << maxCollinear << '\n';
    return (census.atLeast == expected && total == 293861264 &&
            census.heavy.size() == 1200 && maxCollinear == 4) ? 0 : 1;
}
