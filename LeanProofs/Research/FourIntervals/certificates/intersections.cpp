// Each subset mask indexes the minor in those columns of the rows selected so far.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>

constexpr int dimension = 7;
constexpr int full = (1 << dimension) - 1;
using Row = std::array<int, dimension>;
using Minors = std::array<int, full + 1>;

struct Arrangement {
    std::vector<Row> rows;
    std::array<std::vector<int>, dimension> masks;
    std::set<Row> rays;

    Arrangement() {
        for (int mask = 1; mask < full; ++mask) {
            int size = 0;
            for (int bits = mask; bits; bits &= bits - 1) ++size;
            masks[size].push_back(mask);
        }
    }

    static int expand(const Minors& parent, const Row& row, int mask) {
        int value = 0;
        for (int index = 0; index < dimension; ++index) {
            int bit = 1 << index;
            if (mask & bit) value = row[index] * parent[mask ^ bit] - value;
        }
        return value;
    }

    void record(const Minors& parent, const Row& row) {
        Row ray;
        int orientation = 0;
        for (int k = 0; k < dimension; ++k) {
            int cofactor = expand(parent, row, full ^ (1 << k));
            ray[k] = k % 2 ? -cofactor : cofactor;
            if (ray[k] == 0) continue;
            int sign = ray[k] > 0 ? 1 : -1;
            if (orientation && orientation != sign) return;
            orientation = sign;
        }
        if (!orientation) return;
        int divisor = 0;
        for (int x : ray) divisor = std::gcd(divisor, x);
        for (int& x : ray) x /= orientation * divisor;
        rays.insert(ray);
    }

    void extend(const Minors& parent, int start, int depth) {
        constexpr int needed = dimension - 1;
        int end = static_cast<int>(rows.size()) - (needed - depth) + 1;
        for (int i = start; i < end; ++i) {
            if (depth == needed) {
                record(parent, rows[i]);
                continue;
            }
            Minors next;
            bool independent = false;
            for (int mask : masks[depth]) {
                next[mask] = expand(parent, rows[i], mask);
                independent |= next[mask] != 0;
            }
            if (independent) extend(next, i + 1, depth + 1);
        }
    }
};

int main() {
    Arrangement arrangement;
    Row row;
    while (std::cin >> row[0]) {
        for (int k = 1; k < dimension; ++k)
            if (!(std::cin >> row[k])) throw std::runtime_error("incomplete row");
        // k! 2^k bounds every k-row minor and all partial expansion sums.
        for (int x : row)
            if (x < -2 || x > 2) throw std::runtime_error("row exceeds minor bound");
        arrangement.rows.push_back(row);
    }
    Minors seed{};
    seed[0] = 1;
    arrangement.extend(seed, 0, 1);
    for (const Row& ray : arrangement.rays) {
        for (int k = 0; k < dimension; ++k)
            std::cout << (k ? " " : "") << ray[k];
        std::cout << '\n';
    }
}
