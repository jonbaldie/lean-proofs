// c++ -O2 -std=c++17 generate.cpp -o /tmp/four-walls
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Int = std::int64_t;
using Row = std::array<Int, 6>;
// Four blocks of ten rows: sum starts, sum ends, difference starts, difference ends.
using Endpoints = std::array<Row, 40>;
using Walls = std::vector<Row>;

Endpoints initialEndpoints(bool equalGaps) {
    Endpoints table{};
    for (int k = 0; k < 6; ++k) {
        std::array<int, 7> parameter{};
        int next = 0;
        for (int t = 0; t < 7; ++t) {
            if (t == (equalGaps ? 5 : 4))
                parameter[t] = parameter[equalGaps ? 1 : 2];
            else
                parameter[t] = (next++ == k);
        }
        std::array<int, 8> e{};
        std::partial_sum(parameter.begin(), parameter.end(), e.begin() + 1);
        int pair = 0;
        for (int i = 0; i < 4; ++i) {
            for (int j = i; j < 4; ++j, ++pair) {
                table[pair][k] = e[2*i] + e[2*j];
                table[10 + pair][k] = e[2*i + 1] + e[2*j + 1];
                table[20 + pair][k] = i == j ? 0 : e[2*j] - e[2*i + 1];
                table[30 + pair][k] = e[2*j + 1] - e[2*i];
            }
        }
    }
    return table;
}

bool changesSign(const Row& row) {
    auto [lo, hi] = std::minmax_element(row.begin(), row.end());
    return *lo < 0 && 0 < *hi;
}

Walls initialWalls(const Endpoints& table) {
    std::set<Row> distinct;
    for (int offset : {0, 20}) {
        for (int i = offset; i < offset + 20; ++i) {
            for (int j = offset; j < i; ++j) {
                Row normal;
                Int divisor = 0;
                for (int k = 0; k < 6; ++k) {
                    normal[k] = table[i][k] - table[j][k];
                    divisor = std::gcd(divisor, normal[k]);
                }
                if (!changesSign(normal)) continue;
                if (*std::find_if(normal.begin(), normal.end(), [](Int v){return v != 0;}) < 0)
                    divisor = -divisor;
                for (Int& v : normal) v /= divisor;
                distinct.insert(normal);
            }
        }
    }
    return {distinct.begin(), distinct.end()};
}

struct Bounds {
    Row lower, upper;
};

Int center(const Row& row) {
    return std::accumulate(row.begin(), row.end(), Int{0});
}

Bounds minimum(Bounds a, const Bounds& b) {
    for (int k = 0; k < 6; ++k) a.lower[k] = std::min(a.lower[k], b.lower[k]);
    if (center(b.upper) < center(a.upper)) a.upper = b.upper;
    return a;
}

Bounds maximum(Bounds a, const Bounds& b) {
    for (int k = 0; k < 6; ++k) a.upper[k] = std::max(a.upper[k], b.upper[k]);
    if (center(a.lower) < center(b.lower)) a.lower = b.lower;
    return a;
}

std::array<Bounds, 10> sortedEndpoints(const Endpoints& points, int offset) {
    std::array<Bounds, 10> sorted;
    for (int i = 9; i >= 0; --i) {
        Bounds carry{points[offset + i], points[offset + i]};
        for (int j = i; j < 9; ++j) {
            auto next = sorted[j + 1];
            sorted[j] = minimum(carry, next);
            carry = maximum(carry, next);
        }
        sorted[9] = carry;
    }
    return sorted;
}

Row holeBound(const Endpoints& points, int offset, bool upper) {
    auto left = sortedEndpoints(points, offset);
    auto right = sortedEndpoints(points, offset + 10);
    Bounds prev{}, zero{};
    Row holes{};
    for (int i = 0; i < 10; ++i) {
        Bounds gap;
        for (int k = 0; k < 6; ++k) {
            gap.lower[k] = left[i].lower[k] - prev.upper[k];
            gap.upper[k] = left[i].upper[k] - prev.lower[k];
        }
        auto part = maximum(zero, gap);
        for (int k = 0; k < 6; ++k) holes[k] += upper ? part.upper[k] : part.lower[k];
        prev = right[i];
    }
    return holes;
}

Row excessBound(const Endpoints& points) {
    Row sum = holeBound(points, 0, false);
    Row difference = holeBound(points, 20, true);
    for (int k = 0; k < 6; ++k) difference[k] = 2*difference[k] - sum[k];
    return difference;
}

bool nonpositive(const Row& row) {
    return *std::max_element(row.begin(), row.end()) <= 0;
}

struct Split {
    int i, j;
    Int p, q;

    Int newValue(const Row& r) const {
        return p*r[i] + q*r[j];
    }

    Endpoints child(Endpoints points, int replaced) const {
        for (auto& row : points) row[replaced] = newValue(row);
        return points;
    }

    Walls child(const Walls& walls, int replaced) const {
        Walls out;
        for (auto wall : walls) {
            wall[replaced] = newValue(wall);
            if (changesSign(wall)) out.push_back(wall);
        }
        return out;
    }
};

// This score only orders candidate cuts. Leaf acceptance uses exact signed integers.
double score(const Split& cut, const Endpoints& points, const Walls& walls, int depth) {
    double value = 0;
    for (const auto& wall : walls) {
        Int a = wall[cut.i], b = wall[cut.j];
        if (!((a < 0 && b > 0) || (a > 0 && b < 0))) continue;
        bool positive = false, negative = false;
        for (int k = 0; k < 6; ++k) {
            if (k == cut.i || k == cut.j) continue;
            positive |= wall[k] > 0;
            negative |= wall[k] < 0;
        }
        Int n = cut.newValue(wall);
        if (!n) value += .2;
        positive |= n > 0;
        negative |= n < 0;
        for (Int old : {a, b})
            value += !((positive || old > 0) && (negative || old < 0));
    }
    value /= 1 + .08 * (cut.p + cut.q - 2);
    if (depth < 19) {
        double error = 0, closed = 0;
        for (int k : {cut.i, cut.j}) {
            auto child = cut.child(points, k);
            auto bound = excessBound(child);
            double childError = 0;
            for (int j = 0; j < 6; ++j)
                childError += std::max(0.0, double(bound[j]) / std::max<Int>(1, child[19][j]));
            error += childError;
            if (nonpositive(bound)) closed += 3;
        }
        value += 12 * (closed - error);
    }
    return value;
}

Split chooseSplit(const Endpoints& points, const Walls& walls, int depth) {
    double best = -std::numeric_limits<double>::infinity();
    Split chosen{-1, -1, 0, 0};
    for (int i = 0; i < 6; ++i) {
        for (int j = i + 1; j < 6; ++j) {
            std::set<std::pair<Int, Int>> ratios;
            for (const auto& wall : walls) {
                Int a = wall[i], b = wall[j];
                if (!((a < 0 && b > 0) || (a > 0 && b < 0))) continue;
                Int g = std::gcd(a, b);
                ratios.emplace(std::abs(b)/g, std::abs(a)/g);
            }
            for (auto [p, q] : ratios) {
                Split cut{i, j, p, q};
                double value = score(cut, points, walls, depth);
                if (value > best) {
                    best = value;
                    chosen = cut;
                }
            }
        }
    }
    if (chosen.i < 0) throw std::runtime_error("Uncertified cone has no split");
    return chosen;
}

std::size_t writeTree(const Endpoints& points, const Walls& walls, int depth) {
    if (nonpositive(excessBound(points))) {
        std::cout << ".\n";
        return 1;
    }
    auto cut = chooseSplit(points, walls, depth);
    std::cout << cut.i << ' ' << cut.j << ' ' << cut.p << ' ' << cut.q << '\n';
    std::size_t leaves = 0;
    for (int k : {cut.i, cut.j})
        leaves += writeTree(cut.child(points, k), cut.child(walls, k), depth + 1);
    return leaves;
}

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "gaps" && std::string(argv[1]) != "widths")) {
        std::cerr << "Usage: four-walls gaps|widths\n";
        return 1;
    }
    auto points = initialEndpoints(std::string(argv[1]) == "gaps");
    auto leaves = writeTree(points, initialWalls(points), 0);
    std::cerr << leaves << " leaves\n";
    return !std::cout;
}
