#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

using Mask = std::uint64_t;
using Pair = std::pair<Mask, Mask>;
constexpr int maxMass = 10;
struct Minimum {
    int cost = std::numeric_limits<int>::max();
    std::vector<Pair> minimizers;
};
std::array<Minimum, maxMass + 1> minimum;
std::array<int, 5> oneSetMin{0, 100, 100, 100, 100};

Mask addT(Mask p) {
    return p | (p << 1) | (p << 2) | (p << 3) | (p << 7);
}

Mask addR(Mask p) {
    return (p << 1) | (p << 2) | (p << 3);
}

void enumerate(Mask pMask, int p, int largest) {
    const int pOut = std::popcount(addT(pMask));
    if (p <= 4) {
        oneSetMin[p] = std::min(oneSetMin[p], pOut - p);
    }
    for (Mask vMask = pMask;; vMask = (vMask - 1) & pMask) {
        const int q = std::popcount(vMask);
        const int w = p + q;
        if (w <= maxMass && p-q <= 4) {
            const int c = pOut + std::popcount(addT(vMask) | addR(pMask)) - w;
            auto &record = minimum[w];
            if (c < record.cost) {
                record.cost = c;
                record.minimizers.clear();
            }
            if (c == record.cost) {
                record.minimizers.emplace_back(pMask, vMask);
            }
        }
        if (vMask == 0) break;
    }
    if (p == 7) return;
    for (int gap = 1; gap <= 7; ++gap) {
        const int next = largest + gap;
        enumerate(pMask | (Mask{1} << next), p+1, next);
    }
}

int main() {
    enumerate(1, 1, 0);
    if (oneSetMin != std::array<int,5>{0,4,5,6,7}) {
        throw std::runtime_error("Unexpected one-set minimum");
    }
    const std::array<int,11> expected{0,7,8,9,10,11,12,13,13,14,14};
    for (int w = 1; w <= maxMass; ++w) {
        if (minimum[w].cost != expected[w]) {
            throw std::runtime_error("Unexpected joint minimum");
        }
        std::cout << w << " " << minimum[w].cost << '\n';
    }
    const std::array<Pair,3> seeds{Pair{3,2},Pair{3,3},Pair{7,6}};
    for (int w = 3; w <= 5; ++w) {
        if (minimum[w].minimizers != std::vector<Pair>{seeds[w-3]}) {
            throw std::runtime_error("Unexpected exceptional minimizer");
        }
    }
    std::cout << "All three exceptional seeds are unique.\n";
}
