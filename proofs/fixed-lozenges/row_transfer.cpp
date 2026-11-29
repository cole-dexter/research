// Counts disjoint lozenges by matching lower and upper unit triangles on successive diagonals.
// Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr unsigned cutoff = 6;
using Counts = std::array<std::uint64_t, cutoff + 1>;

void add_matched(Counts& dest, const Counts& source) {
    for (unsigned k = 1; k <= cutoff; ++k) dest[k] += source[k-1];
}

void report(unsigned side, const std::vector<Counts>& masks) {
    Counts total{};
    for (const Counts& values : masks)
        for (unsigned k = 0; k <= cutoff; ++k) total[k] += values[k];
    std::cout << side;
    for (auto count : total) std::cout << ' ' << count;
    std::cout << '\n';
}

int main() {
    // The side-18 graph has 459 possible lozenges. All stored counts are bounded by
    // binom(459,6) or a smaller binomial, so every addition below fits uint64_t.
    std::vector<Counts> frontier(2);
    frontier[0][0] = 1;
    report(1, frontier);
    for (unsigned length = 1; length < 18; ++length) {
        // The current diagonal has length positions. The next has length+1.
        // Bit j of a boundary mask marks an already matched upper triangle.
        std::vector<Counts> current(1U << (length + 1));
        for (unsigned m = 0; m < frontier.size(); ++m) current[2*m] = frontier[m];
        for (unsigned x = 0; x < length; ++x) {
            std::vector<Counts> next(current.size());
            unsigned old_bit = 1U << (x + 1), left_bit = 1U << x;
            for (unsigned m = 0; m < current.size(); ++m) {
                const Counts& src = current[m];
                // Bits up through x refer to the next diagonal. Higher bits refer
                // to the current diagonal. Discard the old x position after use.
                unsigned base = m & ~old_bit;
                for (unsigned k = 0; k <= cutoff; ++k) next[base][k] += src[k];
                if (!(m & old_bit)) add_matched(next[base], src);        // current x
                if (!(m & left_bit)) add_matched(next[base | left_bit], src); // next x
                add_matched(next[base | old_bit], src);                 // next x+1
            }
            current.swap(next);
        }
        frontier.swap(current);
        report(length + 1, frontier);
    }
}
