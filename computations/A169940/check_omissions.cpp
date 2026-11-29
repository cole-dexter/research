// Independent finite checks for the deficit-five diagonal of OEIS A169940.
// Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
// Compile with g++ -std=c++20 -O3 -mpopcnt check_omissions.cpp -o check_omissions
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>

using Mask = unsigned __int128;
constexpr int deficit = 5;

int population(Mask mask) {
    return std::popcount(static_cast<std::uint64_t>(mask)) +
           std::popcount(static_cast<std::uint64_t>(mask >> 64));
}

Mask shift(Mask mask, int displacement) {
    return displacement < 0 ? mask >> -displacement : mask << displacement;
}

std::uint64_t count_diagonal(int n) {
    const Mask universe = (Mask(1) << (n + 1)) - 1;
    std::array<Mask, 2 * deficit + 1> window;
    for (int h = -deficit; h <= deficit; ++h)
        window[h + deficit] = universe & shift(universe, h);

    std::uint64_t count = 0;
    // Process each subset exactly once, storing its reflection about n/2 as well.
    auto visit = [&](auto&& self, Mask missing, Mask reflected, int size, int next) -> void {
        int best_deficit = deficit + 1;
        for (int h = -deficit; h <= deficit; ++h) {
            Mask lost = (missing | shift(reflected, h)) & window[h + deficit];
            best_deficit = std::min(best_deficit, std::abs(h) + population(lost));
            if (best_deficit < deficit) break;
        }
        count += best_deficit == deficit;
        if (size < deficit)
            for (int site = next; site < n; ++site)
                self(self, missing | (Mask(1) << site), reflected | (Mask(1) << (n-site)),
                     size + 1, site + 1);
    };
    visit(visit, 0, 0, 0, 1);
    return count;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: check_omissions FIRST_N LAST_N (5..126)\n";
        return 2;
    }
    try {
        int first = std::stoi(argv[1]), last = std::stoi(argv[2]);
        if (first < 5 || first > last || last > 126)
            throw std::out_of_range("degree range");
        for (int n = first; n <= last; ++n)
            std::cout << n << ' ' << count_diagonal(n) << std::endl;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
