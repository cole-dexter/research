// Independent transfer: introduce the next row and column together.
// Low mask bits are the oldest unmatched vertices in the last k positions.
#include <bit>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

int main(int argc, char** argv) {
    if (argc != 3) throw std::runtime_error("usage: paired_transfer bandwidth count");
    const int k = std::stoi(argv[1]), count = std::stoi(argv[2]);
    if (k < 1 || k > 9 || count < 1) throw std::runtime_error("invalid input");
    const int limit = 1 << k;
    std::vector<int> index(limit * limit, -1);
    std::vector<std::pair<int, int>> states;
    for (int a = 0; a < limit; ++a) {
        for (int b = 0; b < limit; ++b) {
            if (std::popcount(unsigned(a)) != std::popcount(unsigned(b))) continue;
            index[a * limit + b] = states.size();
            states.emplace_back(a, b);
        }
    }

    std::vector<std::vector<int>> sources(states.size());
    std::vector<int> choices = {0}; // No earlier partner.
    for (int bit = 1; bit < limit; bit *= 2) choices.push_back(bit);
    for (int i = 0; i < int(states.size()); ++i) {
        const auto [rows, cols] = states[i];
        for (int r : choices) {
            if (r && !(rows & r)) continue;
            for (int c : choices) {
                if (c && !(cols & c)) continue;
                const int remRows = rows ^ r, remCols = cols ^ c;
                if ((remRows | remCols) & 1) continue;
                const int nextRows = (remRows >> 1) | (c ? 0 : limit / 2);
                const int nextCols = (remCols >> 1) | (r ? 0 : limit / 2);
                const int dest = index.at(nextRows * limit + nextCols);
                sources.at(dest).push_back(i);
            }
        }
    }

    std::vector<unsigned> current(states.size()), next(states.size());
    current[0] = 1;
    for (int n = 0; n < count; ++n) {
        std::cout << current[0] << '\n';
        for (int i = 0; i < int(states.size()); ++i) {
            unsigned sum = 0;
            for (int j : sources[i]) sum += current[j];
            next[i] = sum % 65521;
        }
        current.swap(next);
    }
}
