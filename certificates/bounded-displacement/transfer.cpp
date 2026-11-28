#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

// Independent verification uses a row-by-row scan of a banded permutation matrix.
constexpr int prime = 65521;

int main(int argc, char **argv) {
    if (argc != 4) throw std::invalid_argument("transfer bandwidth term-count output");
    int k = std::stoi(argv[1]), count = std::stoi(argv[2]);
    if (k < 1 || k > 10 || count < 1) throw std::invalid_argument("invalid size");
    const unsigned limit = 1U << (2*k);
    std::vector<unsigned> masks;
    std::vector<int> index(limit, -1);
    for (unsigned m = 0; m < limit; ++m)
        if (std::popcount(m) == k) {
            index[m] = masks.size();
            masks.push_back(m);
        }
    std::vector<std::vector<int>> incoming(masks.size());
    for (unsigned src = 0; src < masks.size(); ++src) {
        unsigned mask = masks[src];
        for (int j = 0; j <= 2*k; ++j) {
            if (j == k || (mask & (1U << j))) continue;
            unsigned filled = mask | (1U << j);
            if (!(filled & 1U)) continue;
            int dest = index.at(filled >> 1);
            incoming.at(dest).push_back(src);
        }
    }
    // Compress adjacency to contiguous storage for the repeated transfer.
    std::vector<int> offsets = {0}, sources;
    for (const auto &row : incoming) {
        sources.insert(sources.end(), row.begin(), row.end());
        offsets.push_back(sources.size());
    }
    const int boundary = index.at((1U << k) - 1);
    std::vector<int> v(masks.size(), 0), next(v.size());
    v[boundary] = 1;
    std::ofstream out(argv[3]);
    if (!out) throw std::runtime_error("cannot create output");
    for (int n = 0; n < count; ++n) {
        out << v[boundary] << '\n';
        for (unsigned i = 0; i < v.size(); ++i) {
            unsigned total = 0;
            for (int j = offsets[i]; j < offsets[i+1]; ++j) total += v[sources[j]];
            next[i] = total % prime;
        }
        v.swap(next);
    }
}
