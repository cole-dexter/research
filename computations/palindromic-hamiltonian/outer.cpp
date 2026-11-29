// Outside-in subset recurrence for palindromic Hamiltonian words in S4.
// Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using Permutation = std::array<int, 4>;
using Mask = std::uint32_t;
using Count = std::uint64_t;
constexpr int order = 24;
constexpr Mask all_elements = (Mask(1) << order) - 1;
constexpr Count uncomputed = std::numeric_limits<Count>::max();

struct Transition {
    int inner_class = -1;
    int penultimate = -1;
    std::array<std::array<Mask, 256>, 3> chunk_image{};

    Mask transform(Mask mask) const {
        return chunk_image[0][mask & 255] | chunk_image[1][(mask >> 8) & 255] |
               chunk_image[2][mask >> 16];
    }
};

class Counter {
    std::vector<Permutation> elements;
    std::array<std::array<int, order>, order> product{};
    std::array<int, order> inverse{}, class_of{}, normalizer{};
    std::vector<int> representatives, class_sizes;
    std::array<std::array<Transition, order>, 4> transitions;
    std::vector<std::vector<Count>> memo;
    Count computed_states = 0;

    int conjugate(int h, int x) const {
        return product[product[h][x]][inverse[h]];
    }

    void build_group() {
        Permutation p = {0, 1, 2, 3};
        do {
            elements.push_back(p);
        } while (std::next_permutation(p.begin(), p.end()));
        for (int i = 0; i < order; ++i) {
            for (int j = 0; j < order; ++j) {
                Permutation composition;
                for (int k = 0; k < 4; ++k)
                    composition[k] = elements[i][elements[j][k]];
                product[i][j] = std::lower_bound(elements.begin(),elements.end(),composition)
                                - elements.begin();
                if (product[i][j] == 0) inverse[i] = j;
            }
        }

        class_of[0] = -1;
        for (int x = 1; x < order; ++x) {
            int rep = x;
            for (int h = 0; h < order; ++h) {
                int trial = conjugate(h,x);
                if (trial < rep) {
                    rep = trial;
                    normalizer[x] = h;
                }
            }
            if (rep == x) {
                representatives.push_back(rep);
                class_sizes.push_back(0);
            }
            auto iter = std::find(representatives.begin(),representatives.end(),rep);
            class_of[x] = iter - representatives.begin();
            ++class_sizes[class_of[x]];
        }
        assert(representatives.size() == transitions.size());
    }

    void build_transitions() {
        for (std::size_t c = 0; c < representatives.size(); ++c) {
            int p = representatives[c];
            for (int g = 1; g < order; ++g) {
                auto& tr = transitions[c][g];
                int gi = inverse[g];
                tr.penultimate = product[p][gi];
                int inner_terminal = product[gi][tr.penultimate];
                tr.inner_class = class_of[inner_terminal];
                if (inner_terminal == 0) continue;

                // Left-translate the interior by g^{-1}, then conjugate the
                // new terminal to its representative. This permutes 24 bits.
                for (int chunk = 0; chunk < 3; ++chunk) {
                    for (unsigned bits = 1; bits < 256; ++bits) {
                        int x = 8*chunk + std::countr_zero(bits);
                        int dest = conjugate(normalizer[inner_terminal],product[gi][x]);
                        tr.chunk_image[chunk][bits] =
                            tr.chunk_image[chunk][bits & (bits-1)] | (Mask(1) << dest);
                    }
                }
            }
        }
    }

    Count count(int c, Mask used) {
        if (std::popcount(used) == 2) return 1;
        // All normalized states contain the identity, so bit zero is implicit.
        Count& saved = memo[c][used >> 1];
        if (saved != uncomputed) return saved;
        ++computed_states;
        int terminal = representatives[c];
        Mask inside = used & ~(Mask(1) | (Mask(1) << terminal));
        Count sum = 0;
        for (Mask choices = inside; choices; choices &= choices-1) {
            int g = std::countr_zero(choices);
            const auto& tr = transitions[c][g];
            if (tr.inner_class < 0 || !(inside & (Mask(1) << tr.penultimate))) continue;
            sum += count(tr.inner_class,tr.transform(inside));
        }
        return saved = sum;
    }

public:
    Counter() {
        build_group();
        build_transitions();
        for (std::size_t c = 0; c < representatives.size(); ++c)
            memo.emplace_back(1 << 23,uncomputed);
    }

    void run() {
        Count total = 0;
        for (std::size_t c = 0; c < representatives.size(); ++c) {
            int rep = representatives[c];
            Count fixed = count(c,all_elements);
            std::cout << "terminal " << rep << " perm ";
            for (int j : elements[rep]) std::cout << j+1;
            std::cout << " multiplicity " << class_sizes[c] << " per " << fixed
                      << " aggregate " << fixed*class_sizes[c] << '\n';
            total += fixed*class_sizes[c];
        }
        assert(total % 24 == 0);
        std::cout << "total " << total << " automorphism orbits " << total/24
                  << " states " << computed_states << '\n';
    }
};

int main() {
    Counter counter;
    counter.run();
}
