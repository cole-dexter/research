// Center-out verification of the palindromic Hamilton word census on S_n, 2 <= n <= 4.
// Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <vector>

using Permutation = std::vector<int>;
using Mask = std::uint32_t;
using Count = std::uint64_t;
constexpr int max_order = 24;

int order;
int product[max_order][max_order];
int inverse[max_order];
std::uint8_t forced_right[max_order][max_order][max_order];
std::uint8_t normalized_end[max_order][max_order];
std::map<int, std::vector<int>> cycle_classes;
std::array<Count, max_order> completions;
std::array<Count, max_order / 2> depth_counts;

// The middle edge is fixed. Adjacent partial products left, right enclose the
// current palindrome. Choosing new left endpoint x forces g = inverse(x) * left
// and new right endpoint z = right * g.
void extend(int left, int right, Mask unused, int depth) {
    ++depth_counts[depth];
    if (unused == 0) {
        ++completions[normalized_end[left][right]];
        return;
    }

    const auto &partners = forced_right[left][right];
    for (Mask choices = unused; choices != 0; choices &= choices - 1) {
        const int x = std::countr_zero(choices);
        const int z = partners[x];
        const Mask pair = (Mask{1} << x) | (Mask{1} << z);
        if (x != z && (unused & pair) == pair) {
            extend(x, z, unused ^ pair, depth + 1);
        }
    }
}

// The digits of the label are the cycle lengths in ascending order. This
// encoding is unambiguous for all supported n.
int cycle_type(const Permutation &g) {
    std::vector<bool> seen(g.size());
    std::vector<int> lengths;
    for (std::size_t i = 0; i < g.size(); ++i) {
        if (seen[i]) continue;
        int length = 0;
        std::size_t j = i;
        do {
            seen[j] = true;
            ++length;
            j = g[j];
        } while (j != i);
        lengths.push_back(length);
    }
    std::sort(lengths.begin(), lengths.end());
    int label = 0;
    for (int length : lengths) label = 10 * label + length;
    return label;
}

void initialize_group(int n) {
    Permutation identity(n);
    std::iota(identity.begin(), identity.end(), 0);
    Permutation current = identity;
    std::vector<Permutation> group;
    do {
        group.push_back(current);
    } while (std::next_permutation(current.begin(), current.end()));
    order = static_cast<int>(group.size());
    assert(order <= max_order && group.front() == identity);

    for (int i = 0; i < order; ++i) {
        cycle_classes[cycle_type(group[i])].push_back(i);
        for (int j = 0; j < order; ++j) {
            Permutation result(n);
            for (int k = 0; k < n; ++k) result[k] = group[j][group[i][k]];
            const auto it = std::lower_bound(group.begin(), group.end(), result);
            assert(it != group.end() && *it == result);
            product[i][j] = static_cast<int>(it - group.begin());
            if (product[i][j] == 0) inverse[i] = j;
        }
    }
    for (int a = 0; a < order; ++a) {
        for (int b = 0; b < order; ++b) {
            normalized_end[a][b] = product[inverse[a]][b];
            for (int x = 0; x < order; ++x) {
                forced_right[a][b][x] = product[b][product[inverse[x]][a]];
            }
        }
    }
}

int main(int argc, char **argv) {
    const std::string argument = argc == 2 ? argv[1] : "4";
    if (argc > 2 || (argument != "2" && argument != "3" && argument != "4")) {
        std::cerr << "usage: center_out [2|3|4]\n";
        return 2;
    }
    initialize_group(argument.front() - '0');
    const Mask all = (Mask{1} << order) - 1;
    Count total = 0;

    for (const auto &[label, centers] : cycle_classes) {
        const int h = centers.front();
        if (h == 0) continue;
        completions.fill(0);
        depth_counts.fill(0);
        extend(0, h, all ^ (Mask{1} | (Mask{1} << h)), 0);

        Count subtotal = 0;
        std::cout << "center=" << label << " size=" << centers.size();
        for (const auto &[end_label, ends] : cycle_classes) {
            Count count = 0;
            for (int e : ends) count += completions[e];
            std::cout << " end_" << end_label << "=" << count;
            subtotal += count;
        }
        std::cout << " per_center=" << subtotal << " nodes=";
        for (int depth = 0; depth < order / 2; ++depth) {
            std::cout << (depth == 0 ? "" : ",") << depth_counts[depth];
        }
        std::cout << '\n';
        total += subtotal * centers.size();
    }
    std::cout << "total=" << total << '\n';
}
