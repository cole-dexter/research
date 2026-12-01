// Reproduce with a C++17 compiler:
//   g++ -std=c++17 -O2 -Wall -Wextra -Werror check_gap.cpp -o check_gap
//   ./check_gap 64 8
// The first cutoff checks every run-length triple in both symbol patterns.
// The second enumerates every target over alphabets of sizes 2, 3, and 4.
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::string;

// Maximize Hamming(source,target) minus alignment cost.  An insertion can
// choose a mismatching output symbol, and a diagonal chooses its source symbol.
int unrestricted_gap(const Word &source) {
    int n = static_cast<int>(source.size());
    std::vector<int> previous(n + 1, 0), current(n + 1);
    for (int i = 1; i <= n; ++i) {
        current[0] = -i;
        for (int j = 1; j <= n; ++j) {
            int diagonal = previous[j - 1] + (source[i-1] != source[j-1]);
            current[j] = std::max({previous[j]-1, current[j-1], diagonal});
        }
        previous.swap(current);
    }
    return previous[n];
}

// Ordinary Wagner-Fischer distance to a fixed target, separately from the
// optimizer. previous[i] is distance from source[0:i] to the target prefix.
std::vector<int> append_target_letter(const Word &source, char letter,
                                      const std::vector<int> &previous) {
    std::vector<int> next(previous.size());
    next[0] = previous[0] + 1;
    for (std::size_t i = 1; i < next.size(); ++i) {
        int diagonal = previous[i-1] + (source[i-1] != letter);
        next[i] = std::min({diagonal, previous[i]+1, next[i-1]+1});
    }
    return next;
}

int fixed_gap(const Word &source, const Word &target) {
    std::vector<int> row(source.size()+1);
    std::iota(row.begin(), row.end(), 0);
    int different = 0;
    for (std::size_t j = 0; j < target.size(); ++j) {
        different += source[j] != target[j];
        row = append_target_letter(source, target[j], row);
    }
    return different-row.back();
}

void all_targets(const Word &source, int alphabet, std::size_t depth,
                 const std::vector<int> &row, int mismatches, int &best,
                 long long &comparisons) {
    if (depth == source.size()) {
        ++comparisons;
        best = std::max(best, mismatches - row.back());
        return;
    }
    for (int i = 0; i < alphabet; ++i) {
        char symbol = static_cast<char>('a' + i);
        auto next = append_target_letter(source, symbol, row);
        all_targets(source, alphabet, depth+1, next,
                    mismatches+(source[depth] != symbol), best, comparisons);
    }
}

int main(int argc, char **argv) {
    int limit = argc > 1 ? std::stoi(argv[1]) : 64;
    int brute_limit = argc > 2 ? std::stoi(argv[2]) : 8;
    if (limit < 3 || brute_limit < 3 || brute_limit > limit || brute_limit > 12) {
        std::cerr << "Use maximum length >=3 and brute length from 3 to min(maximum,12).\n";
        return 2;
    }
    long long sources = 0, comparisons[5] = {}, checks[5] = {};
    for (int n = 3; n <= limit; ++n) {
        for (int first = 1; first < n-1; ++first) {
            for (int middle = 1; middle < n-first; ++middle) {
                int last = n-first-middle;
                int shortest = std::min({first,middle,last});
                for (char final : {'a','c'}) {
                    Word source = Word(first,'a') + Word(middle,'b') + Word(last, final);
                    Word witness = source.substr(shortest) + Word(shortest,'b');
                    if (unrestricted_gap(source) != shortest ||
                        fixed_gap(source, witness) != shortest) {
                        std::cerr << "Gap or witness failed on " << source << '\n';
                        return 1;
                    }
                    ++sources;
                    if (n > brute_limit) continue;
                    for (int alphabet = (final == 'a' ? 2 : 3); alphabet <= 4; ++alphabet) {
                        std::vector<int> row(n+1);
                        std::iota(row.begin(), row.end(), 0);
                        int best = 0;
                        all_targets(source, alphabet, 0, row, 0, best, comparisons[alphabet]);
                        ++checks[alphabet];
                        if (best != shortest) {
                            std::cerr << "Exhaustive comparison failed on " << source
                                      << " with alphabet " << alphabet << '\n';
                            return 1;
                        }
                    }
                }
            }
        }
    }
    std::cout << "Lengths 3.." << limit << ": " << sources
              << " canonical three-run sources checked by alignment DP and fixed witness.\n";
    for (int alphabet = 2; alphabet <= 4; ++alphabet) {
        std::cout << "Lengths 3.." << brute_limit << ", alphabet " << alphabet << ": "
                  << checks[alphabet] << " source shapes, " << comparisons[alphabet]
                  << " target words compared by ordinary edit distance.\n";
    }
}
