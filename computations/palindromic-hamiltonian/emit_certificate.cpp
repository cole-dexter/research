// Generate the optional certificate for Lean's decimal evaluation.
// Co-authors and owners: Cole Dexter and GPT 6.2 Astra.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <vector>

namespace {
using Mask = std::uint32_t;
using Count = std::uint64_t;
using Perm = std::array<int, 4>;
constexpr int order = 24;
constexpr Mask full = (Mask{1} << order) - 1;
constexpr std::array<int, 4> representative{1, 3, 7, 9};

struct Row {
    unsigned cls;
    Mask mask;
    Count value;
};

struct Map {
    unsigned cls, left, right;
    std::array<std::array<Mask, 256>, 3> image{};

    Mask apply(Mask s) const {
        return image[0][s & 255] | image[1][(s >> 8) & 255] | image[2][s >> 16];
    }
};

struct Child {
    const Map* map;
    Mask mask;
};

Mask key(unsigned cls, Mask s) { return (cls << 24) | s; }

void write_little(std::ostream& stream, Count x, unsigned bytes) {
    for (unsigned j = 0; j < bytes; ++j) {
        stream.put(static_cast<char>((x >> (8*j)) & 255));
    }
}

class Certificate {
    int product[order][order]{}, inverse[order]{};
    std::array<std::array<std::vector<Map>, order>, 4> maps;
    std::unordered_map<Mask, Count> values;

    void initialize_group() {
        std::vector<Perm> group;
        Perm p{0, 1, 2, 3};
        do { group.push_back(p); } while (std::next_permutation(p.begin(), p.end()));
        for (int i = 0; i < order; ++i) {
            for (int j = 0; j < order; ++j) {
                for (int k = 0; k < 4; ++k) p[k] = group[i][group[j][k]];
                product[i][j] = std::lower_bound(group.begin(), group.end(), p) - group.begin();
                if (product[i][j] == 0) inverse[i] = j;
            }
        }
    }

    void initialize_maps() {
        for (unsigned c = 0; c < representative.size(); ++c) {
            for (int g = 0; g < order; ++g) {
                const int y = product[representative[c]][inverse[g]];
                if (y == g) continue;
                for (bool reverse : {false, true}) {
                    const int x = reverse ? y : g;
                    const int t = reverse ? g : y;
                    for (int h = 0; h < order; ++h) {
                        const unsigned a = product[h][inverse[x]], b = inverse[h];
                        const int terminal = product[product[a][t]][b];
                        auto rep = std::find(representative.begin(), representative.end(), terminal);
                        if (rep == representative.end()) continue;
                        Map transform{static_cast<unsigned>(rep - representative.begin()), a, b, {}};
                        for (int j = 0; j < 3; ++j) {
                            for (unsigned bits = 1; bits < 256; ++bits) {
                                const int i = 8*j + std::countr_zero(bits);
                                const int dest = product[product[a][i]][b];
                                transform.image[j][bits] = transform.image[j][bits & (bits-1)] | (Mask{1} << dest);
                            }
                        }
                        maps[c][g].push_back(transform);
                    }
                }
            }
        }
    }

    template<class Visit>
    void visit_children(unsigned c, Mask s, Visit visit) const {
        const int p = representative[c];
        const Mask inside = s & ~(Mask{1} | (Mask{1} << p));
        for (Mask choices = inside; choices; choices &= choices-1) {
            const unsigned g = std::countr_zero(choices);
            const unsigned y = product[p][inverse[g]];
            if (y == g || !(inside & (Mask{1} << y))) continue;
            Child next{nullptr, full+1};
            for (const auto& transform : maps[c][g]) {
                const Mask candidate = transform.apply(inside);
                if (candidate < next.mask) next = {&transform, candidate};
            }
            if (!next.map) throw std::logic_error("no normalizing affine map");
            visit(g, next);
        }
    }

    Count count(unsigned c, Mask s) {
        auto it = values.find(key(c, s));
        if (it != values.end()) return it->second;
        Count total = 0;
        if (std::popcount(s) == 2) total = 1;
        else visit_children(c, s, [&](unsigned, Child child) { total += count(child.map->cls, child.mask); });
        values.emplace(key(c, s), total);
        return total;
    }

public:
    Certificate() {
        initialize_group();
        initialize_maps();
        for (unsigned c = 0; c < representative.size(); ++c) count(c, full);
    }

    void write(std::ostream& stream) const {
        std::vector<Row> rows;
        for (auto [id, value] : values) rows.push_back({id >> 24, id & full, value});
        std::sort(rows.begin(), rows.end(), [](const Row& x, const Row& y) {
            return std::tuple(std::popcount(x.mask), x.cls, x.mask)
                 < std::tuple(std::popcount(y.mask), y.cls, y.mask);
        });
        std::unordered_map<Mask, Count> index;
        std::vector<std::pair<Count, Count>> entries;
        std::vector<Count> edges;
        for (const Row& r : rows) {
            const Count start = edges.size();
            visit_children(r.cls, r.mask, [&](unsigned g, Child child) {
                const Map& map = *child.map;
                const Count j = index.at(key(map.cls, child.mask));
                if (j >= (1u << 19)) throw std::length_error("child index too large");
                edges.push_back(j | (Count{map.left} << 19) | (Count{map.right} << 24) | (Count{g} << 29));
            });
            const Count k = std::popcount(r.mask)/2 - 1;
            const Count descriptor = r.mask | (Count{r.cls} << 24) | (k << 26) | (r.value << 30);
            entries.emplace_back(descriptor, (start << 5) | (edges.size()-start));
            index.emplace(key(r.cls, r.mask), entries.size()-1);
        }
        stream.write("S4DAGv1", 8);
        write_little(stream, entries.size(), 4);
        write_little(stream, edges.size(), 4);
        for (auto [descriptor, span] : entries) {
            write_little(stream, descriptor, 8);
            write_little(stream, span, 4);
        }
        for (Count edge : edges) write_little(stream, edge, 5);
        if (!stream) throw std::runtime_error("certificate write failed");
        std::cerr << entries.size() << " rows, " << edges.size() << " edges\n";
    }
};
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: emit_certificate OUTPUT.bin\n";
        return 2;
    }
    std::ofstream output(argv[1], std::ios::binary);
    Certificate().write(output);
}
