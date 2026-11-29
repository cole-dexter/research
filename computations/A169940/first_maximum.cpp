// Exact upper-diagonal counts by the first center attaining the desired maximum.
// Co-authors and owners: Cole Dexter (@cole-dexter) and GPT 6.2 Astra.
#include <algorithm>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

constexpr int capacity = 192;
using Mask = std::bitset<capacity>;

struct Holes {
    Mask sites, reflected;
    Holes operator|(const Holes& b) const {
        return {sites | b.sites, reflected | b.reflected};
    }
};

class Counter {
    int n, d;
    std::vector<Mask> windows;
    std::uint64_t total = 0;

    Holes single(int i) const { return {Mask().set(i), Mask().set(n-i)}; }

    // Keep each support only at the leftmost center where it achieves exact deficit d.
    bool first_maximum(const Holes& holes, int witness) const {
        for (int h = -d; h <= d; ++h) {
            if (h == witness) continue;
            Mask reflection = h < 0 ? holes.reflected >> -h : holes.reflected << h;
            int loss = std::abs(h) + int(((holes.sites | reflection) & windows[h+d]).count());
            if (loss < d || (loss == d && h < witness)) return false;
        }
        return true;
    }

    void visit_center(int h) {
        int center = n+h;
        std::vector<Holes> outside{Holes{}};
        for (int i=1; i<n; ++i) {
            if (windows[h+d].test(i)) continue;
            const int old_size = static_cast<int>(outside.size());
            for (int j=0; j<old_size; ++j) outside.push_back(outside[j] | single(i));
        }
        std::vector<std::vector<Holes>> pairs;
        for (int i=std::max(0,h); 2*i<center; ++i) {
            int j = center-i;
            std::vector<Holes> choices;
            if (0<i && i<n) choices.push_back(single(i));
            if (0<j && j<n) choices.push_back(single(j));
            if (choices.size()==2) choices.push_back(choices[0] | choices[1]);
            if (!choices.empty()) pairs.push_back(std::move(choices));
        }
        auto choose = [&](auto&& self, int start, int needed, const Holes& holes) -> void {
            if (needed==0) {
                for (const Holes& extras : outside) total += first_maximum(holes | extras,h);
                return;
            }
            for (int i=start; i+needed<=static_cast<int>(pairs.size()); ++i)
                for (const Holes& pattern : pairs[i]) self(self,i+1,needed-1,holes | pattern);
        };
        // Removing a midpoint costs one. Removing either or both members of a pair costs two.
        int available = d-std::abs(h);
        if (available%2==0) choose(choose,0,available/2,Holes{});
        else if (center%2==0 && 0<center/2 && center/2<n)
            choose(choose,0,available/2,single(center/2));
    }

public:
    Counter(int degree,int deficit) : n(degree),d(deficit) {
        if (n<1 || n>=capacity || d<0 || d>=n || d>10)
            throw std::invalid_argument("require 1 <= n < 192, 0 <= d < n, d <= 10");
        for (int h=-d; h<=d; ++h) {
            Mask w;
            for (int i=std::max(0,h); i<=std::min(n,n+h); ++i) w.set(i);
            windows.push_back(w);
        }
    }
    std::uint64_t count() {
        for (int h=-d; h<=d; ++h) visit_center(h);
        return total;
    }
};

int main(int argc,char** argv) {
    if (argc!=4) { std::cerr << "usage: first_maximum deficit first_degree last_degree\n"; return 2; }
    int d=std::stoi(argv[1]), first=std::stoi(argv[2]), last=std::stoi(argv[3]);
    for (int n=first; n<=last; ++n)
        std::cout << d << ' ' << n/2 << ' ' << n%2 << ' ' << Counter(n,d).count() << '\n';
}
