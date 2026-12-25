// Cole Dexter (@cole-dexter) and GPT-6 via Codex
// Compile with c++ -O3 -std=c++17 A392406.cpp -o census && ./census
// Exact finite checks for the upper bound in the accompanying proof.
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>

using Word = std::array<int, 80>;
using Count = std::uint64_t;
Count tested[3] = {};
int max_slack[3] = {-1000,-1000,-1000};
int early[19] = {};

void require(bool ok) {
    if (!ok) {
        std::cerr << "A check failed\n";
        std::exit(1);
    }
}

// The input word occupies entries [0,k). The next run encoding can
// overwrite already consumed slots. A length-preserving step leaves all ones.
int height(const Word &w, int k) {
    int h = 0, a[80];
    std::copy_n(w.begin(), k, a);
    while (k > 1) {
        int m = 0;
        for (int i = 0; i < k;) {
            int j = i + 1;
            while (j < k && a[j] == a[i]) ++j;
            a[m++] = j - i;
            i = j;
        }
        k = m;
        ++h;
    }
    return h;
}

// A word of completed run lengths. Count the first symbol of the final
// constant run plus all the finite runs still to be appended.
int tail(Word w, int k) {
    int h = height(w,k), cost = 1;
    for (;;) {
        require(k < int(w.size()));
        w[k] = 1;
        int h1 = height(w,k+1);
        if (h1 == h) {
            w[k] = w[k-1] == 1 ? 2 : w[k-1];
            h1 = height(w,k+1);
            if (h1 == h) return cost;
        }
        cost += w[k++];
        h = h1;
    }
}

void check(int kind, int n, int cost) {
    ++tested[kind];
    if (n < 19) early[n] = std::max(early[n],cost);
    else {
        max_slack[kind] = std::max(max_slack[kind],cost - (3*n - 18));
        require(cost <= 3*n - 18);
    }
}

void process(Word &w, int k, int r) {
    // A. The final seed symbol differs from the next symbol.
    for (int q=1; q+3*r < 67; ++q) {
        if (r+q < 2) continue;
        w[k] = q;
        check(0,r+q,tail(w,k+1));
    }
    // B. It agrees, with two final runs of the same length q.
    for (int q=1; 4*q+3*r < 70; ++q) {
        w[k] = q;
        w[k+1] = q;
        int h = height(w,k+2);
        w[k+1] = q+1;
        check(1,r+2*q,height(w,k+2) == h ? 0 : 1 + tail(w,k+2));
    }
    // C. It agrees, with preceding length p larger than the final length q.
    for (int q=1; q+1+3*r+4*q < 67; ++q) {
        for (int p=q+1; p+3*r+4*q < 67; ++p) {
            w[k] = p;
            w[k+1] = q;
            int h = height(w,k+2);
            w[k+1] = p;
            check(2,r+p+q,height(w,k+2) == h ? 0 : p-q + tail(w,k+2));
        }
    }
}

void enumerate(Word &w, int k, int r) {
    process(w,k,r);
    for (int i=1; i+r<=21; ++i) {
        w[k] = i;
        enumerate(w,k+1,i+r);
    }
}

// In the branch with two more p-runs after reaching p, the prefix
// preceding the two p entries must have weight at least five for p>=5.
int ruled_out[4] = {};
void small(Word &w, int k, int r) {
    w[k] = w[k+1] = w[k+2] = w[k+3] = 5;
    bool excluded = false;
    for (int j=2; j<=3; ++j) {
        int h = height(w,k+j);
        w[k+j] = 1;
        int h1 = height(w,k+j+1);
        w[k+j] = 5;
        if (h1 != h || height(w,k+j+1) == h) {
            ++ruled_out[2*(j-2)+(h1 == h)];
            excluded = true;
            break;
        }
    }
    require(excluded);
    for (int i=1; i+r<=4; ++i) {
        w[k] = i;
        small(w,k+1,r+i);
    }
}

int main() {
    Word w{};
    small(w,0,0);
    std::cout << "Small-prefix exclusions";
    for (int d : ruled_out) std::cout << ' ' << d;
    std::cout << '\n';
    enumerate(w,0,0);
    for (int i=0; i<3; ++i)
        std::cout << char('A'+i) << "  checked " << tested[i]
                  << "  max difference for n >= 19  " << max_slack[i] << '\n';
    std::cout << "Maxima for 2 through 18";
    for (int i=2; i<=18; ++i) std::cout << ' ' << early[i];
    std::cout << '\n';
}
