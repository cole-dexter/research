#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using std::vector;
using U = uint64_t;
constexpr U P = (1ULL << 61) - 1;
U mod(__uint128_t v) {
  U x = (v >> 61) + (U(v) & P);
  return x >= P ? x - P : x;
}
struct T {
  U sum;
  int a, b;
};
bool cmp(const T &a, const T &b) { return a.sum < b.sum; }
int main(int argc, char **argv) {
  int lo = std::atoi(argv[1]), hi = std::atoi(argv[2]);
  for (int k = lo; k <= hi; k++) {
    int n = 4 * k * k - 3, m = n / 2, s = 2 * k * k - k;
    vector<U> inv(m + 1), v(m + 1);
    v[0] = 1;
    inv[1] = 1;
    for (int i = 1; i <= m; i++) {
      if (i > 1)
        inv[i] = P - mod(__uint128_t(P / i) * inv[P % i]);
      v[i] = mod(__uint128_t(mod(__uint128_t(v[i - 1]) * (n + 1 - i))) * inv[i]);
    }
    vector<T> tab;
    tab.reserve((m + 1ULL) * (m + 2) / 2 + 1);
    tab.push_back({0, -1, -1});
    for (int i = 0; i <= m; i++) {
      tab.push_back({v[i], i, -1});
      for (int j = 0; j < i; j++) {
        U x = v[i] + v[j];
        tab.push_back({x >= P ? x - P : x, j, i});
      }
    }
    std::sort(tab.begin(), tab.end(), cmp);
    int count = 0;
    for (size_t i = 1; i < tab.size(); i++)
      if (tab[i - 1].sum == tab[i].sum) {
        const T &a = tab[i - 1], &b = tab[i];
        if (a.a == s - 3 && a.b == s && b.a == s - 2 && b.b == s - 1)
          continue;
        if (b.a == s - 3 && b.b == s && a.a == s - 2 && a.b == s - 1)
          continue;
        std::cout << "candidate " << k << " " << n << " " << a.a << " " << a.b << " " << b.a << " "
                  << b.b << std::endl;
        count++;
      }
    std::cerr << "k=" << k << " n=" << n << " sums=" << tab.size() << " other=" << count
              << std::endl;
  }
}
