#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>
using U = uint64_t;
constexpr U P = (1ULL << 61) - 1;
U mod(__uint128_t v) {
  U x = (v >> 61) + (U(v) & P);
  return x >= P ? x - P : x;
}
U add(U x, U y) { return x + y >= P ? x + y - P : x + y; }
struct V {
  U val;
  int type, pos;
};
struct Pair {
  U val;
  int i, j;
};
int main(int ac, char **av) {
  int a = atoi(av[1]), b = atoi(av[2]), mode = atoi(av[3]);
  for (int k = a; k <= b; k++) {
    int n = 4 * k * k - 3, m = n / 2, s = 2 * k * k - k;
    std::vector<U> v(m + 1), iv(m + 1);
    v[0] = iv[1] = 1;
    for (int i = 1; i <= m; i++) {
      if (i > 1)
        iv[i] = P - mod(__uint128_t(P / i) * iv[P % i]);
      v[i] = mod(__uint128_t(mod(__uint128_t(v[i - 1]) * (n + 1 - i))) * iv[i]);
    }
    std::vector<V> vs{{0, 0, -1}, {1, 0, 0}};
    U pre = 1;
    for (int i = 1; i <= m; i++) {
      pre = (v[i] >= pre ? v[i] - pre : v[i] + P - pre);
      vs.push_back({v[i], 0, i});
      vs.push_back({pre, 1, i});
    }
    auto validate = [&](const V &x, const V &y, const V &z, const V &w) {
      std::vector<int> rep(m + 1);
      auto accum = [&](const V &f, int sign) {
        for (int i = f.pos; i >= 0; i--) {
          rep[i] += sign;
          if (!f.type)
            break;
          sign = -sign;
        }
      };
      accum(x, 1);
      accum(y, 1);
      accum(z, -1);
      accum(w, -1);
      bool skip = true, pos = true, neg = true;
      for (int i = 0; i <= m; i++) {
        if (abs(rep[i]) > 1)
          return;
        if (rep[i])
          skip = false;
        int old = (i == s - 3 || i == s) ? 1 : (i == s - 2 || i == s - 1) ? -1 : 0;
        if (rep[i] * old > 0)
          neg = false;
        if (rep[i] * old < 0)
          pos = false;
      }
      if (skip || (!pos && !neg))
        return;
      bool eq = true, ne = true;
      for (int i = 0; i <= m; i++) {
        int old = (i == s - 3 || i == s) ? 1 : (i == s - 2 || i == s - 1) ? -1 : 0;
        eq &= rep[i] == old;
        ne &= (-rep[i] == old);
      }
      if (eq || ne)
        return;
      std::cout << "candidate " << n << " " << x.type << "," << x.pos << " " << y.type << ","
                << y.pos << " " << z.type << "," << z.pos << " " << w.type << "," << w.pos
                << std::endl;
    };
    if (mode == 4) {
      std::vector<Pair> sums;
      for (int i = 0; i < int(vs.size()); i++)
        for (int j = i + 1; j < int(vs.size()); j++)
          sums.push_back({add(vs[i].val, vs[j].val), i, j});
      std::sort(sums.begin(), sums.end(), [](auto x, auto y) { return x.val < y.val; });
      for (size_t q = 1; q < sums.size(); q++)
        for (size_t t = q; t > 0 && sums[t - 1].val == sums[q].val; t--)
          validate(vs[sums[t - 1].i], vs[sums[t - 1].j], vs[sums[q].i], vs[sums[q].j]);
    } else {
      size_t u = 1;
      while (u < 3 * vs.size())
        u *= 2;
      std::vector<int> hs(u, -1);
      for (int i = 0; i < int(vs.size()); i++) {
        auto x = vs[i].val;
        size_t g = ((x ^ (x >> 27)) * 0x9e3779b97f4a7c15ULL >> 23) & (u - 1);
        while (hs[g] >= 0)
          g = (g + 1) & (u - 1);
        hs[g] = i;
      }
      for (int i = 0; i < int(vs.size()); i++)
        for (int j = i + 1; j < int(vs.size()); j++) {
          auto x = add(vs[i].val, vs[j].val);
          size_t g = ((x ^ (x >> 27)) * 0x9e3779b97f4a7c15ULL >> 23) & (u - 1);
          while (hs[g] >= 0) {
            if (vs[hs[g]].val == x)
              validate(vs[i], vs[j], vs[hs[g]], vs[0]);
            g = (g + 1) & (u - 1);
          }
        }
    }
    std::cerr << "done " << k << " " << n << std::endl;
  }
}
