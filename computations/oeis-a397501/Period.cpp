#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U = uint64_t;
constexpr U P = (1ULL << 61) - 1;
U mod(__uint128_t v) {
  U x = (v >> 61) + (U(v) & P);
  return x >= P ? x - P : x;
}
U add(U x, U y) { return x + y >= P ? x + y - P : x + y; }
U sub(U x, U y) { return x >= y ? x - y : x + P - y; }
int main(int ac, char **av) {
  int lo = atoi(av[1]), hi = atoi(av[2]), maxd = atoi(av[3]), range = atoi(av[4]);
  for (int k = lo; k <= hi; k++) {
    int n = 4 * k * k - 3, m = n / 2, s = 2 * k * k - k;
    std::vector<U> v(m + 3), iv(m + 1);
    v[0] = 1;
    iv[1] = 1;
    for (int i = 1; i <= m; i++) {
      if (i > 1)
        iv[i] = P - mod(__uint128_t(P / i) * iv[P % i]);
      v[i] = mod(__uint128_t(mod(__uint128_t(v[i - 1]) * (n + 1 - i))) * iv[i]);
    }
    int cap = 1;
    while (cap < 24 * (m + 3))
      cap *= 2;
    std::vector<int> stamp(cap), ix(cap), ex(cap);
    std::vector<U> vals(cap);
    int time = 0;
    auto flags = [&](int p, int i, int r, int off, int j, int t, int d,
                     const std::vector<int> &pat) {
      if (j >= i - 3)
        return false;
      std::vector<int> a(i - j + 7, 0);
      const int base = j - 2;
      for (int z = j + 1; z <= i; z++)
        a[z - base] = pat[z % d];
      if (r)
        a[i + off - base] += r;
      if (t) {
        int oldpos = abs(p) - 1;
        a[j + oldpos / 2 - 1 - base] -= t;
      }
      bool plus = 1, minus = 1, diff = 0, eq = 1, opp = 1;
      for (int z = std::max(0, base); z <= std::min(i + 3, m); z++) {
        int x = a[z - base], y = (z == s - 3 || z == s) ? 1 : (z == s - 2 || z == s - 1) ? -1 : 0;
        if (abs(x) > 1)
          return false;
        if (x * y == 1)
          minus = 0;
        if (x * y == -1)
          plus = 0;
        diff |= x != 0;
        eq &= (x == y);
        opp &= (x == -y);
      }
      if (s - 3 < base || s > i + 3)
        eq = opp = 0;
      return (plus || minus) && diff && !eq && !opp;
    };
    for (int d = 2; d <= maxd; d++) {
      int nn = 1;
      for (int t = 0; t < d; t++)
        nn *= 3;
      for (int patcode = 1; patcode < nn; patcode++) {
        std::vector<int> p(d);
        int vcode = patcode, sm = 0, first = 0;
        for (int j = 0; j < d; j++) {
          int v = vcode % 3;
          vcode /= 3;
          p[j] = v == 2 ? -1 : v;
          sm += p[j];
          if (!first)
            first = p[j];
        }
        if (first != 1 || sm != 0)
          continue;
        time++;
        U pref = 0;
        for (int i = -1; i <= m; i++) {
          if (i >= 0) {
            if (p[i % d] > 0)
              pref = add(pref, v[i]);
            if (p[i % d] < 0)
              pref = sub(pref, v[i]);
          }
          for (int j = -1; j <= range; j++)
            for (int sg = (j == -1 ? 0 : -1); sg <= (j == -1 ? 0 : 1); sg += 2) {
              int off = j - 1, r = (j == -1 ? 0 : sg), idx = i + off;
              if (r && (idx < 0 || idx > m))
                continue;
              U x = r > 0 ? add(pref, v[idx]) : r < 0 ? sub(pref, v[idx]) : pref;
              int h = ((x ^ (x >> 30)) * 0x9e3779b97f4a7c15ULL >> 24) & (cap - 1);
              while (stamp[h] == time && vals[h] != x)
                h = (h + 1) & (cap - 1);
              int code = r == 0 ? 0 : 1 + 2 * j + (r == 1 ? 0 : 1);
              if (stamp[h] != time) {
                stamp[h] = time;
                vals[h] = x;
                ix[h] = i;
                ex[h] = code;
              } else if (ix[h] < i - 4) {
                if (flags(ex[h], i, r, off, ix[h], ex[h] == 0 ? 0 : (ex[h] % 2 ? 1 : -1), d, p)) {
                  std::cout << "hit " << n << " " << d << " " << patcode << " " << ix[h] << " "
                            << ex[h] << " " << i << " " << code << std::endl;
                }
              }
            }
        }
      }
    }
    std::cerr << "done " << k << " " << n << std::endl;
  }
}
