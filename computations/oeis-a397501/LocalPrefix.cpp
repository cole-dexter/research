#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U = uint64_t;
using I = unsigned;
constexpr U P = (1ULL << 61) - 1;
U mod(__uint128_t v) {
  U x = (v >> 61) + (U(v) & P);
  return x >= P ? x - P : x;
}
U add(U a, U b) {
  U x = a + b;
  return x >= P ? x - P : x;
}
U sub(U a, U b) { return a >= b ? a - b : a + P - b; }
void build(const std::vector<U> &v, int i, int w, U *ar) {
  ar[0] = 0;
  int z = 1;
  for (int j = 0; j < w; j++) {
    U x = v[i + j];
    for (int t = 0; t < z; t++) {
      ar[z + t] = add(ar[t], x);
      ar[2 * z + t] = sub(ar[t], x);
    }
    z *= 3;
  }
}
int main(int ac, char **av) {
  int lo = atoi(av[1]), hi = atoi(av[2]), a = atoi(av[3]), b = atoi(av[4]), reg = atoi(av[5]);
  int ca = 1, cb = 1;
  for (int j = 0; j < a; j++)
    ca *= 3;
  for (int j = 0; j < b; j++)
    cb *= 3;
  int mask = 1;
  while (mask < 2 * ca)
    mask *= 2;
  mask--;
  std::vector<U> left(ca), right(cb), key(mask + 1);
  std::vector<I> stamps(mask + 1), ids(mask + 1);
  unsigned stamp = 0;
  for (int k = lo; k <= hi; k++) {
    int n = 4 * k * k - 3, m = n / 2, s = 2 * k * k - k;
    std::vector<U> v(m + a + b + 1), inv(m + 1);
    v[0] = 1;
    inv[1] = 1;
    for (int i = 1; i <= m; i++) {
      if (i > 1)
        inv[i] = P - mod(__uint128_t(P / i) * inv[P % i]);
      v[i] = mod(__uint128_t(mod(__uint128_t(v[i - 1]) * (n + 1 - i))) * inv[i]);
    }
    for (int x = m + 1; x < int(v.size()); x++)
      v[x] = ((U(x) + 0x44f988123ccULL) * 0x9e3779b97f4a7c15ULL) % P;
    std::vector<U> pre(m + 1);
    pre[0] = 1;
    for (int t = 1; t <= m; t++)
      pre[t] = sub(v[t], pre[t - 1]);
    int count = 0;
    for (int i = 0; i <= m; i++) {
      if (reg && i < m - 6 * k - 2 * (a + b))
        continue;
      stamp++;
      build(v, i + 1, a, left.data());
      build(v, i + a + 1, b, right.data());
      for (int j = 0; j < ca; j++) {
        U x = add(pre[i], left[j]);
        int p = ((x ^ (x >> 31)) * 0x9e3779b97f4a7c15ULL >> 27) & mask;
        while (stamps[p] == stamp)
          p = (p + 1) & mask;
        stamps[p] = stamp;
        key[p] = x;
        ids[p] = j;
      }
      for (int j = 0; j < cb; j++) {
        U x = sub(0, right[j]);
        int p = ((x ^ (x >> 31)) * 0x9e3779b97f4a7c15ULL >> 27) & mask;
        while (stamps[p] == stamp) {
          if (key[p] == x) {
            std::vector<int> digits{1};
            int u = ids[p], t = j;
            for (int f = 0; f < a; f++) {
              int z = u % 3;
              digits.push_back(z == 2 ? -1 : z);
              u /= 3;
            }
            for (int f = 0; f < b; f++) {
              int z = t % 3;
              digits.push_back(z == 2 ? -1 : z);
              t /= 3;
            }
            while (digits.back() == 0)
              digits.pop_back();
            if (i + int(digits.size()) <= m + 1 &&
                !(i == s - 3 && i == 0 && digits == std::vector<int>{1, -1, -1, 1})) {
              std::cout << "candidate " << n << " " << i;
              for (auto z : digits)
                std::cout << " " << z;
              std::cout << std::endl;
              count++;
            }
          }
          p = (p + 1) & mask;
        }
      }
    }
    std::cerr << k << " n=" << n << " other=" << count << std::endl;
  }
}
