#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
using U = uint64_t;
const U P = 2305843009213693951ULL;
U mul(U a, U b) { return (unsigned __int128)a * b % P; }
U add(U a, U b) {
  a += b;
  return a >= P ? a - P : a;
}
U sub(U a, U b) { return a >= b ? a - b : a + P - b; }
struct Index {
  std::vector<U> keys;
  std::vector<int> ids;
  int mask;
  Index(int n) {
    int z = 1;
    while (z < 4 * n)
      z *= 2;
    keys.resize(z);
    ids.assign(z, -1);
    mask = z - 1;
  }
  int start(U u) {
    u ^= u >> 30;
    u *= 0xbf58476d1ce4e5b9ULL;
    u ^= u >> 27;
    u *= 0x94d049bb133111ebULL;
    return (u ^ (u >> 31)) & mask;
  }
  void insert(U u, int i) {
    int j = start(u);
    while (ids[j] >= 0 && keys[j] != u)
      j = (j + 1) & mask;
    if (ids[j] < 0) {
      ids[j] = i;
      keys[j] = u;
    }
  }
  int get(U u) {
    int j = start(u);
    while (ids[j] >= 0 && keys[j] != u)
      j = (j + 1) & mask;
    return ids[j];
  }
};
int main(int argc, char **argv) {
  int last = argc > 1 ? atoi(argv[1]) : 2001;
  std::vector<U> inv(last + 3);
  inv[1] = 1;
  for (int i = 2; i <= last + 2; i++)
    inv[i] = P - mul(P / i, inv[P % i]);
  U count = 0;
  for (int n = 155; n <= last; n += 2) {
    int m = (n - 1) / 2;
    std::vector<U> c(m + 1, 1);
    for (int j = 1; j <= m; j++)
      c[j] = mul(mul(c[j - 1], n - j + 1), inv[j]);
    for (int mode = 0; mode < 3; mode++) {
      std::vector<U> w(m + 1);
      U tot = 0;
      for (int j = 0; j <= m; j++) {
        int sign = mode == 0 ? (j % 2) : ((j + (mode == 2)) % 4 >= 2);
        w[j] = sign ? sub(0, c[j]) : c[j];
        tot = add(tot, w[j]);
      }
      U target = mul(tot, (P + 1) / 2);
      Index idx(m + 1);
      for (int j = m; j >= 0; j--) {
        int h = idx.get(sub(target, w[j]));
        if (w[j] == target || h >= 0)
          std::printf("match %d %d %d %d -1\n", n, mode, j, w[j] == target ? -1 : h);
        for (int i = 0; i < j; i++) {
          int k = idx.get(sub(sub(target, w[j]), w[i]));
          if (k >= 0) {
            std::printf("match %d %d %d %d %d\n", n, mode, i, j, k);
          }
          count++;
        }
        idx.insert(w[j], j);
      }
    }
  }
  std::printf("finished through n=%d row-mode-pairs=%llu\n", last, (unsigned long long)count);
}
