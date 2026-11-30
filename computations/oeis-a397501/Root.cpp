#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using U = uint64_t;
const U P = (1ULL << 31) - 1;
U mod(U v) {
  U x = (v >> 31) + (v & P);
  return x >= P ? x - P : x;
}
struct Pattern {
  int w;
  double r, c;
  std::vector<int> d;
};
bool isroot(const Pattern &p, U n, U j) {
  U den[20];
  den[p.w] = 1;
  for (int t = p.w; t; t--)
    den[t - 1] = mod(den[t] * ((j + t) % P));
  U nom = 1, pos = 0, neg = 0;
  for (int t = 0; t <= p.w; t++) {
    U x = mod(nom * den[t]);
    if (p.d[t] == 1)
      pos += x;
    else if (p.d[t] == -1)
      neg += x;
    nom = mod(nom * ((n - j - t) % P));
  }
  return pos % P == neg % P;
}
int main(int ac, char **av) {
  std::ifstream f("roots.txt");
  std::vector<Pattern> v;
  int w;
  double r, c;
  std::string pat;
  while (f >> w >> r >> c >> pat) {
    std::vector<int> d;
    std::stringstream a(pat);
    std::string z;
    while (std::getline(a, z, ','))
      d.push_back(std::stoi(z));
    v.push_back({w, r, c, d});
  }
  U lo = std::strtoull(av[1], 0, 10), hi = std::strtoull(av[2], 0, 10);
  int mode = atoi(av[3]);
  uint64_t considered = 0, tests = 0, hits = 0;
  std::vector<U> ns;
  if (mode == 1) {
    U n;
    std::ifstream pf("oddpell.txt");
    while (pf >> n)
      if (n >= lo && n <= hi)
        ns.push_back(n);
  } else
    for (U k = lo; k <= hi; k++)
      ns.push_back(4 * k * k - 3);
  for (auto &p : v) {
    double inv = 1 / (1 + p.r);
    for (auto n : ns) {
      double j = (double(n) - p.c) * inv;
      auto i = (long long)(j + 0.5);
      if (i < 1 || U(i + p.w) > n / 2)
        continue;
      double err = 10 * (1 + std::abs(p.c) + p.w) * (1 + std::abs(p.c) + p.w) / double(i) +
                   2e-15 * double(n);
      if (std::abs(i - j) > err)
        continue;
      considered++;
      int rad = err > 1.0 ? 2 : 1;
      for (int off = -rad; off <= rad; off++) {
        long long h = i + off;
        if (h < 0 || U(h + p.w) > n / 2)
          continue;
        tests++;
        if (isroot(p, n, h)) {
          std::cout << n << " " << h;
          for (int x : p.d)
            std::cout << " " << x;
          std::cout << std::endl;
          hits++;
        }
      }
    }
  }
  std::cerr << v.size() << " patterns " << ns.size() << " rows " << considered << " candidates "
            << tests << " tests " << hits << " modular hits\n";
}
