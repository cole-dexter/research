// Verify a supplied P,Q by direct convolution and the polynomial Euclidean algorithm.
// The first sequence entry a(0) is skipped: the Hankel matrix starts at a(1).
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Poly = std::vector<int>;
constexpr int prime = 65521;

int inverse(int value) {
    int result = 1;
    for (int exp = prime - 2; exp; exp /= 2) {
        if (exp % 2) result = std::int64_t(result) * value % prime;
        value = std::int64_t(value) * value % prime;
    }
    return result;
}

Poly readResidues(std::istream& in) {
    Poly values;
    int x;
    while (in >> x) {
        if (x < 0 || x >= prime) throw std::runtime_error("noncanonical residue");
        values.push_back(x);
    }
    if (!in.eof()) throw std::runtime_error("invalid residue");
    return values;
}

Poly readPolynomial(std::istream& in) {
    std::string line;
    if (!std::getline(in, line)) throw std::runtime_error("missing polynomial");
    std::istringstream row(line);
    Poly poly = readResidues(row);
    if (poly.empty() || poly.back() == 0) throw std::runtime_error("empty or untrimmed polynomial");
    return poly;
}

int main(int argc, char** argv) {
    if (argc != 4) throw std::runtime_error("usage: check_fraction terms certificate degree");
    std::ifstream table(argv[1]), certificate(argv[2]);
    const int d = std::stoi(argv[3]);
    if (d < 1 || d > 25000) throw std::runtime_error("unsupported degree");
    Poly p = readPolynomial(certificate), q = readPolynomial(certificate);
    if (int(q.size()) != d + 1 || q.front() != 1 || int(p.size()) > d)
        throw std::runtime_error("incorrect degrees or normalization");
    const Poly terms = readResidues(table);
    if (int(terms.size()) < 2*d + 1 || terms[0] != 1)
        throw std::runtime_error("incorrect sequence length or initial value");

    for (int n = 0; n < 2*d; ++n) {
        std::int64_t sum = 0;
        for (int j = 0; j <= std::min(n, d); ++j)
            sum += std::int64_t(q[j]) * terms[1+n-j];
        if (sum % prime != (n < int(p.size()) ? p[n] : 0))
            throw std::runtime_error("incorrect product coefficient");
    }

    while (!p.empty()) {
        const int leadInverse = inverse(p.back());
        while (q.size() >= p.size()) {
            const int offset = q.size() - p.size();
            const int factor = std::int64_t(leadInverse) * q.back() % prime;
            for (int j = 0; j < int(p.size()); ++j)
                q[offset+j] = (q[offset+j] + std::int64_t(prime-factor)*p[j]) % prime;
            while (!q.empty() && q.back() == 0) q.pop_back();
        }
        q.swap(p);
    }
    if (q.size() != 1) throw std::runtime_error("nonconstant gcd");
    std::cout << "verified degree " << d << ", final Euclidean remainder " << q[0] << '\n';
}
