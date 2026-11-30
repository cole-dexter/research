#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = std::uint64_t;
constexpr Integer published_bound = 20'000'000'000'000'000;

Integer floor_sqrt(Integer n) {
    Integer lo = 0, hi = n + 1;
    while (hi - lo > 1) {
        const Integer mid = lo + (hi - lo) / 2;
        if (mid <= n / mid) lo = mid;
        else hi = mid;
    }
    return lo;
}

// Index i stores the least prime factor of 2*i+1, or zero if it is prime or 1.
std::vector<std::uint32_t> least_factors(Integer limit) {
    std::vector<std::uint32_t> factors(limit / 2 + 1);
    for (Integer p = 3; p <= limit / p; p += 2) {
        if (factors[p / 2] != 0) continue;
        for (Integer j = p * p; j <= limit; j += 2 * p) {
            if (factors[j / 2] == 0) factors[j / 2] = static_cast<std::uint32_t>(p);
        }
    }
    return factors;
}

Integer sigma_of_square(Integer s, const std::vector<std::uint32_t>& factors) {
    Integer sigma = 1;
    while (s > 1) {
        const Integer p = factors[s / 2] == 0 ? s : factors[s / 2];
        Integer geometric_sum = 1;
        do {
            s /= p;
            // Add two factors of p to the exponent in s squared.
            geometric_sum = (geometric_sum * p + 1) * p + 1;
        } while (s % p == 0);
        sigma *= geometric_sum;
    }
    return sigma;
}

bool prime(Integer n) {
    if (n < 2 || n % 2 == 0) return n == 2;
    for (Integer d = 3; d <= n / d; d += 2) {
        if (n % d == 0) return false;
    }
    return true;
}

Integer odd_part(Integer n) {
    return n >> std::countr_zero(n);
}

struct Census {
    Integer roots = 0;
    Integer extensions = 0;
    Integer witnesses = 0;

    void witness(Integer k, Integer sigma) {
        if (odd_part(1 + odd_part(sigma)) != k + 1)
            throw std::logic_error("candidate fails the defining equation");
        ++witnesses;
        std::cout << "witness " << k << ", sigma " << sigma << '\n';
    }
};

// In this case v2(sigma(h))=1. Write h=b*p^e, where b=s^2 is coprime
// to the odd prime p, and e is odd. Necessarily p=e=1 modulo 4.
void test_extension(Integer b, Integer x, Integer p, Integer pe, Integer L,
                    Integer max_pe, Census& census) {
    if (p % 4 != 1 || p < 5 || pe > max_pe || std::gcd(p, b) != 1) return;
    Integer rest = pe, e = 0, sigma_pe = 1;
    while (rest > 1 && rest % p == 0) {
        rest /= p;
        ++e;
        sigma_pe = sigma_pe * p + 1;
    }
    if (rest != 1 || e % 4 != 1 || !prime(p)) return;
    census.witness(x * b * pe, L * sigma_pe);
}

void sieve(Integer bound, Census& census) {
    const Integer max_root = floor_sqrt(bound / 2);
    const auto factors = least_factors(max_root);
    for (Integer s = 1; s <= max_root; s += 2) {
        ++census.roots;
        const Integer b = s * s;
        const Integer c = sigma_of_square(s, factors);
        if (c >= 4 * b) throw std::logic_error("unexpected abundancy ratio");

        // v2(sigma(h))=0 implies h=b. The only possible values of 2^w
        // are 2 and 4. Solve the equation for x=2^a and test x>=2.
        for (const Integer t : {2, 4}) {
            if (2 * c <= t * b) continue;
            const Integer numerator = c + t - 1;
            const Integer denominator = 2 * c - t * b;
            if (numerator % denominator != 0) continue;
            const Integer x = numerator / denominator;
            if (x >= 2 && std::has_single_bit(x) && x <= bound / b)
                census.witness(x * b, (2 * x - 1) * c);
        }

        // v2(sigma(h))=1 implies w=1 and p>=5. Enumerate only x=2^a
        // for which x*b*p^e could fit in the claimed range.
        for (Integer x = 2; x <= bound / (5 * b); x *= 2) {
            ++census.extensions;
            const Integer max_pe = bound / (x * b);
            const Integer L = (2 * x - 1) * c;
            const Integer Z = 4 * x * b;
            if (Z <= L) continue;
            const Integer D = Z - L;

            // e=1 gives D*p=L-2.
            if ((L - 2) % D == 0) {
                const Integer p = (L - 2) / D;
                test_extension(b, x, p, p, L, max_pe, census);
            }

            // For odd e>=3, L/D <= p < L/D+1. Once p is known,
            // (L-D*(p-1))*p^e = L+2*(p-1) determines the power p^e.
            const Integer p = (L + D - 1) / D;
            if (p < 5 || p % 4 != 1 || p > max_pe) continue;
            const Integer numerator = L + 2 * (p - 1);
            const Integer denominator = L - D * (p - 1);
            if (numerator % denominator != 0) continue;
            const Integer pe = numerator / denominator;
            if (pe / p / p >= p)
                test_extension(b, x, p, pe, L, max_pe, census);
        }
    }
}

int main(int argc, char** argv) {
    const Integer bound = argc == 1 ? published_bound : std::stoull(argv[1]);
    if (argc > 2 || bound == 0 || bound > published_bound) {
        std::cerr << "usage: search [upper-bound in 1..20000000000000000]\n";
        return EXIT_FAILURE;
    }
    Census census;
    sieve(bound, census);
    std::cout << "upper bound: " << bound << "\nodd square roots: " << census.roots
              << "\nprime-power extension cases: " << census.extensions
              << "\neven witnesses: " << census.witnesses << '\n';
    return census.witnesses == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
