/*
 * Audit the OEIS A386609 (two-digit blocks) and A390112 (three-digit
 * blocks) b-files as retrieved on 2026-11-28. Requires a C11 compiler
 * and GMP. Exit codes are 0 for agreement, 1 for a mathematical
 * discrepancy, and 2 for bad input or an inconclusive zero entry.
 *
 * curl -fsSLO https://oeis.org/A386609/b386609.txt
 * curl -fsSLO https://oeis.org/A390112/b390112.txt
 * sha256sum b386609.txt b390112.txt
 * e8f614839c3dfcbca3f117a0266cf4031a772b20563247b310098e744ef58f14  b386609.txt
 * 315259c541a1763831b846dbe4507bafb21e1b40040c5021bafbca67ace8f7e8  b390112.txt
 *
 * cc -std=c11 -O2 -Wall -Wextra checks/oeis-a386609.c -lgmp -o audit
 * ./audit 2 b386609.txt
 * ./audit 3 b390112.txt
 */
#include <ctype.h>
#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* Read blocks right-to-left, assigning a positive sign to the units block. */
static unsigned long block_sum(unsigned long n, unsigned long exponent, int width)
{
    mpz_t power;
    mpz_init(power);
    mpz_ui_pow_ui(power, n, exponent);
    char *decimal = malloc(mpz_sizeinbase(power, 10) + 2);
    if (!decimal) {
        fputs("Out of memory\n", stderr);
        exit(2);
    }
    mpz_get_str(decimal, 10, power);
    mpz_clear(power);
    size_t end = strlen(decimal);
    long sum = 0;
    int sign = 1;
    while (end > 0) {
        size_t start = end > (size_t)width ? end - width : 0;
        int block = 0;
        for (size_t i = start; i < end; i++)
            block = 10 * block + decimal[i] - '0';
        sum += sign * block;
        sign = -sign;
        end = start;
    }
    free(decimal);
    return (unsigned long)labs(sum);
}

static int is_power_of_ten(unsigned long n)
{
    if (n == 0)
        return 0;
    while (n % 10 == 0)
        n /= 10;
    return n == 1;
}

int main(int argc, char **argv)
{
    if (argc != 3 || (strcmp(argv[1], "2") && strcmp(argv[1], "3"))) {
        fputs("Usage: audit 2|3 b-file.txt\n", stderr);
        return 2;
    }
    const int width = argv[1][0] - '0';
    const unsigned long base = width == 2 ? 100 : 1000;
    const unsigned long mod = base + 1;
    FILE *in = fopen(argv[2], "r");
    if (!in) {
        perror(argv[2]);
        return 2;
    }

    char line[512];
    unsigned long rows = 0, positive = 0, zeros = 0, discrepancies = 0;
    unsigned long checked = 0;
    while (fgets(line, sizeof line, in)) {
        char *p = line;
        while (isspace((unsigned char)*p))
            p++;
        if (!*p || *p == '#')
            continue;
        unsigned long n, listed;
        char extra;
        if (sscanf(p, "%lu %lu %c", &n, &listed, &extra) != 2 ||
            n != rows || n > 1000) {
            fprintf(stderr, "Malformed or unexpected row beginning at %lu\n", rows);
            return 2;
        }
        rows++;
        /* For n=10^j >= 10^width all positive powers have one nonzero
         * base-10^width digit, at most 10^(width-1) < n. */
        if (n >= base && is_power_of_ten(n)) {
            if (listed == 0) {
                zeros++;
            } else {
                printf("n=%lu lists %lu; its block sum is %lu; correct entry 0\n",
                       n, listed, block_sum(n, listed, width));
                discrepancies++;
            }
            continue;
        }
        if (listed == 0 || listed < 2) {
            fprintf(stderr, "Uncertified entry at n=%lu\n", n);
            return 2;
        }
        /* For exponent e, n^e is congruent to its SIGNED alternating
         * sum because base is -1 mod (base+1). Test both signs. */
        const unsigned long target = n % mod;
        unsigned long residue = target;
        unsigned long first = 0;
        for (unsigned long e = 2; e <= listed; e++) {
            residue = residue * target % mod;
            if (residue != target && residue != (mod - target) % mod)
                continue;
            checked++;
            if (block_sum(n, e, width) == n) {
                first = e;
                break;
            }
        }
        if (first == listed) {
            positive++;
        } else {
            if (first)
                printf("n=%lu lists %lu; actual first exponent %lu\n", n, listed, first);
            else
                printf("n=%lu lists %lu; no matching exponent through %lu\n", n, listed, listed);
            discrepancies++;
        }
    }
    if (ferror(in) || rows != 1001) {
        fputs("Unreadable or incomplete table\n", stderr);
        return 2;
    }
    fclose(in);
    printf("%lu rows; %lu verified minima; %lu correct zero entries; "
           "%lu discrepancies; %lu exact power tests after congruence filter\n",
           rows, positive, zeros, discrepancies, checked);
    return discrepancies != 0;
}
