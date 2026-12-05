// Exact erosion test on P=conv((0,0),(k,h),(w,u)), Q=conv((0,0),(1,0),(2,t)).
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>

using Integer = long long;

Integer floor_ratio(Integer num, Integer den) {
    return num / den - (num % den < 0);
}

struct Row { Integer low, high; };

Integer shift_count(Integer w, Integer k, Integer h, Integer u, Integer t) {
    std::array<Row, 11> rows{};
    for (Integer x = 0; x <= w; ++x) {
        Integer first = u * x, first_den = w;
        Integer second = x <= k ? h * x : h * (w-k) + (x-k) * (u-h);
        Integer second_den = x <= k ? k : w-k;
        if (first * second_den > second * first_den) {
            std::swap(first, second);
            std::swap(first_den, second_den);
        }
        rows[x] = {-floor_ratio(-first, first_den), floor_ratio(second, second_den)};
    }
    Integer count = 0;
    for (Integer x = 0; x <= w-2; ++x) {
        const Integer low = std::max({rows[x].low, rows[x+1].low, rows[x+2].low - t});
        const Integer high = std::min({rows[x].high, rows[x+1].high, rows[x+2].high - t});
        count += std::max(0LL, high - low + 1);
    }
    return count;
}

int main() {
    Integer total = 0;
    for (Integer t : {11, 21, 31, 51, 101}) {
        bool doubled_triangle_attained = false;
        for (Integer w = 3; w <= 10; ++w) {
            for (Integer k = 1; k < w; ++k) {
                const Integer center = t * w / 2;
                for (Integer u = center - 2*t; u <= center + 2*t; ++u) {
                    const Integer offset = (u-center) * k / w;
                    for (Integer h = offset - 2*t; h <= offset + 2*t; ++h) {
                        const Integer area = std::abs(w*h - k*u);
                        if (area <= t) continue;
                        const Integer shifts = shift_count(w, k, h, u, t);
                        if (shifts == 0) continue;
                        const Integer boundary = std::gcd(w,u) + std::gcd(k,h) + std::gcd(w-k,u-h);
                        const Integer lhs = (area + boundary + t + 3)/2 - 1 - shifts;
                        if (lhs < 1 || (lhs-1)*(lhs-1) < area*t)
                            throw std::logic_error("surplus below one");
                        if (w == 4 && k == 2 && h == 0 && u == 2*t)
                            doubled_triangle_attained = (lhs-1)*(lhs-1) == area*t;
                        ++total;
                    }
                }
            }
        }
        if (!doubled_triangle_attained) throw std::logic_error("missing equality example");
        std::cout << "t=" << t << ", cumulative pairs=" << total << ", minimum surplus=1\n";
    }
    return total == 7777269 ? 0 : 1;
}
