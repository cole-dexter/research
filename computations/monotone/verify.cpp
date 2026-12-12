// Integer dynamic program. Coefficients and bin endpoints have scale S.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>

using namespace std;
using I = long long;
using L = __int128;
constexpr I S = 100000000;

I down(L a, L b) {
    assert(b > 0);
    L n = a / b - (a % b < 0);
    // Avoid overflow when evaluating very large positive lower bounds.
    assert(n >= -100*S && n <= 10000000000LL*S);
    return static_cast<I>(n);
}

int main() {
    I step;
    while (cin >> step) {
        assert(0 < step && step <= S);
        vector<I> p((S-1)/step + 1, 55*S/100);
        for (int j = 1; j <= 63; j++) {
            I old = step, d, a, b, c;
            cin >> step >> d >> a >> b >> c;
            assert(cin && old <= step && step <= S);
            assert(0 < d && d <= 5*S && 0 < c && c <= 5*S);
            assert(-5*S <= a && a <= 5*S && -5*S <= b && b <= 5*S);
            assert(*min_element(p.begin(), p.end()) + d > 0);
            vector<I> next((S-1)/step + 1, 5*S);
            for (I k = 0; k < (I)next.size(); k++) {
                I w = k * step, W = min(S, w+step);
                I fixed = -a + down(-max(b*w, b*W), S);
                for (I i = k; i < (I)p.size(); i++) {
                    I v = i * old, V = min(S, v+old);
                    I low = S-V, high = S-v, m = p[i]+d;
                    I u = 0, t = 0, minimum;
                    // Clamp d/m to the interval for (1-V)/(1-W).
                    if (m*low > d*(S-w)) {
                        u = low;
                        t = S-w;
                    } else if (m*high < d*(S-W)) {
                        u = high;
                        t = S-W;
                    }
                    if (t) {
                        minimum = down(L(p[i])*u*u + L(d)*(u-t)*(u-t), L(t)*t);
                    } else {
                        minimum = down(L(p[i])*d, m);
                    }
                    next[k] = min(next[k], minimum + c*v/S + fixed);
                }
            }
            p.swap(next);
        }
        for (I value : p) cout << value << ' ';
        cout << endl;
    }
}
