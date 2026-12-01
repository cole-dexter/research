#include "geometry.hpp"
int main() {
    Rows a{}, b{};
    while (cin >> a[0]) {
        for (int i = 1; i < 12; i++) {
            cin >> a[i];
        }
        for (int i = 0; i < 12; i++) {
            cin >> b[i];
        }
        auto A = describe(a), B = describe(b);
        Rows sum = sumset(A, B);
        auto C = describe(sum);
        cout << A.triangles << ' ' << B.triangles << ' ' << C.triangles;
        for (Bits r : A.inside) {
            cout << ' ' << r;
        }
        for (Bits r : A.edge) {
            cout << ' ' << r;
        }
        Rows ar{};
        for (auto p : possible_additions(A, B, sum)) {
            insert(ar, p);
        }
        for (auto r : ar) {
            cout << ' ' << r;
        }
        cout << '\n';
    }
}
