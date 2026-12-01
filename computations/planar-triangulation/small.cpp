#include "completion.hpp"
vector<Shape> smallShapes(int width) {
    vector<Shape> v;
    int m = 1 << width;
    for (int i = 1; i < m; i++) {
        for (int j = 1; j < m; j++) {
            for (int k = 1; k < m; k++) {
                if (!((i | j | k) & 1)) {
                    continue;
                }
                Rows r{};
                r[0] = i;
                r[1] = j;
                r[2] = k;
                auto a = describe(r);
                int inner = popcount(a.inside[1] & r[1]);
                if (!inner || a.num_points <= 3) {
                    continue;
                }
                v.push_back(a);
            }
        }
    }
    return v;
}
int main() {
    constexpr int w = 4;
    auto s = smallShapes(w);
    cout << "shapes " << s.size() << endl;
    Census c;
    for (int i = 0; i < (int)s.size(); i++) {
        for (int j = i + 1; j < (int)s.size(); j++) {
            if (s[i].edge == s[j].edge && s[i].inside == s[j].inside) {
                continue;
            }
            check_completions(s[i], s[j], c);
        }
    }
    report(c);
    return 0;
}
