#include <algorithm>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

// Independent direct modular elimination on H_1[i,j] = a(1+i+j).
constexpr int prime = 65521;
int mul(int a, int b) { return static_cast<unsigned>(a)*static_cast<unsigned>(b) % prime; }
int inv(int x) {
    int result = 1;
    for (int e = prime-2; e; e >>= 1) {
        if (e & 1) result = mul(result,x);
        x = mul(x,x);
    }
    return result;
}
int main(int argc, char **argv) {
    if (argc != 3) throw std::invalid_argument("hankel terms dimension");
    std::ifstream in(argv[1]);
    const int d = std::stoi(argv[2]);
    std::vector<int> seq(2*d);
    for (auto &x : seq) if (!(in >> x)) throw std::runtime_error("missing term");
    std::vector<std::vector<int>> rows(d);
    for (int i=0;i<d;i++) rows[i].assign(seq.begin()+1+i,seq.begin()+1+i+d);
    int det = 1;
    for (int i=0;i<d;i++) {
        int pivot=i;
        while (pivot<d && rows[pivot][i]==0) ++pivot;
        if (pivot==d) {det=0; break;}
        if (pivot!=i) {std::swap(rows[i],rows[pivot]); det=prime-det;}
        det=mul(det,rows[i][i]);
        int inverse=inv(rows[i][i]);
        for (int j=i+1;j<d;j++) {
            int factor=mul(prime-rows[j][i],inverse);
            if (!factor) continue;
            for (int c=i+1;c<d;c++)
                rows[j][c]=(static_cast<unsigned>(rows[j][c])+static_cast<unsigned>(factor)*rows[i][c])%prime;
        }
    }
    std::cout << "Hankel dimension " << d << " determinant mod " << prime << " = " << det << '\n';
}
