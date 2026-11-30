import pickle, math
from fractions import Fraction as Fr
cf = pickle.load(open('closed_form.pkl','rb'))
Tex = pickle.load(open('T_exact_26_7.pkl','rb'))
mods = {268435399: pickle.load(open('T_modp_64_7_268435399.pkl','rb')),
        268435367: pickle.load(open('T_modp_64_7_268435367.pkl','rb'))}
def col(k, n):
    # n! [x^n] A_k from exp-poly; A_k = sum_a e^{ax} p_a(x)
    s = Fr(0)
    for a, coeffs in cf[k].items():
        coeffs = [Fr(c) for c in coeffs]; d = len(coeffs)-1
        for i, c in enumerate(coeffs):
            m = d - i
            if n >= m:
                s += c * Fr(math.factorial(n), math.factorial(n-m)) * (Fr(a)**(n-m) if not (a==0 and n==m) else 1)
    return s
ok_ex = all(col(k,n) == Fr(Tex[n][k]) for k in range(7) for n in range(27))
print('closed form == exact iteration, k<=6, n<=26:', ok_ex)
for p, T in mods.items():
    okp = all((col(k,n).numerator * pow(col(k,n).denominator, -1, p)) % p == T[n][k] % p for k in range(7) for n in range(65))
    print(f'closed form == mod-{p} iteration, k<=6, n<=64:', okp)
