from sympy import symbols, expand, simplify
from cub import c_pe
q,j,A,k=symbols('q j A k')
# exponent 3: y = 2+2q^2+j q^3 ; check y*c(q^3) - 2 = q^3*(j c(q^3) + 2(q^2-q+1))
c3=q**3-q**2+1
y=2+2*q**2+j*q**3
print(expand(y*c3-2-q**3*(j*c3+2*(q**2-q+1))))
# Lambda = y - z - 2 with z = j c3 + 2(q^2-q+1)
print(expand(y-(j*c3+2*(q**2-q+1))-2-(q-1)*(2+j*(q+1))))
# exponent 5 residue: (2+2q-2q^3)*c(q^5) = 1*2 mod q^5
c5=q**5-q**4+q**2-q+1
e=expand((2+2*q-2*q**3)*c5-2)
print([e.coeff(q,i) for i in range(5)])
# delta(q^b) >= q^(b-1)-q^(b-3) for b>=3 ; and numeric check of Z>=1 consequence bounds
for qq in [5,11,17,23,29,41]:
    for b in range(3,30):
        d=qq**b-c_pe(qq,b)
        assert d>=qq**(b-1)-qq**(b-3),(qq,b)
print("delta bound ok")
# check (p-1)(p+3) <= q^2-1 for q>=p+6
print(all((p-1)*(p+3)<=(p+6)**2-1 for p in range(5,10000)))
# b=3 final inequality: q^3+2q^2+2 >= q^3(q^2+1)/(q^2-1)
print(all((qq**3+2*qq**2+2)*(qq*qq-1)>=qq**3*(qq*qq+1) for qq in range(5,100000)))
# b=5: 4q^5 > q^5 (q^2+1)/(q^4-q^2+q-1)
print(all(4*(qq**4-qq**2+qq-1)>(qq*qq+1) for qq in range(5,1000)))
# b>=6: q^3(q^2-1) > (q^2+1)^2
print(all(qq**3*(qq*qq-1)>(qq*qq+1)**2 for qq in range(5,1000)))
