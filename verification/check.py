"""Finite exact regressions for the stated repeated-digit valuation formula."""
from fractions import Fraction
from math import isqrt

def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))

def vp_nonzero(a, p):
    assert a
    ans = 0
    while a % p == 0:
        ans += 1
        a //= p
    return ans

def gain(p, n):
    # Coefficient recurrence:
    # B_{j+1}/B_j = (42j+6)(42j+20)/(42(42j+47)(j+1)).
    def hits(modulus, root):
        q, r = divmod(n, modulus)
        return q + (root < r)
    m, ans, levels = p, 0, []
    while m <= 42*n+47:
        inv = pow(42,-1,m)
        a,b,c = [hits(m,(-offset*inv) % m) for offset in [6,20,47]]
        change = a+b-c - n//m
        ans += change
        levels.append(change)
        m *= p
    return ans, levels

def cofinite_digit_witness(p, k):
    m, t = 1, p % 42
    while t != 1:
        m += 1
        t = t*p % 42
    digit = p//7
    return digit * p**(m-1) * sum(p**(m*j) for j in range(k)), m

same_class=other_classes=rational=0
for p in range(43, 701):
    if not prime(p):
        continue
    for k in range(1,8):
        n, m = cofinite_digit_witness(p,k)
        score, levels = gain(p,n)
        assert score == -k and all(x == -int((i+1)%m==0 and i+1<=k*m) for i,x in enumerate(levels))
        if p % 42 == 1:
            a = (p-1)//42
            assert gain(p,5*a*sum(p**j for j in range(k)))[0]==-k
            same_class += 1
        else:
            other_classes += 1
    coeff=Fraction(1)
    for j in range(91):
        assert vp_nonzero(coeff.numerator,p)-vp_nonzero(coeff.denominator,p)==gain(p,j)[0]
        rational+=1
        coeff *= Fraction((42*j+6)*(42*j+20),42*(42*j+47)*(j+1))
print(f"PASS: {same_class} original-class and {other_classes} additional-prime digit cases; {rational} exact rational coefficient comparisons")
