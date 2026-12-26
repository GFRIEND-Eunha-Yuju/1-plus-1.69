"""Independent rational check of the Q20 continuous budget. No prime data."""
from fractions import Fraction as Q

a, b, half = Q(100, 1149), Q(21, 200), Q(1, 2)
unit = 10**21


def bounds(l, h, places=10):
    d = 10**places
    def fmt(n):
        return f"{n//d}.{n%d:0{places}d}"
    assert 0 <= l <= h
    return "[" + fmt(l*d//1) + ", " + fmt(-(-h*d//1)) + "]"


def atanh_log(t):
    assert 1 <= t <= 2
    z = (t-1)/(t+1)
    n = 24
    l = 2*sum(z**j/j for j in range(1, 2*n, 2))
    h = l+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    return Q(l*unit//1, unit), Q(-(-h*unit//1), unit)


def logbox(t):
    k = 0
    while t > 2:
        k += 1
        t /= 2
    l, h = atanh_log(t)
    return l+k*log2[0], h+k*log2[1]


log2 = atanh_log(Q(2))


def dual(step):
    # z and x=(1-r-z)/2 are disjoint. Midpoint of s(D-s) maximizes it.
    D = half-a
    z, total = b, Q(0)
    while z < Q(".298"):
        end = min(z+step, Q(".298"))
        assert 2*end+end < 1-b
        m = min(end, max(z, D/2))
        cz = 2/(m*(D-m))
        cx = 8/((1-a-end)*(end-a))
        floor = half if end <= Q(".25") else Q(0)
        # Min cz*A+cx*B/2 with A>=floor, B>=0, A+2B>=1.
        total += (end-z)*min(cz, floor*cz+(1-floor)*cx/4)
        z = end
    return total


def rate_check():
    # Coarse three-panel Lean constants and a refined independent dual bound.
    assert 46*(half-Q(".087"))**2 <= 8
    coarse, start = Q(0), b
    for end, k, m in [(Q(".15"),160,half),(Q(".25"),72,half),(Q(".295"),60,Q(0))]:
        assert k*(Q(".913")-end)*(end-Q(".087")) <= 8 and k <= 184
        coarse += (end-start)*(46*m+(1-m)*Q(k, 4))
        start = end
    assert coarse == Q("5.81")
    print("Lean panel sum", coarse)
    refined = dual(Q(1,10000))
    print("Refined LP dual lower", bounds(refined,refined))
    assert refined > Q("6.2")
    # Uniform independent bounds on lower-sieve credit and triple multiplier.
    L, T, K = Q(0), Q(100), Q(0)
    for j in range(128):
        lo, hi = (a+(b-a)*i/128 for i in (j,j+1))
        credit = 2*logbox((half-lo-b)/b)[1]/(half-hi)
        triple = logbox((1-hi-b)/b)[0]/(1-lo)
        L, T, K = max(L,credit), min(T,triple), max(K,credit/triple)
    assert L < Q("5.214") and T > Q("2.23") and K < Q("2.334")
    print("Uniform root upper, unit triple lower, necessary switch multiplier upper")
    print(*(bounds(x,x) for x in (L,T,K)))
    print("Uniform 4*T - L lower", bounds(4*T-L,4*T-L))


def optimize(r, cap):
    D, v = half-r, 1-r
    # q is the point of saturation. H is the sign numerator of the derivative.
    def q(y):
        return max(b, v-2*y) if cap else b
    def H(y):
        l, h = logbox(y/q(y))
        m, n = logbox((D-q(y))/(D-y))
        return (3*D-v)*m-v*h, (3*D-v)*n-v*l
    lo, hi = v/3, D
    for _ in range(38):
        y = (lo+hi)/2
        l, h = H(y)
        if l > 0:
            hi = y
        else:
            assert h < 0
            lo = y
    assert H(lo)[1] < 0 < H(hi)[0]
    # Enclose the exact cost at the unique stationary point by box arithmetic.
    s, t = q(hi), q(lo)
    L = logbox(s/b)[0]+logbox((D-b)/(D-s))[0]
    U = logbox(t/b)[1]+logbox((D-b)/(D-t))[1]
    nlo = lo*logbox(lo/t)[0]-(D-lo)*logbox((D-s)/(D-hi))[1]
    nhi = hi*logbox(hi/s)[1]-(D-hi)*logbox((D-t)/(D-lo))[0]
    assert nlo > 0
    low = 2/D*(L+nlo/(3*hi-v))
    high = 2/D*(U+nhi/(3*lo-v))
    assert 8 < low < high < 10
    print(r, "capped" if cap else "raw", bounds(lo,hi), bounds(low,high))


if __name__ == "__main__":
    rate_check()
    print("r, profile, minimizing y, minimum direct debit (no triple expense)")
    for r in (a, Q(".096"), b):
        for cap in (False, True):
            optimize(r, cap)
    print("PASS: Q20 model only")
