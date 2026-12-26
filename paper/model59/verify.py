"""R59 P20. Exact enclosures for the continuous product model only, in H units."""
from collections import deque
from fractions import Fraction as Q

a, b, y, c = Q(100, 1149), Q(21, 200), Q(589, 2000), Q(178, 1000)
target = Q("0.15162451054")
scale = 10**18


def ceildiv(n, d):
    return -(-n // d)


def positive():
    # Coordinates in units of 1/D. All powers of D cancel, including the weight.
    D = 1149 * 2000
    A, B, Y, C = (int(x*D) for x in (a, b, y, c))
    assert (Q(A,D), Q(B,D), Q(Y,D), Q(C,D)) == (a, b, y, c)
    assert D - B > 3*Y  # largest remaining factor never pays at rank 3 or 4
    h = D // 2000
    lo3 = hi3 = lo4 = hi4 = n3 = n4 = 0
    for r in range(A, B, h):
        R = min(B, r+h)
        area = 2 * scale * (R-r) * h
        for s in range(B, ceildiv(D-r, 2), h):
            S = s+h
            w = C+r-max(0, Y-s)
            W = C+R-max(0, Y-S)
            assert 0 < w <= W and D-R-S > 0
            hi3 += ceildiv(area*W, r*s*(D-R-S))
            if R+2*S <= D:
                lo3 += area*w // (R*S*(D-r-s))
                n3 += 1
            # The t grid is aligned to s. Include the diagonal for the upper sum.
            for t in range(s, ceildiv(D-r-s, 2), h):
                T = t+h
                V = W-max(0, Y-T)
                if V <= 0:
                    continue
                assert D-R-S-T > 0
                hi4 += ceildiv(area*h*V, r*s*t*(D-R-S-T))
                v = w-max(0, Y-t)
                if v > 0 and S <= t and R+S+2*T <= D:
                    lo4 += area*h*v // (R*S*T*(D-r-s-t))
                    n4 += 1
    print("Positive interior boxes at ranks 3, 4:", n3, n4)
    return tuple(Q(x, scale) for x in (lo3, hi3, lo4, hi4))


def density():
    # F = sum_{k>=1} (1_[b,infty)(x)/x)^{*k}/k!, U(v)=v F(v).
    # U=1 on [b,2b], U'(v)=U(v-b)/(v-b) for v>2b. U is nondecreasing.
    d = 10**6
    B, Y = int(b*d), int(y*d)
    assert B == b*d and Y == y*d and d-B-Y >= 2*B
    L = H = scale
    q = deque([(L, H)] * (B+1))
    low, high = None, 0
    for i in range(2*B, d-int(a*d)):
        # q covers nodes i-B,...,i. Enclose the integral on cell i by
        # U(left delayed)/(i-B+1) and U(right delayed)/(i-B).
        j = i-B
        left = L
        L += q.popleft()[0] // (j+1)
        H += ceildiv(q[0][1], j)
        q.append((L, H))
        if i >= d-B-Y:  # all v in [1-b-y,1-a] needed by both integrals
            l = left*d // (i+1)
            low = l if low is None else min(low, l)
            high = max(high, ceildiv(H*d, i))
    return Q(low, scale), Q(high, scale)


def log_box(x):
    z = (x-1)/(x+1)
    assert 0 < z < 1
    n = 24
    l = 2*sum(z**(2*i+1)/(2*i+1) for i in range(n))
    return l, l+2*z**(2*n+1)/((2*n+1)*(1-z*z))


def signed(f, g):
    # One anchor. Exclude the k=1 rest, then mark each paying remaining factor.
    L, U = log_box(b/a)
    M, V = log_box((1-a)/(1-b))
    P, W = log_box(y/b)
    assert y*P > y-b
    return (2*(f*(c*L+b-a) - c*U - (1+c)*V - g*U*(y*W-y+b)),
            2*(g*(c*U+b-a) - c*L - (1+c)*M - f*L*(y*P-y+b)))


def show(name, l, h):
    assert 0 < l <= h
    def dec(i):
        return f"{i//scale}.{i%scale:018d}"
    print(f"{name}: [{dec(int(l*scale))}, {dec(ceildiv(h.numerator*scale, h.denominator))}]")


if __name__ == "__main__":
    l3, h3, l4, h4 = positive()
    show("P3", l3, h3)
    show("P4 positive", l4, h4)
    show("P3 + P4 positive", l3+l4, h3+h4)
    show("Excess over 0.15162451054", l3+l4-target, h3+h4-target)
    f, g = density()
    show("F on [1-b-y,1-a]", f, g)
    lo, hi = signed(f, g)
    show("Signed net (ranks 3 through 9)", lo, hi)
    assert l3 > target and l3+l4 > Q("0.22")
    assert Q("0.20651") < lo <= hi < Q("0.20653")
    print("PASS (model only)")
