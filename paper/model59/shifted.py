"""R59 P20. Shift every single of rank >= 3 by tau, in the product model only."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify import Q, a, b, y, c, scale, ceildiv, density, log_box, signed, show

tau = y
limit = Q("0.72603178875")


def all_ranks():
    f, g = density()
    L, U = log_box(b/a)
    M, V = log_box((1-a)/(1-b))
    # Remove the one remaining factor with density 1/(1-r).
    assert f > 1
    m = 2*((f-1)*L-V)
    n = 2*((g-1)*U-M)
    l, h = signed(f, g)
    show("Single-long mass", m, n)
    show("Shift contribution", tau*m, tau*n)
    show("Signed net before shift", l, h)
    l, h = l+tau*m, h+tau*n
    show("Signed net after shift (3 to 9)", l, h)
    show("Target minus shifted signed net", limit-h, limit-l)
    assert Q(".67535") < l <= h < Q(".67540") < limit


def next_rank(k, B, prev_l, prev_h):
    # U_k(v)=v F_k(v), F_k=g^{*k}/k! for g(x)=1_{x>=b}/x.
    # U_k(i/d) integrates F_{k-1} up to (i-B)/d, starting at (k-1)b.
    lo, hi = [0]*len(prev_l), [0]*len(prev_h)
    for i in range(k*B+1, len(lo)):
        j = i-B
        lo[i] = lo[i-1] + prev_l[j-1]//j
        hi[i] = hi[i-1] + ceildiv(prev_h[j], j-1)
    return lo, hi


def truncated():
    # For ranks 3..5, 1-r-x >= 1-b-y > 3b. No support clipping in x.
    d, step = 100000, 5
    A, B, Y, C = (int(d*z) for z in (a, b, y, c+tau))
    assert (B, Y, C) == (d*b, d*y, d*(c+tau)) and d-B-Y > 3*B
    den = a.denominator
    p = q = [0]*B + [scale]*(d-B+1)  # U_1
    total_l = total_h = Q(0)
    delta = 2*y-c-a-3*b
    assert delta > 0 and 1-2*y+c > y
    assert c+tau+a > 2*(y-b) and 1+c+tau > 4*y
    extra = 2*delta**5/(6*120*a*b**3*(1-2*y+c))
    assert extra < Q("0.000000002715")
    for k in range(2, 5):
        l, h = next_rank(k, B, p, q)
        low = high = 0
        for r in range(A, B, step):
            R = min(B, r+step)
            # r can be rounded down for enclosing endpoints, never for area.
            width = R*den-max(r*den, d*a.numerator)
            low += 2*width*(C+R)*l[d-R] // (den*R*(d-r))
            high += ceildiv(2*width*(C+r)*h[d-r], den*r*(d-R))
            # Mark one paying factor x. The remaining k-1 factors are unordered.
            for x in range(B, Y, step):
                X = min(Y, x+step)
                area = 2*width*(X-x)
                low -= ceildiv(area*(Y-x)*q[d-r-x], den*r*x*(d-R-X))
                high -= area*(Y-X)*p[d-R-X] // (den*R*X*(d-r-x))
        p, q = l, h
        lower, upper = Q(low, scale), Q(high, scale)
        show(f"Rank {k+1} shifted signed", lower, upper)
        total_l += lower
        total_h += upper
    show("Rank 5 negative-part upper bound", extra, extra)
    show("Shifted positive total (3 to 5)", total_l, total_h+extra)
    show("Target minus shifted positive total (3 to 5)", limit-total_h-extra, limit-total_l)
    assert total_h+extra-total_l < Q(".01") and total_h+extra < limit


if __name__ == "__main__":
    all_ranks()
    truncated()
    print("PASS (model only)")
