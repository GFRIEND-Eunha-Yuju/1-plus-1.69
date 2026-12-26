"""Integer enclosures for the continuous comparison model in WIDER.md.

Run python3 tools/model51.py from paper/. No imports outside the standard
library. This is a diagnostic for a model, not a bound on a prime sum.
"""
import argparse
from fractions import Fraction as F
from pathlib import Path
from array import array

ROOT = Path(__file__).resolve().parents[1]
def entries(module, label):
    src = (ROOT / "Article169" / (module + ".lean")).read_text()
    parts = src.split("def " + label + " :")[1].split(":=")[1].strip()
    return [F(s) for s in parts[1:].split("]")[0].split(",")]

edges = entries("Ledger", "edges")[:17]
prices = [max(F(9), x / 10**7) for x in entries("V20", "debits")]
z = edges[0]
assert len(edges) == 17 and len(prices) == 16 and z == F(100, 1149)
assert all(x < y for x, y in zip(edges, edges[1:]))
# Endpoints of rho and its primitive are enclosed in units of 1/S.
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--fine',action='store_true',help='Use the second grid and scale')
fine = parser.parse_args().fine if __name__ == '__main__' else False
N, M, S = (310003, 51001, 10**17) if fine else (200000, 25000, 10**15)
def up(x, y):
    return -((-x) // y)

def table():
    lo, hi, fl, fh = [array('q',[i]) for i in (S,S,0,0)]
    for i in range(1, 5*N//2+1):
        # rho' = -rho(t-1)/t on t > 1. It suffices to bound
        # each integral by the two monotone endpoint values times 1/N.
        if i <= N:
            lo.append(S)
            hi.append(S)
        else:
            lo.append(lo[-1] - up(hi[i-1-N], i-1))
            hi.append(hi[-1] - lo[i-N] // i)
        assert 0 < lo[i] <= hi[i] <= S
        fl.append(fl[-1] + lo[i] // N)
        fh.append(fh[-1] + up(hi[i-1], N))
    return lo, hi, fl, fh

lo, hi, fl, fh = table()
def model(level, radius):
    s = radius / z
    assert 1 < s < F(5, 2)
    a = (N*s.numerator)//s.denominator
    b = up(N*s.numerator,s.denominator)
    # [F(s)-F(s-u)]/u is nondecreasing for 0<u<=1.
    # Enclose it using averages of the rho cells shifted by floor/ceil(Ns).
    # At u=0 use rho(s). These prefix sums avoid cancellation near zero.
    left, right, dl, dh = 0, 0, lo[b]*S//fh[b], 0
    for k in range(1, N+1):
        left += lo[b-k+1]
        right += hi[a-k]
        if k < N:
            dl += left*S // (k*fh[b])
        dh += up(right*S, k*fl[a])
    dl, dh = dl//N, up(dh,N)
    # Separate positive integrals of tariff/t and
    # tariff/t times F(s)/F((level-t)/(2z)).
    cl, ch, vl, vh = 0, 0, 0, 0
    for i, weight in enumerate(prices):
        l, r = edges[i:i+2]
        delta = (r-l)/M
        start = l/delta
        start_num, start_den = start.numerator, start.denominator
        y0, dy = N*(level-l)/(2*z), N*delta/(2*z)
        y_num, y_den = y0.numerator*dy.denominator, y0.denominator*dy.denominator
        dy_num = dy.numerator*y0.denominator
        assert 0 < y_num - M*dy_num <= y_num <= (len(fh)-1)*y_den
        top = S*weight.numerator*start_den
        for j in range(M):
            # Reciprocal t decreases. The ratio of primitive values increases.
            bot = weight.denominator*(start_num + j*start_den)
            low = top // (bot + weight.denominator*start_den)
            high = up(top, bot)
            cl += low
            ch += high
            vl += low*fl[a] // fh[up(y_num,y_den)]
            y_num -= dy_num
            vh += up(high*fh[b], fl[y_num//y_den])
    return [(dl,dh),(cl,ch),(18*(S-dh)-ch,18*(S-dl)-cl),
            (vl-ch,vh-cl),(18*(S-dh)-vh,18*(S-dl)-vl)]

def dec(k):
    return ('-' if k<0 else '')+str(abs(k)//10**6)+'.'+str(abs(k)%10**6).zfill(6)
def show(bounds):
    return '['+dec(bounds[0]*10**6//S)+', '+dec(up(bounds[1]*10**6,S))+']'
if __name__ == '__main__':
    print("level  radius  deficit  tariff  common  change  difference")
    for level, radius, sign in [(F('0.499'), F('0.205'), -1),
                                (F('0.499'), (F('0.499')-z)/2, -1),
                                (F('0.4999'), (F('0.4999')-z)/2, 1)]:
        result = model(level,radius)
        print(level, radius, *(show(v) for v in result))
        assert all(l <= u for l,u in result)
        assert min(sign*q for q in result[-1]) > 0

