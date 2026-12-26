"""Check the signed third-order models using integers and rational intervals."""

import argparse
from collections import Counter
from math import comb, prod
import csv
import hashlib
import io
import json
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import factorial, gcd, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
DIGEST = "e5931c99dfd37fdbc5a5cdca5f6f974a81924a25730e2c12ff08e8f9ded97ab9"
EDGES = tuple(map(Q, (
    "100/1149", "21/200", "239/2000", "269/2000", "571/4000", "607/4000",
    "667/4000", "147/800", "25/128", "793/4000", "403/2000", "879/4000",
    "919/4000", "193/800", "1023/4000", "1051/4000", "589/2000")))
COST = [int(x * 1149) for x in EDGES[:-1]]
COARSE = [100 + i for i in (0, 0, 0, 1, 1, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)]
PAIRS = list(combinations_with_replacement(range(16), 2))
SCALE = 10**7
GRID = 10**32
UNIT = lcm(*(x.denominator for x in EDGES))
EDGE = [int(x * UNIT) for x in EDGES]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read_table(path):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == DIGEST, "unexpected rows.tsv")
    table = {}
    for row in csv.DictReader(io.StringIO(data.decode("utf-8")), delimiter="\t"):
        key = tuple(json.loads(row["key"]))
        require(key not in table, "duplicate row key")
        value = int(row["sign"]) * int(row["amp"])
        table[key] = -value if key == (2001,) else value
    require(len(table) == 191, "incomplete ledger")
    return table


def score(word, table):
    """Tables.units on a low word. Combinations use distinct positions."""
    value = table[()] + (table[2001,] if 0 in word else 0)
    for size in range(1, 5):
        value += sum(table.get(k, 0) for k in combinations(word, size))
    value += sum(table.get(k, 0) for k in combinations(map(COARSE.__getitem__, word), 2))
    return value


def enclose(lo, hi):
    """Round outwards to a rational grid."""
    return Q(lo * GRID // 1, GRID), -Q(-hi * GRID // 1, GRID)


def log_bounds(t):
    require(1 <= t <= 2, "log argument outside [1,2]")
    x = (t - 1) / (t + 1)
    truncated = 2 * sum(x**j / j for j in range(1, 81, 2))
    return enclose(truncated, truncated + 2 * x**81 / (81 * (1 - x*x)))


def density():
    """Enclose 2 exp(-gamma) / a_0. The harmonic tail is proved in README.md."""
    n = 2**12
    harmonic = Q(sum(GRID // k for k in range(1, n + 1)), GRID)
    b = harmonic - Q(1, 2*n) + Q(1, 12*n*n)
    low, high = log_bounds(Q(2))
    g0, g1 = enclose(b - 12*high - Q(1, n**4), b - 12*low + Q(n, GRID))
    require(0 < g0 <= g1 < 1, "bad gamma enclosure")

    def series(g, degree):
        return sum((-g)**j / factorial(j) for j in range(degree + 1))

    return enclose(2 * series(g1, 31) / EDGES[0], 2 * series(g0, 32) / EDGES[0])


def moments():
    """Intervals for normalized moments, as integer endpoints divided by GRID."""
    m = [log_bounds(b / a) for a, b in zip(EDGES, EDGES[1:])]
    pairs = [enclose(*(m[i][k] * m[j][k] / (1 + (i == j)) for k in (0, 1)))
             for i, j in PAIRS]
    shifted = EDGES[0] / EDGES[1]
    values = [(Q(1), Q(1))] + m + pairs + [enclose(shifted, shifted)]
    return [(int(lo * GRID), int(hi * GRID)) for lo, hi in values]


def column(word):
    h = [word.count(i) for i in range(16)]
    pair = [h[i] * (h[j] - (i == j)) // (1 + (i == j)) for i, j in PAIRS]
    return [1] + h + pair + [int(h[0] == 0)]


def inverse(cols):
    """Return integers R,d with R times the column matrix equal to d I."""
    n = len(cols)
    rows = [list(row) + [int(i == j) for j in range(n)]
            for i, row in enumerate(zip(*cols))]
    for i in range(n):
        pivot = next((k for k in range(i, n) if rows[k][i]), None)
        require(pivot is not None, "singular witness")
        rows[i], rows[pivot] = rows[pivot], rows[i]
        p = rows[i]
        for j, row in enumerate(rows):
            if j == i or not row[i]:
                continue
            a, b = p[i], row[i]
            out = [a*x - b*y for x, y in zip(row, p)]
            g = gcd(*out)
            rows[j] = [x // g for x in out]
    d = lcm(*(row[i] for i, row in enumerate(rows)))
    require(d > 0, "zero denominator")
    r = [[x * (d // row[i]) for x in row[n:]] for i, row in enumerate(rows)]
    for i, row in enumerate(r):
        for j, col in enumerate(cols):
            require(sum(a*b for a, b in zip(row, col)) == d * (i == j), "inverse check")
    return r, d


def dot_bounds(row, rhs):
    lo = sum(c * ab[c < 0] for c, ab in zip(row, rhs))
    hi = sum(c * ab[c >= 0] for c, ab in zip(row, rhs))
    return lo, hi


def words(prefix=(), start=0, remaining=1148):
    yield prefix
    for i in range(start, 16):
        if COST[i] <= remaining:
            yield from words(prefix + (i,), i, remaining - COST[i])


def restricted(w):
    lower = sum(EDGE[i] for i in w)
    upper = sum(EDGE[i+1] for i in w)
    return lower < UNIT and (lower + EDGE[16] < UNIT or upper > UNIT)


def decimals(lo, hi, digits=10):
    def render(n):
        a, b = divmod(n, 10**digits)
        return f"{a}.{b:0{digits}d}"

    left = lo * 10**digits // 1
    right = -((-hi) * 10**digits // 1)
    return f"[{render(left)}, {render(right)}]"



def columns(w, added):
    """Positional counts on sorted words, including repeated labels."""
    h = [w.count(i) for i in range(16)]
    return column(w) + [prod(comb(h[i], r) for i, r in spec) for spec in added]


def rhs_more(keys):
    m = [log_bounds(b / a) for a, b in zip(EDGES, EDGES[1:])]
    out = []
    for key in keys:
        div = prod(factorial(key.count(i)) for i in set(key))
        lo, hi = enclose(*(prod(m[i][k] for i in key) / div for k in (0, 1)))
        out.append((int(lo * GRID), int(hi * GRID)))
    return out



THETA = Q(".499899")
Z = EDGES[0]
TARGET = Q("94.346")


def lower(t):
    return sum(EDGES[i] for i in t)


def upper(t):
    return sum(EDGES[i+1] for i in t)


def lift(w, cross):
    """Choose one rational exponent per position, simultaneously for every key."""
    if not w:
        return Q(1)
    l, u = lower(w), upper(w)
    q = ((1-l)/(u-l) if u > 1 else
         Q(9999, 10000)*min(1, (1-EDGES[16]-l)/(u-l)))
    x = [EDGES[i] + q*(EDGES[i+1]-EDGES[i]) +
         Q(2*j+1-len(w), 10**14) for j, i in enumerate(w)]
    require(all(EDGES[i] < a < EDGES[i+1] for a, i in zip(x, w)), "band")
    require(all(a < b for a, b in zip(x, x[1:])), "order")
    require(sum(x) == 1 or 1-sum(x) > EDGES[16], "complement")
    smallest = Q(1)
    for ix in combinations(range(len(w)), 3):
        if tuple(w[i] for i in ix) in cross:
            smallest = min(smallest, sum(x[i] for i in ix))
    require(smallest > Q(1, 2)-Z, "supported crossing triple")
    return smallest


def jensen(t):
    h = sum(2*EDGES[i]*EDGES[i+1]/(EDGES[i]+EDGES[i+1]) for i in t)
    return Q(".3099")/(Q(1, 2)-h)


def chord(t):
    require(upper(t) < THETA, "positive residual level")
    return sum(Q(".3101")/(THETA-sum(EDGES[i+((v >> j) & 1)]
                                      for j, i in enumerate(t))) for v in range(8))/8


def verify(name, safe, cross, forced, table, k):
    data = json.loads((HERE / (name + ".json")).read_text("utf-8"))
    support = [tuple(w) for w in data["words"]]
    slacks = data["slacks"]
    positive = name.startswith("complete")
    if positive:
        extra = [tuple(t) for t in data["extra"]]
        require(set(extra) <= set(cross) and len(set(extra)) == len(extra)
                == int(name[8:]), "extra rows")
        keys = safe + extra
        rates = list(map(chord, keys))
    elif name == "zero":
        keys = safe
        rates = [Q(".3099")/(Q(1, 2)-lower(t)) for t in keys]
    else:
        keys = safe + cross + forced
        multiple = Q(int(name[4:]), 100)
        rates = [jensen(t)*(1 if t in safe else multiple) for t in keys]
    rhs = moments() + [(f*a // 1, -((-f*b) // 1))
                       for (a, b), f in zip(rhs_more(keys), rates)]
    require(len(support) == len(set(support)) == len(rhs)-len(slacks), "size")
    for w in support:
        require(all(type(i) is int and 0 <= i < 16 for i in w)
                and tuple(sorted(w)) == w and sum(COST[i] for i in w) < 1149, "word")
    if not positive:
        require(all(map(restricted, support)), "restricted support")
        smallest = min(lift(w, set(cross)) for w in support)
        require(smallest < 1, "cross rows absent")
        print(name, "minimum cross sum", decimals(smallest, smallest), flush=True)
    added = [[(i, t.count(i)) for i in sorted(set(t))] for t in keys]
    cols = [columns(w, added) for w in support]
    for s in slacks:
        require(0 <= s < len(keys), "slack position")
        cols.append([int(i == 154+s) for i in range(len(rhs))])
    r, d = inverse(cols)
    require(all(dot_bounds(row, rhs)[0] > 0 for row in r), "basis positivity")
    costs = [score(w, table) for w in support] + [0]*len(slacks)
    y = [sum(c*x for c, x in zip(costs, col)) for col in zip(*r)]
    lo, hi = dot_bounds(y, rhs)
    require(lo > 0, "score sign")
    low, high = k[0]*lo/(d*GRID*SCALE), k[1]*hi/(d*GRID*SCALE)
    print(name, "support", len(support), "score/H", decimals(low, high), flush=True)
    if not positive:
        require(high < TARGET, "obstruction")
        return None
    require(low > TARGET and max(y[154:]) <= 0, "dual price sign or score")
    prices = {(i,): y[i+1] for i in range(16)}
    prices.update(zip(PAIRS, y[17:153]))
    prices.update(zip(keys, y[154:]))
    return y[0], y[153], prices, d


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path, default=HERE.parent / "rows.tsv")
    args = parser.parse_args()
    table = read_table(args.table)
    k = density()
    require(Q(".3099")*k[1] < 4 < Q(".3101")*k[0], "constant")
    triples = [t for t in table if len(t) == 3 and table[t] < 0]
    safe = [t for t in triples if upper(t) <= THETA-Z]
    cross = [t for t in triples if lower(t) <= THETA-Z < upper(t)]
    forced = [t for t in triples if lower(t) > THETA-Z]
    require((len(safe), len(cross), len(forced)) == (34, 41, 11), "classification")
    require(min(lower(t) for t in forced) > Q(1, 2)-Z, "forced support")
    duals = []
    for name in ("zero", "tail150", "tail175", "tail200",
                 "complete21", "complete22", "complete41"):
        got = verify(name, safe, cross, forced, table, k)
        if got:
            duals.append(got)
    count = 0
    for w in words():
        count += 1
        cost = score(w, table)
        freq = Counter(t for n in (1, 2, 3) for t in combinations(w, n))
        for root, shift, prices, d in duals:
            value = root + (shift if 0 not in w else 0)
            value += sum(prices.get(t, 0)*n for t, n in freq.items())
            require(value <= d*cost, "dual inequality")
    require(count == 44542, "word count")
    print("PASS  simultaneous partial-support obstructions and full-row comparisons")


if __name__ == "__main__":
    main()
