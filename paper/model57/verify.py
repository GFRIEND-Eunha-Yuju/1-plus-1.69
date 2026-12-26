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


def cap_bounds(keys, bounds):
    """Lower envelopes of the ordinary linear-sieve upper factors."""
    result = []
    for t, (lo, hi) in zip(keys, bounds):
        r = Q(1, 2) - sum(EDGES[i] for i in t)
        require(EDGES[0] < r < 3*EDGES[0], "factor range")
        f = Q(".3099") / r
        require(f > 1, "unexpected cap")
        result.append((f*lo // 1, -((-f*hi) // 1)))
    return result


def certify(name, allowed, table, keys, k):
    support = [tuple(w) for w in json.loads((HERE / (name + ".json")).read_text("utf-8"))]
    require(all(type(i) is int for w in support for i in w), "invalid label")
    caps = name.startswith("caps_")
    bounds = rhs_more(keys)
    rhs = moments() + (cap_bounds(keys, bounds) if caps else bounds)
    require(len(support) == len(set(support)) == len(rhs) - int(caps), "wrong support size")
    require(set(support) <= allowed, "word outside model")
    added = [[(i, t.count(i)) for i in sorted(set(t))] for t in keys]
    cols = [columns(w, added) for w in support]
    if caps:
        # One slack variable takes the unused capacity on the zero triple.
        require(keys[0] == (0, 0, 0), "slack index")
        cols.append([int(i == 154) for i in range(len(rhs))])
    r, d = inverse(cols)
    # Exact normalized masses R b / d. No fitted probabilities are inputs.
    min_mass = min(dot_bounds(row, rhs)[0] for row in r)
    require(min_mass > 0, "positive mass not certified")
    costs = [score(w, table) for w in support]
    if caps:
        costs.append(0)
        slack_hi = dot_bounds(r[-1], rhs)[1]
        require(slack_hi <= d*(rhs[154][0]-bounds[0][1]), "zero triple below ideal")
    y = [sum(c*x for c, x in zip(costs, col)) for col in zip(*r)]
    lo, hi = dot_bounds(y, rhs)
    require(lo > 0, "score sign")
    low = k[0] * lo / (d * GRID * SCALE)
    high = k[1] * hi / (d * GRID * SCALE)
    if caps:
        require(high < Q("94.3459") and y[154] == 0, "upper obstruction failed")
    else:
        require(low > Q("94.34597928"), "target missed")
    triple = [i for i, t in enumerate(keys, 154) if len(t) == 3]
    require(all(y[i] <= 0 for i in triple), "unexpected triple price sign")
    total = sum(y[i] * rhs[i][1] for i in triple)
    print(f"{name}  support {len(support)}  score/H {decimals(low, high)}", flush=True)
    if name.startswith("safe_"):
        # All base moments remain fixed. Charge 57.9 percent extra on every triple.
        relaxed = k[0] * (lo + Q(579, 1000)*total) / (d*GRID*SCALE)
        require(relaxed > Q("94.34597928"), "relaxed target missed")
        print("  uniform triple upper factor 1.579  guaranteed score/H >",
              relaxed * 10**8 // 1, "/ 10^8", flush=True)
    # A sparse evaluator for the dual prices, in positional subwords.
    prices = {(i,): y[i+1] for i in range(16)}
    prices.update(zip(PAIRS, y[17:153]))
    prices.update(zip(keys, y[154:]))
    # constant, shifted indicator, positional coefficients, denominator
    return y[0], y[153], {t: c for t, c in prices.items() if c}, d


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path, default=HERE.parent / "rows.tsv")
    args = parser.parse_args()
    table = read_table(args.table)
    triples = [t for t in table if len(t) == 3]
    quad = [t for t in table if len(t) == 4]
    require(len(triples) == 86 and all(table[t] < 0 for t in triples), "triple rows")
    require(quad == [(0, 0, 0, 1)] and table[quad[0]] == 30150000, "quadruple")
    safe, cross = [], []
    for j, group in enumerate((cross, safe)):
        for t in triples:
            endpoint = sum(EDGES[i+j] for i in t)
            require((endpoint <= Q(".4999") - EDGES[0]) ==
                    (endpoint <= Q(".499899") - EDGES[0]), "cutoff sensitivity")
            if endpoint <= Q(".4999") - EDGES[0]:
                group.append(t)
    require((len(safe), len(cross)) == (34, 75), "cutoff counts")
    require(max(sum(EDGES[i+1] for i in t) for t in triples) < Q(".499899"),
            "triple outside the unshifted half level")
    all_words = set(words())
    subset = set(filter(restricted, all_words))
    require((len(all_words), len(subset)) == (44542, 24013), "unexpected word counts")
    k = density()
    require(Q(".3099")*k[1] < 4, "linear factor constant")
    print("K", decimals(*k, digits=12), "triples 34 + 41 + 11")
    duals = []
    for label, allowed in (("budget", all_words), ("restricted", subset)):
        for mode, keys in (("safe", safe), ("caps", safe), ("cross", cross), ("all", triples),
                           ("quad", triples + quad)):
            name = mode + "_" + label if mode != "quad" else "all_" + label + "_eq"
            duals.append((name, allowed, *certify(name, allowed, table, keys, k)))
    for w in all_words:
        cost = score(w, table)
        freq = Counter(t for n in range(1, 5) for t in combinations(w, n))
        for name, allowed, root, shift, prices, d in duals:
            if w in allowed:
                value = root + (shift if 0 not in w else 0)
                value += sum(prices.get(t, 0)*n for t, n in freq.items())
                require(value <= d * cost, f"dual inequality failed on {w} in {name}")
    print("PASS  exact primal and dual certificates on both word domains")


if __name__ == "__main__":
    main()
