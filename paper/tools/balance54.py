"""Compare four signed terms with the 187 remaining row targets using exact rationals."""
import csv, sys
from decimal import Decimal, localcontext
from fractions import Fraction as F
from pathlib import Path

def show(x):
    with localcontext() as ctx:
        ctx.prec = 48
        return format(Decimal(x.numerator)/Decimal(x.denominator), ".12f")

rows = list(csv.DictReader((Path(__file__).resolve().parents[1]/"targets52.tsv").open(),delimiter="\t"))
selected = {"[]", "[2001]", "[0]", "[0,0]"}
assert {r["key"] for r in rows} >= selected and len({r["key"] for r in rows}) == len(rows) == 191
R = F(66042479488916429880849833, 7*10**23)
four = F('185.07293')
required = F('-90.72695')
assert four + required >= R - 18*F(23333,10**9)
assert four - F('185.072868') > 18*F(3439258,10**12)+F(181,10**100)
assert F('12.6792453')*F('12.422') + F('5.3207547')*F('10.28183') > F('212.20868')
out = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
out.writerow(['scheme','four_table','other187_table','needed_after_spread','difference','difference_exact'])
for k in ('seven','standard','uniform','mixed'):
    def subtotal(keep):
        return sum(F(int(r[k])*int(r["coefficient"]),7*10**23)
                   for r in rows if (r['key'] in selected) == keep)
    p, b = subtotal(True), subtotal(False)
    gap = required - b
    assert 13 < gap < 14
    out.writerow([k,show(p),show(b),show(required),show(gap),str(gap)])

