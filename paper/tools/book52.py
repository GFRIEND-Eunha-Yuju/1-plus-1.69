"""Recompute the four full-row budgets from rows.tsv, using integer units."""
from pathlib import Path
import csv, sys
from fractions import Fraction as F

plans = {
    "seven": (330,330,True,21686,5086591),
    "standard": (330,330,False,13109,13663000),
    "uniform": (587,587,False,23317,3455500),
    "mixed": (330,1250,True,23264,3508500),
}
den = 7*10**16
rows = list(csv.DictReader((Path(__file__).resolve().parents[1]/"rows.tsv").open(),delimiter="\t"))
assert len(rows) == len({r["key"] for r in rows}) == 191
assert sum(r["before"] != r["price"] for r in rows) == 8
assert rows[0]["key"] == "[]" and int(rows[0]["price"]) == 903154464659726230
out = csv.writer(sys.stdout,delimiter="\t",lineterminator="\n")
out.writerow(["index","key","cutoff","coefficient"]+list(plans))
totals = dict.fromkeys(plans,0)
for i,row in enumerate(rows):
    data = []
    for name,(base,special,without67,allow,goal) in plans.items():
        price = int(row["before"] if without67 and row["key"] == "[6,7]" else row["price"])
        ticks = special if row["before"] != row["price"] else base
        if row["key"] == "[2001]":
            price += int(rows[0]["price"])
        target = price-ticks*(den//10**9)
        totals[name] += int(row["combined_amp"])*target
        data.append(target)
    out.writerow([i,row["key"],row["cutoff"],row["combined_amp"]]+data)
for name,(_,_,_,allow,goal) in plans.items():
    cost = F(66042479488916429880849833-totals[name],den*18*10**7)
    assert cost <= F(allow,10**9)
    assert (F(goal,10**12)+F(allow,10**9)+F(4,3)*F(5,10**6)+F(1,10**5)+F(181,18*10**100)
            <= F(3439258,10**12)+F(1,25000))

