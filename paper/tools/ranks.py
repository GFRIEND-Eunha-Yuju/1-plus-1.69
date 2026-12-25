"""Reconstruct exact rank and subinterval prices from the pinned Zenodo supplement."""
from fractions import Fraction as F
from pathlib import Path
import hashlib, math, io, sys, tempfile, zipfile
arc=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(arc).hexdigest() == 'b988c207026a675d51b9aa0bd811f6d5a1e4de384298c2fe8b3591edb69ebea3'
dst=Path(sys.argv[2])
z=zipfile.ZipFile(io.BytesIO(zipfile.ZipFile(io.BytesIO(arc)).read('supplements/sieve-170.zip')))
mass=[F(0) for _ in range(12)]
entries=[0]*12
nonzero=[0]*12
def record(n,value):
    mass[n]+=value
    nonzero[n]+=1
with tempfile.TemporaryDirectory() as tmp:
    for name in z.namelist():
        assert not Path(name).is_absolute() and '..' not in Path(name).parts
        if name.startswith('work/below170/'):z.extract(name,tmp)
    f=Path(tmp)/'work/below170/weights/advance-replay.py'
    src=f.read_text()
    for phrase,extra in [('w=raw_weight(b)',';entries[n]+=1'),('cost+=w*rate',';record(n,w*rate)'),('cost+=w*K*m-opts[pick]',';record(n,w*K*m-opts[pick])')]:
        assert src.count(phrase)==1,phrase
        src=src.replace(phrase,phrase+extra)
    sys.argv=[str(f),'advance-actual-seed.json']
    g=dict(__file__=str(f),__name__='__main__',record=record,entries=entries)
    exec(compile(src,str(f),'exec'),g)
    assert sum(entries)==32044 and sum(nonzero)==15629
    assert sum(mass)==g['cost']==F('6326261122411904740243015076585264978411/125000000000000000000000000000000000000')
    marked=[F(45558926865371,10**14)]+list(map(F,g['right']['fees']))
    assert sum((x*y for x,y in zip(marked,g['pen'],strict=True)),F())==F('1145352555484476613653/1000000000000000000000')
    assert all(x>=0 for x in mass+marked)
def units(xs):
    scale=math.lcm(*(x.denominator for x in xs))
    return scale,[int(x*scale) for x in xs]
a,b=units(mass)
c,d=units(marked)
print(entries,nonzero,a,c)
dst.write_text(f"""import Article169.Ledger

/-! Exact regrouping of the signed angular certificate in Zenodo 24739367.
This file certifies arithmetic on supplied prices, not analytic upper estimates. -/
namespace Article169.Angle
def populations : List ℕ := {entries}
def activeCounts : List ℕ := {nonzero}
def numerators : List ℕ := {b}
def common : ℕ := {a}
def markerPrices : List ℕ := {d}
def markerScale : ℕ := {c}

theorem dimensions : populations.sum = 32044 ∧ activeCounts.sum = 15629 ∧
    numerators.length = 12 ∧ markerPrices.length = 20 := by decide +kernel

theorem raw_sum : numerators.sum * 125000000000000000000000000000000000000 =
    6326261122411904740243015076585264978411 * common := by decide +kernel

theorem marker_sum : ((Tables.penalties.zipWith (· * ·) markerPrices).sum) *
    1000000000000000000000 = 1145352555484476613653 * markerScale * 10^7 := by
  decide +kernel

end Article169.Angle
""")

