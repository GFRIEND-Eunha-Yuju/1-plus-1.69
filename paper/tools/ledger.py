from pathlib import Path
import zipfile, json, math, re, sys, hashlib, io
from fractions import Fraction as F
p=Path(sys.argv[1])
assert hashlib.sha256(p.read_bytes()).hexdigest()=='b988c207026a675d51b9aa0bd811f6d5a1e4de384298c2fe8b3591edb69ebea3'
z=zipfile.ZipFile(io.BytesIO(zipfile.ZipFile(p).read('supplements/sieve-170.zip')))
def read(name):
    return z.read('work/below170/weights/'+name)
d=json.loads(read('advance-actual-seed.json'))
b=json.loads(read('proof-1700.json'))
edges=list(map(F,re.search(r"edges=list\(map\(F,'([^']+)'",read('external_reopen_outer.py').decode())[1].split()))
assert edges[-1]==1 and len(edges)==26
after={}
for r in b['rows']:
    k=tuple(r['marks'])
    raw=read(r['source'])
    assert hashlib.sha256(raw).hexdigest()==r['sha256']
    assert F(json.loads(raw)[','.join(map(str,k))])==F(r['after'])>F(r['before'])
    after[k]=r
den=70000000000000000
def scaled(x):
    n=F(x)*den
    assert n.denominator==1
    return n.numerator
assert len(after)==8 and d['denominator']==10000000
rows=[([],1,180000000,scaled(d['rough']),scaled(d['rough']))]
for (sgn,*k),amp,v in d['weights']:
    assert sgn in [-1,1] and amp>0
    price=v
    if tuple(k) in after:
        r=after.pop(tuple(k))
        assert sgn==1 and F(r['before'])==F(v) and F(r['coefficient'])==F(amp,10**7)
        price=r['after']
    rows.append((k,sgn,amp,scaled(v),scaled(price)))
assert not after and len(rows)==191 and len(set(tuple(r[0]) for r in rows))==191
assert sum(a*v for k,s,a,u,v in rows)==66042479488916429880849833
assert sum(a*u for k,s,a,u,v in rows)==66025118829353320772141833
s="""import Article169.Threshold
/-! Numerical inputs transcribed from Zenodo 24739367, supplements/sieve-170.zip.
The empty key denotes the rough count. Other keys include the entry [2001].
The price columns already include the sign of each mark. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
namespace Article169.Tables
structure Row where
  key : List ℕ
  sign : ℤ
  amp : ℕ
  before : ℤ
  price : ℤ

def edges : List ℚ := ["""+', '.join(map(str,edges[:-1]))+"""]
def penalties : List ℕ := """+str(d['segment_penalty_numerators'])+"""
def rows : List Row := [
  """+',\n  '.join('⟨%s, %d, %d, %d, %d⟩'%r for r in rows)+"""]

def value (xs : List Row) : ℤ := (xs.map fun r => (r.amp:ℤ) * r.price).sum

theorem shape : rows.length = 191 ∧ (rows.map Row.key).Nodup ∧
    (rows.filter (fun r => r.before != r.price)).length = 8 ∧
    rows.all (fun r => decide (r.before ≤ r.price)) = true := by decide +kernel
theorem before : (rows.map fun r => (r.amp:ℤ) * r.before).sum =
    66025118829353320772141833 := by decide +kernel
theorem total : value rows = 66042479488916429880849833 := by decide +kernel
theorem cutoff : (rows.tail.map Row.amp).sum +
    ((rows.filter fun r => r.key == [2001]).map Row.amp).sum +
    penalties.length * penalties.headD 0 =
    7393281823 := by decide +kernel
theorem twenty : penalties.length = 20 ∧ penalties.sum + penalties.headD 0 ≤
    penalties.length * penalties.headD 0 := by decide +kernel
theorem bands : edges.length = 25 ∧ edges.Pairwise (· < ·) ∧
    edges[0]? = some (100/1149) ∧ edges[24]? = some (41175/100000) := by decide +kernel
end Article169.Tables
"""
Path(sys.argv[2]).write_text(s)
