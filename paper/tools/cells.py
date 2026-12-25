"""Export outward rational bounds from the specified Q148-R015 verification procedure."""
import sys, math, hashlib, json, zipfile, pathlib, tempfile
from fractions import Fraction as F
from pathlib import Path
D=10**18
def collect(a,c,norm,ratio,v,loss,quad):
    def endpoint(x):
        assert (x*10**8).denominator==1
        return int(x*10**8)
    base=norm*a*v/loss
    lo=math.floor(base*D)
    hi=math.ceil(base*ratio*D)
    assert lo-hi > 7759728389600
    assert hi*10**9<lo*998870632
    data.append([endpoint(a),endpoint(c),lo,hi,bool(quad)])
if __name__=='__main__':
    p=Path(sys.argv[1])
    assert hashlib.sha256(p.read_bytes()).hexdigest()=='b988c207026a675d51b9aa0bd811f6d5a1e4de384298c2fe8b3591edb69ebea3'
    data=[]
    with tempfile.TemporaryDirectory() as td:
        import io
        z=zipfile.ZipFile(io.BytesIO(zipfile.ZipFile(p).read('supplements/Q148-R015-all-even-19996.zip')))
        for n in z.namelist():
            if n.startswith('all-even-19996/') and '..' not in Path(n).parts: z.extract(n,td)
        f=Path(td)/'all-even-19996/certificate/arithmetic.py'
        s=f.read_text()
        assert s.count('        worst = max(')==1
        s=s.replace('        worst = max(', '        collect(a,c,norm,ratio,v,loss,quad)\n        worst = max(')
        sys.path.insert(0,str(f.parent))
        exec(compile(s,str(f),'exec'),{'__file__':str(f),'__name__':'__main__','collect':collect})
    assert len(data)==1904 and data[0][0]==4283000000 and data[-1][1]==98000000000
    print(data[0],data[-1])
    Path(sys.argv[2]).write_text(json.dumps(data)+'\n')
