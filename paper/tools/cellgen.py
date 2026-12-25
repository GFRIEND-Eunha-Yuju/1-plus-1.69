import json,sys
from pathlib import Path
rows=json.loads(Path(sys.argv[1]).read_text())
s='''import Article169.Cells
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
namespace Article169.Finite
'''
blocks=[]
for n in range(0,len(rows),68):
    b=rows[n:n+68]
    key='block%02d'%(n//68)
    blocks.append(key)
    s+='\ndef '+key+' : List Cell := [\n  '+',\n  '.join('⟨%d,%d,%d,%d,%s⟩'%(a,z,l,h,str(q).lower()) for a,z,l,h,q in b)+']\n'
    s+=f'theorem {key}_ok : chain {b[0][0]} {key} {b[-1][1]} = true := by decide +kernel\n'
def combine(keys):
 if len(keys)==1:return keys[0],keys[0]+'_ok'
 m=len(keys)//2
 a,b=combine(keys[:m])
 c,d=combine(keys[m:])
 return f'({a} ++ {c})',f'(combine_chain {b} {d})'
d,e=combine(blocks)
s+=f'\ndef cells : List Cell := {d}\n\ntheorem valid : chain 4283000000 cells 98000000000 = true :=\n  {e}\n'
s+='theorem count : cells.length = 1904 := by decide +kernel\nend Article169.Finite\n'
Path(sys.argv[2]).write_text(s)
