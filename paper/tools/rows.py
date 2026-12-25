"""Emit the exact targets of Article169.FiniteSieve.RowsAt without rounding.
Run in paper, or supply a Ledger.lean path. No mathematical assertion is assumed.
"""
from pathlib import Path
from ast import literal_eval
import sys

def render(source):
    data = [literal_eval('(' + s.strip()[1:].split('⟩')[0] + ')')
            for s in source.read_text().splitlines() if s.strip().startswith('⟨')]
    den = 70000000000000000
    assert len(data) == len({tuple(x[0]) for x in data}) == 191
    assert sum(int(b != v) for _,_,_,b,v in data) == 8
    assert sum(c*v for _,_,c,_,v in data) == 66042479488916429880849833
    root = data[0]
    change = next(x for x in data if x[0] == [2001])
    assert root[0] == [] and root[1] == change[1] == 1
    assert root[2] == 180000000 and change[2] == 53207547
    out = ['\t'.join('index key sign amp before price combined_amp cutoff tolerance_numerator target_numerator standard optional'.split())]
    total = alt = base = marked = 0
    for i,(key,sign,amp,b,v) in enumerate(data):
        special = key in ([],[2001])
        label = 'shifted' if key == [2001] else 'ordinary'
        net = amp-change[2] if key == [] else amp
        tol = (330 if special else 329) * (den//10**9)
        rate = v + (root[4] if key == [2001] else 0)
        action = 'OPEN_ROOT' if special else 'OPEN_MARK'
        other = 'NONNEGATIVE' if key == [9,9] else action
        assert other == action or sign == 1
        total += net * (330 * (den//10**9))
        alt += net * (v if other != action else 330 * (den//10**9))
        base += net * rate
        marked += int(not special)
        out.append('\t'.join(map(str,(i,str(key).replace(' ',''),sign,amp,b,v,net,label,tol,rate-tol,action,other))))
    assert marked == 189 and base == 66042479488916429880849833
    assert total == 166391451903600000000 - change[2]*23100000000
    assert alt == 389204281481365182700 - change[2]*23100000000
    return '\n'.join(out) + '\n'

if __name__ == '__main__':
    sys.stdout.write(render(Path(sys.argv[1] if len(sys.argv)>1 else 'Article169/Ledger.lean')))
