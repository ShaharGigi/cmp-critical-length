"""Reconstruct the proposed root grid, propagated rows and range declarations.

No CMP source or CSV is consulted until the final byte comparisons. All
numbers are computed with integers. Python 3.10+, assertions enabled.
"""
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")
M, G = 10**4, 31415
B = 10**7

def positive(a,v):
    # Forward sum, cleared by the product of the positive denominators.
    # Sign agreement at two successive terms bounds the infinite sum.
    A = v*v
    num = term = 1
    for k in range(1,401):
        d = (2*k)*(2*a+2*k+1)*M*M
        prev = num
        term *= -A
        num = num*d + term
        if A < d and prev*num > 0:
            return num > 0
    raise ArithmeticError((a,v))

def last_true(lo,hi,test):
    assert test(lo) and not test(hi)
    while lo+1<hi:
        m = (lo+hi)//2
        if test(m):
            lo=m
        else:
            hi=m
    return lo

def centers():
    # floor(pi*M) starts the induction. An interval shorter than pi
    # contains at most one zero. First zeros increase strictly in a.
    prev=G
    C=[0,0]
    for a in range(1,161):
        prev=last_true(prev,prev+2*M,lambda v: positive(a,v))
        if a>1:
            C.append(prev)
        else:
            assert prev == 44934
    return C

def packed(a,t):
    row=[t]
    def check(h):
        return (h*h-G*G)*(row[-1]+h)**2 <= h*h*a*(a+1)*M*M
    for i in range(40):
        h=last_true(G,150000,check)
        row.append(row[-1]+h)
    assert row[-1]<B
    return sum(v*B**i for i,v in enumerate(row))

def regenerate():
    C = centers()
    yield 'centers',C
    vals=[packed(a,C[a]-2) for a in range(2,153)]
    txt = ('import RootTable\nnamespace CMP9\n'
           '-- Proposed bounds in base ten million. The proof checks these independently.\n'
           'def boxes : List ℕ := [\n  0,0,\n  '+',\n  '.join(map(str,vals))+']\n'
           'def lower (a i : ℕ) := (boxes.getD a 0 / 10000000^i) % 10000000\nend CMP9\n')
    yield 'GapGrid.lean',txt
    bounds=[4,40,52,61,69,76,82,87,92,97,102,107,112,117,122,128,136,153]
    done=[f'import TablePiece{i}' for i in range(18)]+['','open CMP8','namespace CMP9',
        'theorem rows_done (m : ℕ) (h : 4 ≤ m) (hu : m ≤ 152) : row m=true := by']
    for i in range(18):
        lines=['import IntervalTest','open CMP8','namespace CMP9',
               'set_option maxRecDepth 60000','set_option maxHeartbeats 300000000']
        if i==0:
            lines.append('theorem part0_2 : runs gridOK 2 151=true := by decide +kernel')
        else:
            for m in range(bounds[i-1],bounds[i],3):
                n=min(3,bounds[i]-m)
                lines.append(f'theorem part{i}_{m} : runs row {m} {n}=true := by decide +kernel')
                done.extend([f'  by_cases ht : m < {m+n}',
                             f'  · exact from_runs part{i}_{m} (by omega) (by omega)'])
        yield f'TablePiece{i}.lean','\n'.join(lines+['end CMP9',''])
    yield 'TableDone.lean','\n'.join(done+['  omega','end CMP9',''])

def main(lean):
    generated=dict(regenerate())
    C=generated.pop('centers')
    table=(lean/'RootTable.lean').read_text().split('List ℕ := [')[1].split(']')[0]
    for a,(c,t) in enumerate(zip(C,map(int,table.split(',')),strict=True)):
        assert c==t,(a,c,t)
    print('All 159 proposed centers match exact bisection to the preceding grid point.')
    for name,t in generated.items():
        assert (lean/name).read_bytes()==t.encode(),name
        print(f'{name}: identical')
if __name__=='__main__':
    main(Path(sys.argv[1])/'lean')
