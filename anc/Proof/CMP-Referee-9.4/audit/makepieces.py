"""Build the Lean certificate declarations, with disjoint half-open row ranges."""
from pathlib import Path
p=Path('sharp')
bounds=[4,40,52,61,69,76,82,87,92,97,102,107,112,117,122,128,136,153]
imports=[]
body=[]
for i,(u,v) in enumerate(zip(bounds,bounds[1:]),1):
    imports.append(f'import Limit{i}')
    text=['import SharpTest','open CMP8','namespace Sharp',
          'set_option maxRecDepth 60000','set_option maxHeartbeats 300000000']
    for m in range(u,v,3):
        n=min(v-m,3)
        text.append(f'theorem group{m} : runs line {m} {n}=true := by decide +kernel')
        body.extend([f'  by_cases ht : m < {m+n}',f'  · exact from_runs group{m} (by omega) (by omega)'])
    (p/f'Limit{i}.lean').write_text('\n'.join(text+['end Sharp','']))
(p/'LimitDone.lean').write_text('\n'.join(imports+['open CMP8','namespace Sharp',
    'theorem checked (m : ℕ) (hm : 4 ≤ m) (hu : m ≤ 152) : line m=true := by']+body+['  omega','end Sharp','']))
