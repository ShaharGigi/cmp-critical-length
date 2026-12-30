"""Check artifact completeness and the recorded Lean dependency audit."""
from pathlib import Path
import subprocess,sys,re
if not __debug__:raise RuntimeError("Run with Python assertions enabled")
root=Path(__file__).resolve().parent
lean=root/'lean'
log=(Path(sys.argv[1]) if len(sys.argv)>1 else lean/'verification-log.txt').read_text().splitlines()
assert sum(l.startswith('Checking ') for l in log)==138
assert len(list(lean.glob('*.lean')))==138
assert 'version 4.19.0' in log[0]
assert [l[9:-5] for l in log if l.startswith('Checking ')] == (lean/'verify.sh').read_text().split('for file in ')[1].split(';')[0].split()
assert {l[9:] for l in log if l.startswith("Checking ")}=={p.name for p in lean.glob('*.lean')}
assert not [l for l in log if "error:" in l or "warning:" in l]
for source in [*lean.glob('*.lean'),root/'finite/Reject.lean']:
    code=re.sub(r'--.*','',re.sub(r'/-.*?-/','',source.read_text(),flags=re.S))
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',code),source
names=set()
for line in log:
    if line.startswith("'"):
        name=line[1:line.rfind("'")]
        assert name not in names
        names.add(name)
        tail=line[line.rfind("'")+1:].strip()
        if tail=="does not depend on any axioms":continue
        assert tail.startswith("depends on axioms: [") and tail.endswith("]")
        assert set(tail.split("[")[1][:-1].split(", ")) <= {"propext","Classical.choice","Quot.sound"}
assert names=={l[14:] for l in ((lean/"Check6.lean").read_text()+(lean/"Check7.lean").read_text()+(lean/"Check8.lean").read_text()+(lean/"Check.lean").read_text()).splitlines() if l.startswith("#print axioms ")}
assert len(names)==771 and sum(n.startswith('CMP9.') for n in names)==143
assert 'CMP6.Fourier.fourier_positive' in names and 'CMP6.Fourier.legendre_parseval' in names
assert 'CMP6.root_rule' in names
print(len(names),'distinct Lean results,',sum(n.startswith('CMP9.') for n in names),'added in revision 9',flush=True)
assert {'CMP7.mixed_det','CMP7.even_det','CMP7.geometry','CMP7.all_mixed_of_small'} <= names
assert {'CMP8.hermite_image','CMP8.mixed_free','CMP8.pure_iff','CMP8.count_flag','CMP8.trig_iff','CMP8.cmp_range','CMP8.cmp_reduction','CMP8.first_J','CMP8.all_brackets','CMP8.left_count'} <= names
assert {'CMP9.interpolation_theorem','CMP9.cmp','CMP9.interval_criterion','CMP9.hermite_criterion',
        'CMP9.critical_length','CMP9.all_mixed','CMP9.all_hermite','CMP9.cmp_all','CMP9.remaining',
        'CMP9.Frame.tail','CMP9.Frame.sum_est','CMP9.Frame.leakage','CMP9.grid_bound','CMP9.rows_done'} <= names
subprocess.run([sys.executable,str(root/'finite/local.py')],check=True)
d=root/"independent"
import csv
rows=list(csv.DictReader((d/'same.csv').read_text().splitlines()))
pairs=[(int(r['m']),int(r['b'])) for r in rows]
assert sorted(pairs)==[(m,b) for m in range(2,161) for b in range(1,m//2+1)]
assert sum(b>=2 for m,b in pairs)==6241
print('Finite range:',len(pairs),'pairs, 6241 with b >= 2, 159 cubic cross-checks',flush=True)
assert (d/"inputs.csv").read_bytes()+(d/"extra_inputs.csv").read_bytes()==(root/"finite/proposals.csv").read_bytes()
assert (d/'original.csv').read_bytes()==(root/'finite/verified.csv').read_bytes()
assert (d/'cap_reference.csv').read_bytes()==(root/'caps.csv').read_bytes()
local = list(csv.DictReader((root/'finite/local.csv').read_text().splitlines()))
previous = list(csv.DictReader((root/'finite/remaining.csv').read_text().splitlines()))
assert [(r['m'],r['a'],r['b']) for r in local]==[(r['m'],r['a'],r['b']) for r in previous]
assert sum(int(r['blocks']) for r in local)==17147
assert max(int(r['worst_numerator']) for r in local)==990280466770057042817432
assert sum(int(r['flat_numerator'])>=10**24 for r in local)==69
for script in ('coverage.py','compare.py','pivot.py','scalar.py'):
    cp=subprocess.run([sys.executable,script],cwd=d,text=True,stdout=subprocess.PIPE,check=True)
    print(cp.stdout if script!='scalar.py' else '\n'.join(cp.stdout.splitlines()[:5]))
    if script=='scalar.py': assert cp.stdout.count('failed uniform R')==42
assert len((d/"changes.csv").read_text().splitlines())==23
print('All recorded checks passed.')
