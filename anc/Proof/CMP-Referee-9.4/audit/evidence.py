"""Consistency checks on the packaged files and transcripts, without running Lean."""
import csv
from pathlib import Path
import re
import hashlib
import sys

if not __debug__:
    sys.exit("Run with assertions enabled")
A = Path(__file__).resolve().parent
R = A.parent
E = R/'evidence'
V = R/'CMP-Verification-9'

def same(x,y):
    assert x.read_bytes()==y.read_bytes(), (x,y)

def check_hashes(root):
    lines=(root/'SHA256SUMS').read_text().splitlines()
    names=set()
    for row in lines:
        digest,file=row.split('  ',1)
        assert file not in names
        names.add(file)
        p=root/file
        assert hashlib.sha256(p.read_bytes()).hexdigest()==digest,p
    print(f'{root.name} · {len(names)} files match the manifest.')
    return names

def reports(log,names):
    lines=log.read_text().splitlines()
    assert not any('error:' in l or 'warning:' in l for l in lines)
    printed=[s[1:s.rfind("'")] for s in lines if s.startswith("'")]
    assert set(printed)==set(names) and len(printed)==len(names),(log,set(printed)^set(names))
    for line in lines:
        if line.startswith("'"):
            assert line.endswith("depends on axioms: [propext, Classical.choice, Quot.sound]"),line
    print(f'{log.name} · {len(printed)} axiom reports match.')

def main():
    all_files=check_hashes(R)
    assert len(all_files)==272
    assert sum(s.endswith(".lean") for s in all_files)==194
    old=check_hashes(V)
    assert len(old)==176
    same(E/'fresh-log.txt',V/'lean/verification-log.txt')
    same(E/'expanded-log.txt',V/'inspect/Statements-log.txt')
    same(E/'quick-log.txt',V/'checks-log.txt')
    same(E/'diagnostic/checks-log.txt',V/'checks-log.txt')
    same(E/'diagnostic/manifest-log.txt',E/'manifest-log.txt')
    assert {s.removesuffix(': OK') for s in (E/'manifest-log.txt').read_text().splitlines()}==old
    def cert(p):
        return [re.sub(r'; [\d.]+ s$','',s) for s in p.read_text().splitlines() if s!='identical']
    assert cert(E/'diagnostic/cert-log.txt')==cert(V/'finite/replay-log.txt')
    print('Fresh Lean, statement, arithmetic and normalized timing logs agree.')
    # The original check.py independently checks every name in the original 771.
    proof_files=[p for p in A.rglob('*.lean') if p.name not in ('KernelAudit.lean','Replay.lean','ReplayHL.lean')]
    for p in proof_files:
        code=re.sub(r'--.*','',re.sub(r'/-.*?-/','',p.read_text(),flags=re.S))
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',code),p
    main_names=['CMP9.'+x for x in ('cmp','all_hermite','critical_length','interpolation_theorem')]
    for source,log in [('Surface.lean','surface-log.txt'),('Wronskian.lean','wronskian-log.txt')]:
        names=re.findall(r'^#print axioms (\S+)',(A/source).read_text(),re.M)
        reports(E/log,names)
        if log=='surface-log.txt':
            assert set(main_names+['Sharp.maximum','Referee.critical_length_thm']).issubset(names)
        else:
            assert 'Referee.first_wronskian' in names
    modules=[s[9:-5] for s in (E/'fresh-log.txt').read_text().splitlines() if s.startswith('Checking ')]
    kernel=(E/'kernel-log.txt').read_text()
    results=re.findall(r'^(\w+)\.olean  checked (\d+)  skipped (\d+)$',kernel,re.M)
    assert len(modules)==138
    assert [r[0] for r in results]==modules+['Textbook','GramBridge','Correspondence','Endpoints']
    assert f'Modules 142  checked {sum(int(r[1]) for r in results)}  unsafe/partial skipped {sum(int(r[2]) for r in results)}' in kernel
    recorded=[r[0] for r in results]
    order=(A/'replay-order.txt').read_text().splitlines()
    expected=['CMP-Verification-9/lean/'+n+'.olean' for n in modules]
    expected+=['audit/'+n+'.olean' for n in ('Textbook','GramBridge','Correspondence','Endpoints')]
    assert order==expected and len(set(order))==142
    shell_order=(V/'lean/verify.sh').read_text().split('for file in ')[1].split(';')[0].split()
    assert shell_order==modules and len(set(modules))==138
    direct=set()
    earlier=set()
    core_imports=[]
    for obj,name in zip(order,recorded,strict=True):
        source=(R/obj).with_suffix('.lean')
        assert source.stem==name
        for dep in re.findall(r'^import\s+(\S+)',source.read_text(),re.M):
            if dep.startswith('Mathlib.'):
                direct.add(dep)
            elif dep=='Init':
                core_imports.append(name)
            else:
                assert dep in earlier,(name,dep)
        earlier.add(name)
    deps=(A/'deps.txt').read_text().splitlines()
    assert core_imports==['Caps']
    assert sorted(direct)==deps and len(deps)==32
    assert sum(int(r[1]) for r in results)==2291
    assert sum(int(r[2]) for r in results)==836
    assert kernel.count('Excluded unsafe axiom record ')==13
    assert kernel.count('Repeated identical theorem ')==3
    assert 'Of the skipped records, 13 are unsafe axiom records' in kernel
    expected_heads=main_names+['Referee.'+n for n in
        ('critical_length_thm','gram_iff_free','endpoint_classification','mixed_real_iff',
         'arbitrary_set','realization','all_tail')]
    audited=dict(re.findall(r'^(\S+)  #\[(.*)\]$',kernel,re.M))
    assert set(audited)==set(expected_heads)
    assert all(set(l.split(', '))=={'Quot.sound','propext','Classical.choice'} for l in audited.values())
    print('All 32 direct Mathlib imports, the object order and 11 replay axiom reports agree.')
    print('All 138 original and four additional modules occur in kernel replay order.')
    # Separate auxiliary replay. Its base environment includes Endpoints.
    O=A/'osc'
    order=(O/'order.txt').read_text().splitlines()
    deps=(O/'deps.txt').read_text().splitlines()
    assert len(order)==len(set(order))==17
    assert {x.stem for x in O.glob('*.lean')}==set(order)|{'OscInspect','Replay'}
    earlier=set()
    external=set()
    for name in order:
        src=(O/(name+'.lean')).read_text()
        for dep in re.findall(r'^import\s+(\S+)',src,re.M):
            if dep not in earlier:
                external.add(dep)
        earlier.add(name)
    assert sorted(external)==deps==['Endpoints','Mathlib.RingTheory.Algebraic.Integral','Mathlib.Tactic.FinCases']
    names=re.findall(r'^#print axioms (\S+)',(O/'OscInspect.lean').read_text(),re.M)
    assert len(names)==len(set(names))==25
    reports(E/'osc-log.txt',names)
    kernel=(E/'osc-kernel-log.txt').read_text()
    results=re.findall(r'^(\w+)\.olean  checked (\d+)  skipped (\d+)$',kernel,re.M)
    assert [r[0] for r in results]==order
    assert sum(int(r[1]) for r in results)==389 and sum(int(r[2]) for r in results)==1392
    assert kernel.count('Excluded unsafe axiom record ')==19
    assert 'Modules 17  checked 389  unsafe/partial skipped 1392' in kernel
    assert 'Of the skipped records, 19 are unsafe axiom records' in kernel
    audited=re.findall(r'^(\S+)  #\[(.*)\]$',kernel,re.M)
    assert [x for x,_ in audited]==names
    assert all(set(v.split(', '))=={'Quot.sound','propext','Classical.choice'} for _,v in audited)
    print('17 auxiliary modules, 389 checked declarations and 25 replay reports agree.')
    H=A/'hl'
    order=(H/'order.txt').read_text().splitlines()
    assert len(order)==len(set(order))==6
    assert {p.stem for p in H.glob('*.lean')}==set(order)|{'InspectHL','ReplayHL'}
    imports=set()
    seen=set()
    for n in order:
        imports.update(x for x in re.findall(r'^import (\S+)',(H/(n+'.lean')).read_text(),re.M) if x not in seen)
        seen.add(n)
    assert sorted(imports)==(H/'deps.txt').read_text().splitlines()
    assert {s for s in imports if not s.startswith('Mathlib.')}=={'OscResults'}
    assert len(imports)==13
    names=re.findall(r'^#print axioms (\S+)',(H/'InspectHL.lean').read_text(),re.M)
    assert len(names)==len(set(names))==15
    assert {'HL.transcendental_exp','Osc.noncoincidence_closed','Osc.every_positive_zero'}<=set(names)
    reports(E/'hl-log.txt',names)
    kernel=(E/'hl-kernel-log.txt').read_text()
    results=re.findall(r'^(\w+)\.olean  checked (\d+)  skipped (\d+)$',kernel,re.M)
    assert [r[0] for r in results]==order
    assert sum(int(r[1]) for r in results)==30 and all(r[2]=='0' for r in results)
    assert 'Modules 6  checked 30  unsafe/partial skipped 0' in kernel
    audited=re.findall(r'^(\S+)  #\[(.*)\]$',kernel,re.M)
    assert [x for x,_ in audited]==names
    assert all(set(v.split(', '))=={'Quot.sound','propext','Classical.choice'} for _,v in audited)
    print('Hermite-Lindemann replay agrees on all six modules, 30 declarations and 15 reports.')
    with (E/'blocks.csv').open() as f:
        rows=[{k:int(v) for k,v in row.items()} for row in csv.DictReader(f)]
    assert len(rows)==2451 and sum(r['n'] for r in rows)==17147
    assert all(0<=r['p_at_X']==r['p_at_Y']<r['n'] for r in rows)
    assert sum(r['score_at_X']<r['max_score'] for r in rows)==472
    r=max(rows,key=lambda x:x['score_at_X'])
    assert (r['m'],r['a'],r['b'],r['p_at_X'],r['score_at_X'])==(14,7,7,2,989027444217645939639200)
    assert max(r['max_score'] for r in rows)==990280466770057042817432
    print('All 2,451 local pairs and both score summaries agree.')
    print('This checks recorded evidence only. Use verify.sh to rebuild.')
if __name__=='__main__':
    main()
