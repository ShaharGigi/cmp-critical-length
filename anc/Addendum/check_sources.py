"""Compare the new audit sources to the archived project, without modifying either."""
from pathlib import Path
import subprocess, sys, tempfile, shutil
root = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without Python -O")
with tempfile.TemporaryDirectory() as temp:
    d=Path(temp)
    p=d/'Standalone'
    p.mkdir()
    orig=root.parent/'Proof/CMP-Referee-9.4/CMP-Verification-9/lean'
    for name in ['Imports','Inertia','Interpolate']:
        assert (root/'Analytic'/(name+'.lean')).read_bytes()==(orig/(name+'.lean')).read_bytes()
    print("3 analytic dependencies match original Lean sources byte for byte.")
    shutil.copyfile(root/'Standalone/extract.py',p/'extract.py')
    subprocess.run([sys.executable, str(p/'extract.py'), str(orig)],check=True)
    names=list(p.glob('*.lean'))
    assert len(names)==24
    for src in names:
        assert src.read_bytes()==(root/'Standalone'/src.name).read_bytes(),src
        if src.name!='RootTable.lean':
            assert src.read_bytes()==(orig/src.name).read_bytes(),src
    print("23 arithmetic modules match byte for byte. Extracted RootTable matches regeneration.")
    subprocess.run([sys.executable,str(root/'make_small.py')],cwd=d,check=True)
    assert (p/'TwoStep.lean').read_bytes()==(root/'Standalone/TwoStep.lean').read_bytes()
    print("TwoStep matches regeneration.")
