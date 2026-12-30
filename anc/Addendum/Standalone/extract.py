"""Recreate the finite arithmetic modules from a Paper A lean/ directory."""
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
src = Path(sys.argv[1])
def read(name):
    return (src/(name+'.lean')).read_text()
def piece(name, start, stop):
    raw=read(name)
    a=raw.index(start)
    return raw[a:raw.index(stop,a)].rstrip()+'\n'
def write(name,s):
    (here/(name+'.lean')).write_text(s)
def decl(name,key):
    return next(line for line in read(name).splitlines() if line.startswith('def '+key+' '))+'\n'
s = '''import Std
-- Only Nat and Bool arithmetic. An independent build without Mathlib.
notation "ℕ" => Nat
namespace Audit
''' + decl("Bridge","l")+decl("Bridge","v")+decl("Cardinal","omitAt")
s += '''end Audit
namespace CMP8
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
'''
s+=piece("IntegerShooting","def upperRows","def crossRow")
s+=piece("IntegerShooting","def shoot","theorem upper_bound")
s+=piece("RootTable","def grid","theorem bracket10000")
s+=read("RootTable")[read("RootTable").index('def mult'):]
write("RootTable",s)
for name in ['Caps','CountTable','GapGrid','IntervalTest','TableDone']+[f'TablePiece{i}' for i in range(18)]:
    write(name,read(name))
