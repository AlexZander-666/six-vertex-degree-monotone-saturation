"""Run from Lean/. Emit the type and axiom audit or check its output."""
from pathlib import Path
import re
import sys
names=[]
for mod in Path('modules.txt').read_text().splitlines():
    ns=[]
    for line in Path(mod.replace('.','/')+'.lean').read_text().splitlines():
        if line.startswith('namespace '):
            ns.append(line.split()[1])
        if line.startswith('end '):
            assert ns.pop()==line.split()[1]
        match=re.match(r'^(?:@\[simp\] )?(?:noncomputable )?(?:theorem|def|abbrev|structure) (\S+)',line)
        if match:
            names.append('.'.join(ns+[match[1]]))
    assert not ns
assert len(set(names))==len(names) and len(names)>400 and 'Original54.solution' in names
if len(sys.argv)==1:
    print('import Sat54')
    for n in names:
        print('#check '+n+'\n#print axioms '+n)
    print('''example : Original54.question := Original54.solution
example : Sat54.Target := Sat54.main
example : Sat54.Exact 8 12 := Sat54.exact8 0
example : Sat54.Exact 16 21 := Sat54.exact4 1 (by decide)
example : Sat54.Exact 20 27 := Sat54.exact8 1
example : Sat54.Exact 28 36 := Sat54.exact4 2 (by decide)''')
else:
    log=Path(sys.argv[1]).read_text()
    assert 'error:' not in log
    found=re.findall(r"^'([^\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])\s*$",log,re.M)
    assert names==[n for n,a in found],set(names).symmetric_difference(n for n,a in found)
    for n,ax in found:
        assert not ax or set(a.strip() for a in ax.split(','))<={'propext','Classical.choice','Quot.sound'},(n,ax)
    print('Verified declaration reports:',len(names))
