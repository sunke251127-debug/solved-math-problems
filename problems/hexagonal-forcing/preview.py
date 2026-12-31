"""Short-turnaround Lean diagnostics on GitHub for unpublished proofs.

This does not replace the proofs in the main workflow. Its inputs may
include previously built dependencies with matching source from a specific
earlier build. All formal results still require the independent, clean
rebuild and kernel replay in the hexagonal-forcing workflow.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
from hashlib import sha256
import fnmatch
import json
import os
import re
import shutil
import subprocess
import sys
import time

job=json.loads(Path('preview.json').read_text())[sys.argv[1]]
NOISE=re.compile(r'\b(sorry|admit|native_decide|axiom)\b')
BASE=Path('formal')
table=BASE/'twelve'
tmp=Path(os.environ['RUNNER_TEMP'])
scratch=tmp/'preview'
scratch.mkdir()
bundle=tmp/'verified'
for script in job.get('search',[]):
    assert script in ('two_hub','single_hub')
    subprocess.run(['python3','-u','-S','code/'+script+'.py','--search'],check=True)
for script in job.get('test',[]):
    assert re.fullmatch('[a-z0-9_]+',script)
    subprocess.run(['python3','-S','code/'+script+'.py'],check=True)
for script in job.get('generate',[]):
    assert re.fullmatch('lean_[a-z0-9_]+',script)
    subprocess.run(['python3','-S','code/'+script+'.py','--write'],check=True)

if sys.argv[1]=='geometry':
    print('Coordinate and generator checks complete.')
    sys.exit(0)

files={x.stem:x.resolve() for d in [BASE,table] for x in d.glob('*.lean')}
roots=set()
for p in job['roots']:
    k=fnmatch.filter(files,p)
    assert k,p
    roots.update(k)
edges={}
def go(n):
    if n not in edges:
        text=files[n].read_text('utf8')
        assert not NOISE.search(text),n
        edges[n]={a for a in re.findall(r'^import (\w+)$',text,re.M) if a!='Mathlib'}
        for k in edges[n]:go(k)
for n in roots:go(n)
lean=Path(subprocess.check_output(['lean','--print-prefix'],cwd=BASE,text=True).strip())/'bin'/'lean'
version=subprocess.check_output([lean,'--version'],text=True).strip()
assert 'version 4.28.0,' in version
print('Preview',len(roots),'roots;',len(edges),'in closure;',version)
lib=(BASE/'.lake/packages/mathlib/.lake/build/lib/lean').resolve()
paths=[d.resolve() for d in sorted((BASE/'.lake/packages').glob('*/.lake/build/lib/lean')) if d.resolve()!=lib]
env=os.environ.copy()
env['PATH']=str(lean.parent)+':'+env['PATH']
env['LEAN_PATH']=':'.join(map(str,[scratch,lib,*paths]))
done=set()
base='73635f3bc883836e657a5ab763fc0104b0ae0be7'
changes=subprocess.check_output(['git','diff','--name-only',base,'--','formal'],text=True)
changed={Path(v).stem for v in changes.splitlines() if v.endswith('.lean')}
for folder in sorted(bundle.iterdir()):
    if not folder.is_dir():continue
    record=json.loads((folder/'manifest.json').read_text('utf8'))
    assert record['part']==folder.name and record['version']==version
    for name,key in record['files'].items():
        assert re.fullmatch(r'[a-zA-Z0-9_]+\.olean',name)
        n=name[:-6]
        if n not in edges or n in changed:continue
        file=folder/name
        assert sha256(file.read_bytes()).hexdigest()==key and n not in done
        os.link(file,scratch/name)
        done.add(n)
# Exclude every dependent of an edited or unavailable module as well.
while True:
    stale={n for n in done if not edges[n]<=done}
    if not stale:break
    for n in stale:(scratch/(n+'.olean')).unlink()
    done-=stale

def heavy(n):return n.startswith(('Surf24','Surf27')) and n.endswith(('Book','End','Mark'))
def compile_one(n):
    start=time.monotonic()
    path=files[n]
    status=subprocess.run([lean,'-j','1','-DElab.async=false','-M','9600' if heavy(n) else '6300','-o',scratch/(n+'.olean'),path.name],
        cwd=path.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    bad=status.returncode!=0 or 'warning:' in status.stdout
    print(n,'PROBLEM' if bad else 'OK',round(time.monotonic()-start,2),
          ('\n'+status.stdout[:12000]) if bad else '')
    return not bad

todo=set(edges)-done
bad=set()
print('Already available',len(done),'must check',len(todo))
print('Backlog',sorted(todo)[:100])
active={}
with ThreadPoolExecutor(max_workers=2) as pool:
    while True:
        ready=sorted([n for n in todo if edges[n]<=done],key=lambda n:(not n.startswith(('GableWay','GableArms','GableCase','GableSeed','GableLetters','GableJoint','ReefWay','ReefThird','ReefBunch','GableTag','GablePair')),n))
        while len(active)<2 and ready and len(bad)<30:
            if active and (heavy(ready[0]) or any(heavy(v) for v in active.values())):break
            n=ready.pop(0)
            todo.remove(n)
            active[pool.submit(compile_one,n)]=n
        if not active:break
        for f in wait(active,return_when=FIRST_COMPLETED).done:
            n=active.pop(f)
            (done if f.result() else bad).add(n)
print('Issues',sorted(bad))
print('Blocked',len(todo),sorted(todo)[:50])
assert not todo and not bad and roots<=done
print('Diagnostic build complete. The release workflow runs clean replay and the declaration audits.')
