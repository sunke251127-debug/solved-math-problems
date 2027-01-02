"""Mathematical verification only. Run in a temporary directory on Python 3.10+."""
from pathlib import Path
import os, tempfile, shutil, subprocess, sys, hashlib
HERE=Path(__file__).resolve().parent
JOBS=("replay rings rounds blocks comb_gap detours exact cross envelope universal "
      "cover transfer tables rectangle five_halves overshoot zero isp2 isp2_integer "
      "isp_examples isp_rigidity isp_rigidity_integer isp_class_audit laminar positive hamming").split()

def launch(cwd, args):
    subprocess.run([sys.executable,'-B','-X','utf8',*args],cwd=cwd,check=True,
        env={**os.environ,'PYTHONOPTIMIZE':'0','PYTHONHASHSEED':'8172'})

def main():
    if not __debug__ or sys.version_info<(3,10):
        raise RuntimeError("Use Python 3.10+ without -O")
    selected=sys.argv[1:] or ['general','bridges','ports','pairs']
    for name in selected:
        if name=='general':
            with tempfile.TemporaryDirectory(prefix='refusal-replay-') as scratch:
                root=Path(scratch)
                for p in HERE.glob('*.py'):shutil.copyfile(p,root/p.name)
                for job in JOBS:
                    print('Running',job,flush=True)
                    launch(root,[job+'.py'])
                ok={}
                for p in (root/'结果').iterdir():
                    ok[p.name]=hashlib.sha256(p.read_bytes().replace(b'\r\n',b'\n')).hexdigest()
                expected={f:h for h,f in (t.split('  ',1) for t in (HERE/'expected.sha256').read_text('utf8').splitlines())}
                failures=sorted(p for p in ok.keys()|expected.keys() if ok.get(p)!=expected.get(p))
                if failures:raise RuntimeError('Unexpected output: '+str(failures))
                print('General proof replay passed,',len(ok),'outputs after normalizing newlines.')
        elif name=='bridges':launch(HERE,['verify_bridges.py'])
        elif name=='ports':launch(HERE,['verify_ports.py'])
        elif name=='pairs':
            launch(HERE,['split_run.py'])
            for job in ('union_check','hit_shadow','exchange_check','sweep_check','flag_check','interpolation_check','capped_check',
                        'capped_profit','capped_integer','cover_graph','layers_check','reach_faults','linear_charge','large_excess','transition','forest','observations','tree_tests','tree_mean','contacts_check','fixed_ends','thin_ends','six_rows','ends_check','ranked_check'):
                launch(HERE,[job+'.py'])
        else:raise ValueError(name)

if __name__=='__main__':main()
