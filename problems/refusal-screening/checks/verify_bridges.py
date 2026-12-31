"""Rebuild the finite checks from a clean standard-library-only copy.
Does not regenerate files in the original folder. Run without -O.
"""
import subprocess,sys,hashlib,tempfile,shutil
from pathlib import Path

def main():
    if not __debug__:raise RuntimeError('Use python without -O')
    R=Path(__file__).resolve().parents[1]
    jobs=['ordered_check','last_batch','clebsch','clebsch_lower','clebsch_dual','clebsch_policy','clebsch_play --verify']
    def sha(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()
    with tempfile.TemporaryDirectory(prefix='ord-audit-') as d:
        W=Path(d)
        for k in ['checks','examples']:(W/k).mkdir()
        for f in ['oracle','hamming']+[q.split()[0] for q in jobs]:
            p=R/'checks'/(f+'.py')
            shutil.copy(p,W/'checks'/p.name)
            print(sha(p),p.name)
        for filename in ['十六核心志愿.csv','十六核心课题.csv','十六核心证书.json','第二批名单.csv']:
            src=R/'examples'/filename
            shutil.copy(src,W/'examples'/src.name)
            print(sha(src),filename)
        for job in jobs:
            name,*args=job.split()
            print('Running',job,flush=True)
            report=subprocess.check_output([sys.executable,'-B','-S','-X','utf8',name+'.py',*args],cwd=W/'checks',encoding='utf8')
            print(report.rstrip(),flush=True)
        print('Clean-copy ordered-bridge audit passed.',flush=True)
if __name__=='__main__':main()
