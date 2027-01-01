"""Rebuild all local dependencies needed for the ray extensions, from Lean sources.

No run downloads proof objects for this project. Every build uses a clean
temporary output directory. The only external .oleans are the toolchain,
mathlib and its dependencies. After elaboration leanchecker replays the
combined proof, and the log is checked against the names in the source.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'formal'
EXT = HERE / 'formal'
AUDIT = 'RadialAudit'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def theorem_names(path, source):
    scope = []
    for line in source.splitlines():
        if line.startswith('namespace '):
            scope.append(line.split()[1])
        elif line.startswith('end '):
            require(scope and scope.pop() == line.split()[1], f'Bad namespace in {path}')
        elif line.startswith('theorem '):
            yield '.'.join(scope + [line.split()[1]])
        elif re.match(r'(private |protected )?(lemma |theorem )', line):
            raise ValueError(f'Unexpected theorem header in {path} {line}')
    require(not scope, f'Unclosed namespace in {path}')


def inventory():
    local = {p.stem: p for p in EXT.glob('*.lean')}
    require(local and AUDIT not in local, 'Unexpected local source set')
    seen = {}
    edges = {}
    claims = []
    ready = set()
    for name in local:
        require(not any((d/local[name].name).exists() for d in (BASE, BASE/'twelve')),
                'Name collision ' + name)

    def visit(n):
        if n in seen:
            require(n in ready, 'Cyclic import ' + n)
            return
        if n in local:
            p = local[n]
        else:
            hits = [d/(n+'.lean') for d in (BASE, BASE/'twelve') if (d/(n+'.lean')).is_file()]
            require(len(hits) == 1, f'Unexpected import {n}')
            p, = hits
        seen[n] = p
        source = p.read_text('utf8')
        require(not re.search(r'\b(sorry|admit|native_decide|axiom)\b', source), 'Forbidden token in ' + n)
        if n in local:
            claims.extend(theorem_names(p, source))
        edges[n] = set()
        for line in source.splitlines():
            if line.startswith('import '):
                require(re.fullmatch(r'import [a-zA-Z0-9_.]+', line), 'Bad import in ' + n)
                target = line.split()[1]
                if not target.startswith('Mathlib.'):
                    edges[n].add(target)
                    visit(target)
        ready.add(n)
    for n in sorted(local):
        visit(n)
    top = set(local).difference(*edges.values())
    require(claims and len(set(claims)) == len(claims), 'Duplicate or absent theorems')
    text = ''.join('import '+n+'\n' for n in sorted(top)) + '\n'
    text += ''.join('#print axioms '+name+'\n' for name in sorted(claims))
    print(f'{len(local)} new files, {len(seen)-len(local)} project prerequisites, '
          f'{len(claims)} theorem checks. Audit roots {", ".join(sorted(top))}', flush=True)
    return seen, edges, top, text, set(claims)


def audit(out, wanted):
    entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out)
    pure = re.findall(r"'([^']+)' does not depend on any axioms", out)
    found = set(pure) | {n for n, _ in entries}
    require(found == wanted and len(entries)+len(pure) == len(wanted),
            f'Unexpected claims {found ^ wanted}')
    for name, axioms in entries:
        require(set(axioms.split(', ')) <= ALLOWED, f'Unapproved axiom of {name} {axioms}')
    print('Axiom audit PASS', len(wanted), flush=True)


def build(args):
    files, edges, top, text, claims = inventory()
    if args.plan:
        return
    lean = args.lean.resolve()
    checker = lean.with_name('leanchecker'+lean.suffix)
    require(checker.is_file(), 'Missing leanchecker')
    version = subprocess.check_output([str(lean), '--version'], encoding='utf8').strip()
    require('version 4.28.0,' in version, version)
    print(version, flush=True)
    pkgs = BASE/'.lake/packages'
    libs = sorted(pkgs.glob('*/.lake/build/lib/lean'))
    require(any((lib/'Mathlib/Data/Finset/Card.olean').is_file() for lib in libs),
            'Run bootstrap.sh under formal first')
    with TemporaryDirectory(prefix='hex-radial-') as tmp:
        work = Path(tmp)
        env = os.environ.copy()
        env['PATH'] = os.pathsep.join([str(lean.parent), env.get('PATH', '')])
        env['LEAN_PATH'] = os.pathsep.join(map(str, [work, *libs]))
        files[AUDIT] = work/(AUDIT+'.lean')
        files[AUDIT].write_text(text, encoding='utf8')
        edges[AUDIT] = top

        def memory(n):
            if n == AUDIT:
                return 9400
            if n.startswith(('Rook', 'Radial', 'TrineRow', 'Delta18')):
                return 5650
            return 5900

        def check(n):
            f = files[n]
            cmd = [str(lean), '-j', '1', '-DElab.async=false', '-M', str(memory(n)),
                   '-o', str(work/(n+'.olean')), f.name]
            p = subprocess.run(cmd, cwd=f.parent, env=env, encoding='utf8',
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.stdout:
                print(p.stdout, end='', flush=True)
            require(not p.returncode and 'warning:' not in p.stdout, 'Build failed for '+n)
            if n == AUDIT:
                audit(p.stdout, claims)
            print(n, 'PASS', flush=True)

        active, done = {}, set()
        bulky = {'GroveSum17', 'GroveSum18'}
        todo = sorted(files)
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            while todo or active:
                for n in todo.copy():
                    if len(active) >= args.workers:
                        break
                    # The two largest enumerations are separate kernel computations.
                    if active and (n in bulky or bulky.intersection(active.values())):
                        continue
                    if edges[n] <= done:
                        active[pool.submit(check, n)] = n
                        todo.remove(n)
                require(active, f'Dependency deadlock {todo[:4]}')
                for f in wait(active, return_when=FIRST_COMPLETED).done:
                    f.result()
                    done.add(active.pop(f))
        require(set(files) == done, 'Incomplete closure')
        subprocess.run([str(checker), '--fresh', '-v', AUDIT], check=True, env=env, cwd=BASE)
        print('Fresh kernel replay PASS', flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plan', action='store_true')
    p.add_argument('--lean', type=Path)
    p.add_argument('--workers', type=int, choices=[1, 2], default=2)
    a = p.parse_args()
    if not (a.plan or a.lean):
        p.error('supply --lean path/to/lean or use --plan')
    build(a)
