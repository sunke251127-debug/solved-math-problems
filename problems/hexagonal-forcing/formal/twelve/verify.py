"""Kernel replay for the contact and extremal tables, with optional distribution.

Use 'plan' to check the dependency partition. A core build runs check.py
with --replay --export DIR. Build each part (0 through 14) with 'piece'.
The final 'join' requires all 16 same-source bundles. 'local' builds
everything in one empty directory and uses a single --fresh replay.
All compilation modes need Lean and mathlib 4.28.0, never a network.
"""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import json
import os
import re
import runpy
import shutil
import subprocess

PAGE = Path(__file__).resolve().parent
BASE = PAGE.parent
PROJECT = runpy.run_path(str(BASE/"check.py"))
ROOT = set(PROJECT["NAMES"])
PAGES = 11
PARTS = PAGES+4
SIZE = {10: 60, 11: 157, 12: 411, 13: 1097}
TABLES = [f"Table{n}" for n in SIZE]
GLUE = TABLES + ["Complete6", "ChartJoin", "GeneralJoint", "MomentLaw", "JointWings", "BottomLaw", "StepLaw", "LastAudit"]
PART_NAMES = [f"part{i}" for i in range(PARTS)]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CLAIMS = set("""Hex.Honey.Grow.table10
Hex.Honey.Grow.table11
Hex.Honey.Grow.table12
Hex.Honey.Grow.table13
Hex.Honey.single_six
Hex.Honey.World.six_kind_iff
Hex.Honey.World.six_same
Hex.Honey.World.six_solo_iff
Hex.Honey.World.slim_iff
Hex.Honey.Grow.complete6
Hex.Honey.Grow.N_six
Hex.Honey.Grow.has_six_label
Hex.Honey.Grow.complete_joint6
Hex.Honey.Grow.jointN_six
Hex.Honey.Grow.six_below
Hex.Honey.Grow.slim_catalogue
Hex.Honey.Grow.six_early
Hex.Honey.Grow.six_register
Hex.Honey.Grow.six_no_others
Hex.Honey.Grow.six_early_pair
Hex.Honey.Grow.six_solo_pair
Hex.Honey.J_six
Hex.Honey.T_six
Hex.Honey.joint_six_bins
Hex.Honey.slim_bins
Hex.Honey.six_first_gap
Hex.Honey.N_to_eight
Hex.Honey.J_to_eight
Hex.Honey.jointN_to_eight
Hex.Honey.T_to_eight
Hex.Honey.Grow.gridRun4
Hex.Honey.Grow.gridRun5
Hex.Honey.Grow.gridRun7
Hex.Honey.Grow.gridRun8
Hex.Honey.Grow.gridRun10
Hex.Honey.Grow.cold4n0
Hex.Honey.Grow.cold5n0
Hex.Honey.Grow.cold7n0
Hex.Honey.Grow.cold8n2
Hex.Honey.Grow.cold8n3
Hex.Honey.Grow.cold10n4
Hex.Honey.Grow.high10
Hex.Honey.Grow.high12
Hex.Honey.defect_tables
Hex.Honey.Grow.level13
Hex.Honey.heavy_tables
Hex.Honey.J_all
Hex.Honey.J_formula
Hex.Honey.J_progression
Hex.Honey.J_shift
Hex.Honey.J_9_to_16
Hex.Honey.same_joint_all
Hex.Honey.jointN_growth
Hex.Honey.World.joint_sites
Hex.Honey.World.joint_order
Hex.Honey.World.joint_tiles
Hex.Honey.World.joint_geometry
Hex.Honey.World.no_tiling
Hex.Honey.World.tiling_independent
Hex.Honey.joint_some_matching
Hex.Honey.joint_all_matchings
Hex.Honey.World.defect_gap
Hex.Honey.World.defect_vector
Hex.Honey.World.near_optimum
Hex.Honey.word_law
Hex.Honey.joint_words
Hex.Honey.joint_realization
Hex.Honey.joint_decode
Hex.Honey.joint_classify
Hex.Honey.joint_labels
Hex.Honey.joint_moments
Hex.Honey.joint_support
Hex.Honey.joint_top
Hex.Honey.joint_enlarge
Hex.Honey.joint_spectral_range
Hex.Honey.T_all
Hex.Honey.T_formula
Hex.Honey.T_nine_to_eighteen
Hex.Honey.joint_mean_count
Hex.Honey.joint_fibre
Hex.Honey.joint_fibre_values
Hex.Honey.joint_fibre_max
Hex.Honey.mean_fails_iff
Hex.Honey.four_way_iff
Hex.Honey.first_failures
Hex.Honey.joint_pair17
Hex.Honey.joint_mean_histogram
Hex.Honey.joint_gaps
Hex.Honey.second_moment_separation
Hex.Honey.minimum_gap_17
Hex.Honey.twenty_six_histogram
Hex.Honey.Grow.group53_ok
Hex.Honey.Grow.group53_sizes
Hex.Honey.Grow.group44_ok
Hex.Honey.Grow.group44_sizes
Hex.Honey.Grow.unique9
Hex.Honey.Grow.group63_ok
Hex.Honey.Grow.group63_sizes
Hex.Honey.Grow.group54_ok
Hex.Honey.Grow.group54_sizes
Hex.Honey.Grow.unique10
Hex.Honey.Grow.nine_bands
Hex.Honey.Grow.ten_bands
Hex.Honey.Grow.complete_joint9
Hex.Honey.Grow.complete_joint10
Hex.Honey.Grow.multiplicities9
Hex.Honey.Grow.multiplicities10
Hex.Honey.Grow.spectra9
Hex.Honey.Grow.spectra10
Hex.Honey.World.price_pair_iff
Hex.Honey.World.assembly9
Hex.Honey.World.assembly10
Hex.Honey.jointN_nine_ten
Hex.Honey.jointN_to_ten
Hex.Honey.joint_bottom
Hex.Honey.joint_bottom_count
Hex.Honey.joint_bottom_small
Hex.Honey.joint_bottom_decode
Hex.Honey.joint_bottom_valid
Hex.Honey.joint_bottom_exact
Hex.Honey.joint_bottom_ends
Hex.Honey.joint_bottom_central
Hex.Honey.joint_bottom_peak
Hex.Honey.joint_gap_empty
Hex.Honey.joint_gap
Hex.Honey.joint_gap_number
Hex.Honey.joint_gap_classification
Hex.Honey.joint_closest
Hex.Honey.joint_robust
Hex.Honey.joint_approximate
Hex.Honey.gap17_sharp
Hex.Honey.closest18""".split())


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def flat(n):
    return "Case13x" if n == 13 else f"Extend{n}x"


def distribution():
    # All batches are disjoint. The shift packs the three short
    # batches of level 10 next to the eight of level 11.
    owners = {name: set() for name in PART_NAMES}
    groups = {name: [] for name in PART_NAMES}
    for n, size in SIZE.items():
        for j in range((size+19)//20):
            tag = PART_NAMES[(j + (3 if n == 11 else 0)) % PAGES]
            batch = f"Batch{n}x{j}"
            groups[tag].append(batch)
            owners[tag].add(batch)
            owners[tag].update(flat(n)+str(i) for i in range(20*j,min(20*j+20,size)))
    # Three further disjoint closures cover the geometry and mass certificates.
    # Give each row an owner explicitly so a missing page cannot go unnoticed.
    def chart(tag, prefix, count):
        owners[tag].update(f"{prefix}x{i}" for i in range(count))

    for q, length, batches, joins, poses in [
        (4,6,1,1,3), (5,3,1,3,3), (7,48,4,82,34), (8,20,2,4,0),
        (10,182,16,60,0)
    ]:
        tag = PART_NAMES[PAGES + int(q==10)]
        headers = [f"ColdProof{q}", f"GridRun{q}"]
        groups[tag].extend(headers)
        owners[tag].update(headers+[f"Grid{q}"])
        chart(tag, f"ColdChart{q}", length)
        chart(tag, f"ColdProof{q}", batches)
        chart(tag, f"Poses{q}", poses)
        chart(tag, ("LooseRim" if poses else "RimCase")+str(q), joins)
    for q, length in [(10,29),(12,128)]:
        tag = PART_NAMES[PAGES+2]
        root = f"HighProof{q}"
        groups[tag].append(root)
        owners[tag].add(root)
        chart(tag, root, (length+9)//10)
        chart(tag, f"PeakChartBig{q}", length)
    # The two-wing tables have no cross-import from another part.
    tag = PART_NAMES[PAGES+3]
    groups[tag].extend(["WingGroups9", "WingGroups10"])
    owners[tag].update("""
Caps3g2 Caps4g12 Caps4g15 Caps4g21 Caps4g30 Caps4g33 Caps4g6 Caps5g36 Caps5g38 Caps5g40
Caps5g42 Caps5g44 Caps5g46 Caps5g48 Caps5g50 Caps5g52 Caps5g61 Caps5g65 Caps5g67 Caps5g69
Caps5g71 Caps5g91 Caps5g93 Caps5g95 Caps5g99 Caps6g116 Caps6g117 Caps6g118 Caps6g119 Caps6g120
Caps6g121 Caps6g122 Caps6g123 Caps6g124 Caps6g125 Caps6g126 Caps6g127 Caps6g128 Caps6g129
Caps6g130 Caps6g131 Caps6g132 Caps6g133 Caps6g134 Caps6g135 Caps6g136 Caps6g137 Caps6g138
Caps6g139 Caps6g140 Caps6g141 Caps6g142 Caps6g143 Caps6g144 Caps6g145 Caps6g146 Caps6g147
Caps6g148 Caps6g149 Caps6g150 Caps6g151 Caps6g152 Caps6g153 Caps6g154 Caps6g155 Caps6g156
Caps6g157 Caps6g158 Caps6g159 Caps6g160 Caps6g161 Caps6g162 Caps6g163 Caps6g164 Caps6g165
Caps6g166 Caps6g167 Caps6g168 Caps6g169 Caps6g170 Caps6g171 Caps6g172 Caps6g192 Caps6g193
Caps6g194 Caps6g195 Caps6g199 Caps6g202 Caps6g203 Caps6g206 Caps6g207 Caps6g208 Caps6g212
Caps6g213 Caps6g214 Caps6g215 Caps6g217 Caps6g218 Caps6g219 Caps6g220 Caps6g221 Caps6g222
Caps6g223 Caps6g224 Caps6g225 Caps6g226 Caps6g227 Caps6g228 Caps6g229 Caps6g230 Caps6g290
Caps6g291 Caps6g292 Caps6g293 Caps6g294 Caps6g295 Caps6g296 Caps6g297 Caps6g298 Caps6g299
Caps6g300 Caps6g301 Caps6g302 Caps6g303 Caps6g304 Caps6g305 Caps6g306 Caps6g307 Caps6g312
Caps6g313 Caps6g314 Caps6g316 Caps6g317 Caps6g320 Caps6g325 Caps6g326 Caps6g327 Caps6g332
BitsWing54BG0 BitsWing54BG1 BitsWing54BG2 BitsWing54BG3 BitsWing54BG4 BitsWing54CG0
BitsWing54CG1 BitsWing54CG2 BitsWing54CG3 BitsWing63BG0 BitsWing63BG1 BitsWing63BG2
BitsWing63BG3 BitsWing63BG4 BitsWing63CG0 BitsWing63CG1 BitsWing63CG2 BitsWing63CG3 Case44B
Case44C Case53B Case53C Case54B Case54C Case63B Case63C Marks44B Marks44C Marks53B Marks53C
Marks54B Marks54C Marks63B Marks63C Plate3B Plate3Bx0 Plate3C Plate3Cx0 Plate4A Plate4Ax0
Plate4Ax10 Plate4B Plate4Bx0 Plate4Bx10 Plate4C Plate4Cx0 Plate4Cx10 Plate5A Plate5Ax0
Plate5Ax16 Plate5Ax24 Plate5Ax32 Plate5Ax8 Plate6A Plate6Ax0 Plate6Ax104 Plate6Ax112 Plate6Ax16
Plate6Ax24 Plate6Ax32 Plate6Ax40 Plate6Ax48 Plate6Ax56 Plate6Ax64 Plate6Ax72 Plate6Ax8
Plate6Ax80 Plate6Ax88 Plate6Ax96 WingGroups9 WingGroups10
""".split())
    return owners, groups


OWN, GROUPS = distribution()
PAYLOAD = set.union(*OWN.values())
EXTRA = PAYLOAD | set(GLUE)


def closure(roots, edges):
    reach = set(roots)
    while True:
        missing = {j for m in reach for j in edges[m]}-reach
        if not missing:
            return reach
        reach.update(missing)


def inventory():
    files = {p.stem: p for p in BASE.glob("*.lean")}
    require(set(files) == ROOT, f"Unexpected core files {set(files) ^ ROOT}")
    pages = {p.stem: p for p in PAGE.glob("*.lean")}
    require(set(pages) == EXTRA, f"Unexpected table files {set(pages) ^ EXTRA}")
    require(not ROOT & EXTRA and sum(map(len, OWN.values())) == len(PAYLOAD),
            "Overlapping bundles")
    files.update(pages)
    edges = {}
    digest = sha256()
    def record(path):
        data = path.read_bytes()
        digest.update(path.relative_to(BASE).as_posix().encode()+b"\0"+sha256(data).digest())
        return data.decode("utf-8")
    for n, f in sorted(files.items()):
        code = record(f)
        require(not re.search(r"\b(sorry|admit|native_decide|axiom)\b",code), f"Invalid source {n}")
        edges[n] = set()
        for s in code.splitlines():
            if not s.startswith("import "):
                continue
            require(re.fullmatch(r"import [a-zA-Z0-9_.]+", s), f"Unexpected import line in {n}: {s}")
            k = s.split()[1]
            if not k.startswith("Mathlib."):
                require(k in files, f"Unknown import {k} in {n}")
                edges[n].add(k)
    for file in [BASE/"check.py",PAGE/"verify.py",BASE/"lean-toolchain",
                 BASE/"lakefile.toml", BASE/"lake-manifest.json"]:
        record(file)
    require(closure(["Audit"], edges) == ROOT, "Incomplete core audit")
    final_scope = closure(["LastAudit"], edges)
    require(EXTRA <= final_scope, "A certificate module is not imported by LastAudit")
    for tag, batch in GROUPS.items():
        reached = closure(batch, edges) - ROOT
        require(reached == OWN[tag], f"Wrong imports in {tag}: {reached ^ OWN[tag]}")
    require(not (set(GLUE) & PAYLOAD), "Unexpected overlap in final modules")
    print(f"{len(ROOT)} core modules, {len(PAYLOAD)} table pieces, {len(GLUE)} joining modules.")
    print("Source digest", digest.hexdigest(), flush=True)
    return files, edges, digest.hexdigest(), dict(OWN, core=final_scope & ROOT)


def sha_file(f):
    with f.open("rb") as stream:
        return sha256(stream.read()).hexdigest()


def manifest(folder, tag, wanted, source, version):
    paths = {n+".olean" for n in wanted}
    require({p.name for p in folder.iterdir()} - {"manifest.json"} == paths,
            f"Wrong contents in {tag}")
    out = {"version": version, "source": source, "part": tag, "files": {}}
    for name in sorted(paths):
        p = folder/name
        require(p.is_file() and not p.is_symlink(), f"Invalid file {name}")
        out["files"][name] = sha_file(p)
    return out


def save(work, output, tag, wanted, source, version):
    require(not output.exists(), f"Refusing to replace {output}")
    output.mkdir(parents=True)
    for name in sorted(wanted):
        shutil.copyfile(work/(name+".olean"), output/(name+".olean"))
    info = manifest(output, tag, wanted, source, version)
    (output/"manifest.json").write_text(json.dumps(info,sort_keys=True,indent=1)+"\n",encoding="utf-8")
    print("Sealed",tag,len(wanted),"modules after replay.",flush=True)


def export_core(work, output, version):
    _, _, source, bundles = inventory()
    save(work, output, "core", bundles["core"], source, version)


def receive(source, version, bundles, parent, work):
    for tag, wanted in bundles.items():
        folder = parent/tag
        require(folder.is_dir() and not folder.is_symlink(), f"Missing part {tag}")
        sealed = folder/"manifest.json"
        require(sealed.is_file() and not sealed.is_symlink(), f"Missing manifest {tag}")
        expected = json.loads(sealed.read_text(encoding="utf-8"))
        require(manifest(folder, tag, wanted, source, version) == expected,
                f"Digest or toolchain mismatch in {tag}")
        for name in sorted(wanted):
            path = work/(name+".olean")
            require(not path.exists(), f"Repeated import {name}")
            shutil.copyfile(folder/path.name, path)
        print("Verified",tag,len(wanted),"modules.",flush=True)


def audit(log, claims):
    entries = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
    pure = re.findall(r"'([^']+)' does not depend on any axioms", log)
    checked = set(pure) | {n for n,_ in entries}
    require(checked == claims and len(entries)+len(pure) == len(claims),
            f"Unexpected audit entries: {checked ^ claims}")
    for name, values in entries:
        require(set(values.split(", ")) <= ALLOWED, f"Unapproved dependency of {name}: {values}")
    print("Axiom audit PASS.", len(claims), "declarations.", flush=True)


def run():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=["plan", "piece", "join", "local"])
    p.add_argument("--part",type=int,choices=range(PARTS))
    p.add_argument("--bundles",type=Path,help="Parent of core, part0, ..., part14")
    p.add_argument("--mathlib",type=Path,default=PROJECT["LOCAL"]/"mathlib4-v4.28.0")
    tool = PROJECT["DEFAULT_LEAN"]
    p.add_argument("--lean",default=str(tool) if tool.is_file() else shutil.which("lean"))
    p.add_argument("--leanchecker",type=Path)
    p.add_argument("--workers",type=int,choices=[1,2,3],default=1)
    args = p.parse_args()
    files, edges, source, bundles = inventory()
    if args.mode == "plan":
        for tag in PART_NAMES:
            size = len(closure(GROUPS[tag], edges))
            print(tag, len(OWN[tag]), "owned,", size, "including dependencies")
        print("Core exports",len(bundles["core"]),"modules. Final declarations",len(CLAIMS))
        return
    if args.mode in ("piece", "join") and not args.bundles:
        p.error("Supply --bundles PATH")
    if args.mode == "piece" and args.part is None:
        p.error("Supply --part N")
    if not args.lean:
        p.error("Provide --lean and --mathlib for a pinned Lean installation")
    lean = Path(shutil.which(str(args.lean)) or args.lean).resolve()
    checker = (args.leanchecker or lean.with_name("leanchecker"+lean.suffix)).resolve()
    require(checker.is_file(),"Expected leanchecker next to lean, or use --leanchecker")
    version = subprocess.check_output([str(lean),"--version"],encoding="utf-8").strip()
    require("version 4.28.0," in version, f"Unexpected Lean version {version}")
    print(version)
    root = args.mathlib.resolve()
    lib = root/".lake"/"build"/"lib"/"lean"
    require((lib/"Mathlib"/"Data"/"Finset"/"Card.olean").is_file(), "Expected mathlib 4.28.0 cache")
    pkgs = root.parent if root.parent.name=="packages" else root/".lake"/"packages"
    paths = [d for d in sorted(pkgs.glob("*/.lake/build/lib/lean")) if d!=lib]
    with TemporaryDirectory(prefix="hex-twelve-") as tmp:
        work = Path(tmp)
        env = os.environ.copy()
        # leanchecker calls lean --print-prefix via PATH, including during
        # fresh replay from a temporary directory outside the elan project.
        env["PATH"] = os.pathsep.join([str(lean.parent),env.get("PATH","")])
        env["LEAN_PATH"] = os.pathsep.join(map(str,[work,lib,*paths]))
        def memory(n):
            if n.startswith("Case13x"):
                return 5600
            if n.startswith("Extend"):
                return 4000
            if n.startswith(("RimCase","LooseRim","ColdChart","PeakChart","GridRun")):
                return 3950
            if n in GLUE:
                return 6400
            return PROJECT["memory"](n)

        def compile_one(n):
            f = files[n]
            r = subprocess.run([str(lean),"-j","1","-M",str(memory(n)),"-o",
                                str(work/(n+".olean")),f.name],
                               cwd=f.parent,env=env,encoding="utf-8",stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
            print(r.stdout,end="",flush=True)
            require(not r.returncode and "warning:" not in r.stdout,f"Build failed for {n}")
            if n in ("Audit","LastAudit"):
                audit(r.stdout,PROJECT["EXPECTED"] if n=="Audit" else CLAIMS)
            print(f.name, "PASS", flush=True)

        def build(wanted):
            order = sorted(wanted, key=lambda n:(n in ["Audit","LastAudit"],n not in ROOT,n))
            active, done, budget = {}, set(), 12000
            with ThreadPoolExecutor(max_workers=args.workers) as pool:
                while order or active:
                    for n in order.copy():
                        if len(active)>=args.workers:
                            break
                        if memory(n)<=budget and edges[n] <= done:
                            order.remove(n)
                            active[pool.submit(compile_one,n)] = n
                            budget -= memory(n)
                    require(active,f"Missing or cyclic imports at {order[:3]}")
                    for f in wait(active,return_when=FIRST_COMPLETED).done:
                        f.result()
                        n = active.pop(f)
                        done.add(n)
                        budget += memory(n)
            require(done==wanted,"Incomplete build")

        def replay(n, fresh):
            cmd = [str(checker)] + (["--fresh"] if fresh else []) + ["-v",n]
            subprocess.run(cmd,cwd=BASE,env=env,check=True)
            print("Replay PASS.",n,flush=True)

        def fresh_replay(modules):
            label = "ReplayCheck"
            files[label] = work/(label+".lean")
            files[label].write_text("".join(f"import {n}\n" for n in modules),encoding="utf-8")
            compile_one(label)
            replay(label, True)

        if args.mode=="local":
            build(set(files))
            fresh_replay(["Audit","LastAudit"])
        elif args.mode=="piece":
            tag = PART_NAMES[args.part]
            build(closure(GROUPS[tag], edges))
            fresh_replay(GROUPS[tag])
            save(work,args.bundles/tag,tag,bundles[tag],source,version)
        else:
            receive(source,version,bundles,args.bundles,work)
            for n in GLUE:
                require(all((work/(d+".olean")).is_file() for d in edges[n]),"Missing import for "+n)
                compile_one(n)
                # The earlier jobs already replayed every import from scratch.
                # Replay just the new declarations, sequentially to cap memory.
                replay(n, False)
            print("Complete catalogue, secondary optimum and inverse theorem PASS.", flush=True)


if __name__=="__main__":
    run()
