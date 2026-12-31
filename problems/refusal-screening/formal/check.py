"""Lean 4.28.0 with prebuilt Mathlib v4.28.0. No network or installation.
All local olean files are rebuilt in a fresh temporary directory.
"""
from pathlib import Path
import tempfile,os,sys,subprocess,re,argparse,shutil

HERE=Path(__file__).resolve().parent
BASE=Path(os.environ.get("LOCALAPPDATA","."))/"LeanToolchains"
LOCAL=BASE/"lean-4.28.0-windows/bin/lean.exe"
MODULES="Game Upper Lower Sharp Front Order Triple Rounds Sheet Ratio Comb Envelope Universal SuffixGame SuffixLower SuffixUpper RectSys RectRec RectFixed RectCuts RectJoin RectPlay RectCases RectLower RectSeq RectUpper RectBinary RectTools RectTree PairPerm PairBlock PairLoss PairLink PairWeight PairVertex PairSum PairGround PairSharp PairExact PairWalk PairStep PairCount PairStability BatchCore BatchPolicy BatchUnion BatchLimit CubeProduct CubeShift CubeBound CubeLink CubeGame PortCore PortExpose PortGame PortTensor PortPower PortModes PortSphere PortScale HitDual HitGap PlaneTerms PlaneLines PlaneLevels PlaneBound PlanePairs TripleSelect TripleCompress TripleCount TripleBound TripleError TripleCore TripleBuild TripleSharp PackCore PackMove PackWalk PackCount PackSpan Audit".split()
EXPECTED={"Screening."+s for s in ("adaptiveUpper adaptiveLower Rows.sharp frontUpper "
    "Front.compile minimax rowsFrontNecessary Order.bound Rounds.normalize Rounds.reverse "
    "Rounds.mixed_bound Rounds.binary oneStatic Ratio.square Ratio.price Comb.lastStep Comb.preLower Envelope.threshold Envelope.zeroExtra "
    "Universal.forceHeavy Universal.noSpeculationGain Suffix.embed Suffix.suffixLower Suffix.suffixUpper Suffix.exactBatches "
    "Rect.single Rect.stronger Rect.project Rect.afterFirst Rect.twoCuts Rect.coverLower Rect.coverUpper Rect.tree Rect.exactCover Rect.symmetricRec Rect.minimaxCover Rect.dual").split()}
EXPECTED.update("Screening."+s for s in "Pairs.countFirst Pairs.countFlag Pairs.Sys.outside Pairs.Sys.hitMany Pairs.Sys.multiplicity Pairs.Sys.loss Pairs.Sys.reachable Pairs.Sys.linkCount Pairs.Sys.point Pairs.Sys.envelope Pairs.Sys.ground Pairs.construct Pairs.exactGround Pairs.Sys.advance Pairs.Sys.walk Pairs.Sys.stability".split())
EXPECTED.update("Screening.BatchTwo."+s for s in "compress residual avoid policy completeOne joint merge budget sharpLead".split())
EXPECTED.update("Screening.Cube."+s for s in "separation noTriple translate sliceBound total farCount clique holes cost Private.num conflict bridge".split())
EXPECTED.update("Screening.Ports."+s for s in "lower expose isolateCost exactly clean viable critical feasible allPaid amount cubic quartic decode choices numbers numbers2 internalModes oneMode twoModes padding sphereSize progression largeMatching cubeScale leads cap transfer".split())
EXPECTED.update("Screening.Hits."+s for s in "thin keepMinimal privateEdge trim onto keepSupp identity pile weighted outside gap".split())
EXPECTED.update("Screening.Plane."+s for s in "Low.extend Low.widen prodX prodY Low.mulX Low.mulY Low.split Low.start Dep.down Dep.mulX Dep.mulY newMark monic pool vanishes truncate Clipped.down mem_marks level_bound count_bound marks_mono missing width_mono relative normalized capacity_pos descend jumps Sep.down density integral inverse_sum capacity_step capacity_mono triangle capacity_formula label_inj root clip_pairs sep_pairs weighted_pairs pack_pairs".split())
EXPECTED.update("Screening.Hits."+s for s in "Cut.inj Cut.cover Cut.union selection mass_pos mass_sum Cut.forced Cut.replace Cut.compress Cut.marks_bound Cut.star starCover Cut.outside_bound compressed_support Minimum.keep Minimum.localize Minimum.sub rank_three base_two below_profile profile_base compare_next rank_three_error capacity_choose mem_eligible card_eligible eligible_mk covers_core core_minimum mem_fan fan_rank Groups.some Groups.minimum Groups.tag Groups.support group_construction profile_lower".split())
EXPECTED.update("Screening.Packing."+s for s in "mem_cone mem_support pos_iff out_zero cone_one cone_add cone_trade pick not_edge Best.saturated shift_support Step.card Step.admissible Step.move Step.drift Step.drops Step.stable Base.at_state Base.begin_at Base.low Base.high Base.unchanged Base.always extension Base.active missed_mem Base.faces Base.petal_size Base.private_petal Base.lower Base.replace Base.smaller spanning".split())
def run():
    if not __debug__:raise RuntimeError("Disable -O")
    p=argparse.ArgumentParser()
    p.add_argument("--lean",default=str(LOCAL) if LOCAL.is_file() else shutil.which("lean"))
    p.add_argument("--mathlib",type=Path,default=BASE/"mathlib4-v4.28.0")
    args=p.parse_args()
    root=args.mathlib.resolve()
    lib=root/".lake/build/lib/lean"
    if not args.lean or not (lib/"Mathlib/Data/Finset/Card.olean").exists():
        p.error("Supply --lean and --mathlib pointing to Lean 4.28 and built Mathlib")
    ver=subprocess.check_output([args.lean,"--version"],encoding="utf8").strip()
    if "version 4.28.0," not in ver: raise RuntimeError(ver)
    print(ver,flush=True)
    with tempfile.TemporaryDirectory(prefix="screening-") as d:
        env=os.environ.copy()
        # Lake places transitive packages next to mathlib in a project,
        # and under mathlib/.lake/packages in a standalone checkout.
        packages=root/".lake/packages"
        if root.parent.name=="packages" and root.parent.parent.name==".lake":
            packages=root.parent
        deps=sorted(p for p in packages.glob("*/.lake/build/lib/lean")
                    if p.is_dir() and p.resolve()!=lib)
        assert len(MODULES)==len(set(MODULES))
        assert set(MODULES)=={p.stem for p in HERE.glob("*.lean")}
        env["LEAN_PATH"]=os.pathsep.join(map(str,[d,lib,*deps]))
        for nm in MODULES:
            fn=nm+".lean"
            src=HERE/fn
            if re.search(r"\b(sorry|axiom|admit|native_decide|unsafe|implemented_by)\b",src.read_text(encoding='utf8')):
                raise ValueError("Disallowed placeholder or trusted step "+fn)
            shutil.copy2(src,Path(d)/fn)
            proc=subprocess.run([args.lean,"-M","3500","-o",nm+".olean",fn],
                cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8")
            print(proc.stdout,end="",flush=True)
            if proc.returncode or 'warning:' in proc.stdout:raise RuntimeError(fn)
            print(fn,"PASS",flush=True)
        pairs=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",proc.stdout)
        assert len(pairs)==len(EXPECTED) and {nm for nm,_ in pairs}==EXPECTED,pairs
        for nm,x in pairs:
            if set(x.split(", ")) - {"propext","Classical.choice","Quot.sound"}:
                raise ValueError((nm,x))
        print(f"Verified {len(pairs)} axiom reports, only standard axioms.")
if __name__=="__main__":run()
