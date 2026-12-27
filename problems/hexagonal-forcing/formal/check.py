"""Rebuild every local module in an empty directory, and check the printed axiom sets.
Requires Lean 4.28.0 and a prebuilt mathlib v4.28.0. Does not install or download anything.
"""
import argparse
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
LOCAL = Path(os.environ.get("LOCALAPPDATA", str(Path.home()))) / "LeanToolchains"
DEFAULT_LEAN = LOCAL / "lean-4.28.0-windows" / "bin" / "lean.exe"
NAMES = "Basics Matching Collapse Geometry Switch Colour Panel ApplyPanel Marking BothSides Lower Modules Vary Result Table Data57 Shape57 Graph57 Projection57 Bridge57 Honey Seam Pins Slide Grow Sized Meaning Shell Mesh LocalOrder Moves Tile Insert Cases Actual Band ChainStates Extend Thirteen AllSizes Net CycleCount Grid Orbit Border Flat World OrderMap Extrema Star WorldGraph NoBridge Loads Balance Room Valence Joins FaceEdges FreeSide Masks BalanceCount CapBound WorldGuard Runs WorldRun RunCount Pieces Components Partition RootTree TreeExact Arrange Clique Prune Sector Core Double Coat CoatBound OffsetData ExpandRegion Accounting Facing Sites Four Fold HubGeometry Arm NearOrder SidesOrder Pivot Hourglass LiftTree TreeSides LocalSource JoinPanel DiskLower DiskFlat Exact Asymptotic Enclosing Outside Boundary Direct Variation ExtraPins Balanced SingleArea AreaLimit Long Short NoTriangle Rare Inverse DeepCells LayerEnd LayerLine LayerArea OuterLayer Fringe BuriedGap OuterPrice WheelBase OuterWheel OuterNodes OuterBranches OuterEstimate Branches Charges WeightedLocal Disable AcrossCorner WeightCap SumGaps Standard WeightedRare RankMarks RootSwitch RootGain Tone BillSet ContactCount PayCell OnePay HubPay ToneBound Excess Joint Coupling ReflectGrid ReflectSize Inlet Stretch OffsetBound Offset Chart CoreCycles CoreProjection EndEquality FrontChoices FullHull Prices RimLanes SoftSeam TreeBags Affine ChartRing FrontMarks Overlap Sight TreeHighest TreeSplit EndPair FrontRecur FrontRoot FuseTree LapSize MinorBags RouteBags Symmetry TreeSpanning ZeroArea CodeBits Crescent Fins FrontPoly MinorTest Positions TreeGlue TreeParity Growth MaskOrder PickSides RimModel Window CoreStep CutFace FrontDAG RimParts Rings4 Rings6 Rings8Part0 Rings8Part1 Rings8Part2 Rings8Part3 CellWidth Dock GrowCore MaskedMinimum ClusterWidth Growth4 LocalMinors Obstruction WeakGuard Growth7 Twin Credit CreditMap SixCells EdgeWeight CutBalance Profile Catalogue Deficit ClipBalance Junctions Spread ChartVertex ForkRigidity ChartEdge ClipPaint ChartWidth Partners Sextet ChartMIS OuterCeiling WidthLocal BareWidth SmallCover Spectrum Coding Inertia SmallBlock HallBlock LinkOrder Mass Bending SmallData SpectrumCheck Screen2Part0 Screen3Part0 Screen4Part0 Screen4Part1 Screen4Part2 Screen4Part3 SpecBest2A SpecBest3A SpecBest3B SpecBest3C SpecBest3D SpecBest4A SpecBest4B SpecBest4C SpecBest4D SpecBest4E SpecBest4F SpecBest4G SpecBest4H SpecLine10 SpecLine11 SpecLine12 SpecLine5 SpecLine6 SpecLine7 SpecLine8 SpecLine9 SpecOther3A SpecOther4A SpecOther4B SpecOther4C SpecOther4D SpecOther4E SpecOther4F SpecOther4G SpecOther4H SpecOther4I SpecOther4J SpecOther4K SpecOther4L TabChecks Coverage2 Coverage3 Coverage4 PadShift BandMore FirstTables Ribbon OneMass PanelPorts EndCert Entrance JointMinimum WheelBegin WheelDown WheelHighLong WheelHighShort WheelLowLong WheelLowShort WheelUp EndForce LineStats SmallResult WheelExtra10 WheelExtra12 WheelStep JointTables WidthRange Collision OuterExact ExactWidth TightWidth Audit".split()
EXPECTED = {"Hex."+name for name in "Bipartite.forcing_iff scc_forcing Rim.separators offset_bound terminal_bound Region.budget Panel.apply_switch Boards.switch_bound Certificate.accounting Certificate.strong Certificate.lower Certificate.optimal Modules.exact_count Modules.achievability Modules.chain_size minimum_from_data period first_failure Witness57.disk Witness57.vertices Witness57.diag Witness57.reduction Witness57.threshold Witness57.counterexample Honey.Disk.size Honey.cut Honey.Seam.perfect Honey.required_paste Honey.repeat35 Honey.Ready.threshold Honey.Layout.shell Honey.Mesh.physical Honey.QuotientData.read Honey.Moves.vary Honey.Cases.start3 Honey.Cases.start4 Honey.Cases.start5 Honey.Cases.start6 Honey.Cases.more Honey.build_exact Honey.actual_upper Honey.band_pm Honey.band_one Honey.extend Honey.thirteen Honey.all_sizes Net.Good.count Net.Good.on_cycle Net.Complex.exact_iff OrderLaw.pin_iff Net.root_exists Honey.edge_repr Honey.live_repr Honey.Flat.fill Honey.World.pin_transfer Honey.World.bridgeless Honey.World.trapped Honey.World.end_flat Honey.local_inequality Honey.Guard.bound Honey.World.end_bound Honey.RunsOn.count Honey.World.end_runs Honey.Partition.is_tree Honey.Partition.exact_join Honey.Partition.remaining_flat Honey.World.tree_count Honey.Flat.prune Honey.Flat.expansion Honey.Flat.offset Honey.Sector.valid Honey.World.lower_two Honey.World.port_cover Honey.World.local_source Honey.World.source_sole Honey.World.asTree Honey.Sector.frame Honey.World.Arm.forced Honey.World.Arm.forced_side Honey.World.Arm.throughout Honey.World.through Honey.World.explicit_area Honey.World.stability Honey.World.tight Honey.World.lower Honey.Disk.flat Honey.exact_sizes Honey.is_minimum Honey.formula Honey.main_result Honey.first_counterexample Honey.error_bound Honey.limit Honey.enclosing Honey.Flat.holeFree Honey.HoleFree.flat Honey.no_holes_iff_euler Honey.flat_iff_holeFree Honey.flat_iff_simple Honey.some_maximum Honey.some_witness Honey.forcing_minimum Honey.witness_iff Honey.realizes_iff Honey.answer Honey.graph_minimum Honey.boundary_answer Honey.World.actual_lower Honey.World.actual_tight Honey.World.actual_stability Honey.World.variation Honey.World.variation_ok Honey.World.constant_shift Honey.World.extra_total Honey.World.active_total Honey.World.pin_count Honey.World.has_best Honey.World.one_area_bound Honey.World.one_area_test Honey.World.variation_unique Honey.World.direct_test Honey.World.sharp_iff Region.size_limit Certificate.optimum_slack Certificate.regional_limit Honey.World.area_limit Honey.convex_capacity Honey.Sector.long_penalty Honey.Sector.no_neutral Honey.Sector.all_short Honey.Sector.triple Honey.World.no_triangle Honey.World.contact_one Honey.World.gate_size Honey.World.region_list Honey.World.rare Honey.spectrum Honey.maximum_at Honey.increments Honey.small_values Honey.enclosed_strict Honey.World.terminal_extra Honey.Sector.three_contacts Honey.Sector.expansion_gap Honey.Sector.dark_cost Honey.Sector.dark_positive Certificate.plus_slack Honey.World.outer_stability Honey.outer_bound Honey.all_outer Honey.fringe_min Honey.buried_fringe Honey.Sector.endpoints Honey.Sector.dark_gap Honey.World.outer_price Honey.World.outer_region Honey.World.outer_end Honey.Sector.sides_exact Honey.wheel_only Honey.World.wrapped_end Honey.World.outer_wheel Honey.World.outer_centres Panel.needs_neighbour Honey.World.tight_contacts Honey.World.hub_degree Honey.World.centre_charge Honey.World.side_totals Honey.World.branch_bounds Honey.World.outer_identity Honey.World.outer_estimate Honey.World.outer_two_plain Honey.World.weight_sum Honey.World.side_balance Honey.World.target_sum Honey.World.weighted_pins Honey.World.weighted_test Honey.World.hub_weight Honey.World.weight_bound Honey.World.target_bound Honey.World.shared_hub Honey.World.gaps Honey.World.gap_rule Honey.World.normal_iff Honey.World.weight_pattern Honey.World.optimal_weights Honey.World.mark_gain Honey.World.root_stability Honey.World.strong_stability Honey.World.layer_valid Honey.World.pay_double Honey.World.pay_unique Honey.World.pay_single Honey.World.hub_single Honey.World.region_payment Honey.World.all_payments Honey.World.area_account Honey.World.direct_charge Honey.World.all_hubs Honey.World.gates_charge Honey.World.price_by_excess Honey.World.new_lower Honey.World.white_cost Honey.World.price_interval Honey.World.cap_exact Honey.World.gap_cost Honey.Sector.inner_extent Honey.Sector.contact_bill Honey.Joint.perfect Honey.Joint.size Honey.Joint.need Honey.Joint.white Honey.Reflect.rev_perfect Honey.Reflect.rev_need Honey.Reflect.rev_size Honey.Reflect.holds_two Honey.Reflect.fits Honey.Reflect.outgoing_chain Honey.prescribed_ports Honey.offset_minimum Honey.EndEquality.credit Honey.EndEquality.spike Honey.filled_hull Honey.Sector.saturated Honey.World.twice_seen Honey.Window.forced Honey.Window.side_clear Honey.World.Dock.break_side Honey.World.Dock.small_pair Honey.World.Dock.paid_once Honey.World.zero_limit Honey.World.arity Honey.World.clean_min Honey.World.six_cells Honey.World.edge_sum Honey.World.edge_weight Honey.World.sign_rule Honey.World.cut_formula Honey.World.balance_unique Honey.World.area_debit Honey.World.debit_unique Honey.World.debit_formula Honey.World.profile_ledger prices_exact Honey.World.outer_options Honey.World.optimal_options Honey.World.no_defects Honey.World.initial_areas Honey.World.fork_count Honey.World.fork_leaves Honey.World.extremal_forks Honey.World.linked Honey.World.shared_switch Honey.World.thin_dichotomy Honey.World.few_centres Honey.World.six_split Honey.World.even_leaf Honey.World.outer_ceiling Honey.innerLimit_iff Honey.inner_cap_bound Honey.Chart.point_inj Honey.Chart.perfect Honey.Chart.maximum Honey.Chart.forcing_image Honey.Congruent.pose_iff Honey.Congruent.preserves Honey.Congruent.invariant Honey.Congruent.frequencies Honey.Congruent.max_count Honey.Sector.core_sharp Honey.no_spoil Honey.sharp_step Honey.Grow.move_sound Honey.Grow.advance Honey.Grow.complete Honey.Grow.level7 Honey.Seat.cover Lanes.packed Honey.Sector.arranged Honey.Sector.cells_of_model Honey.World.clip_balanced Honey.World.first_clip Honey.Grow.covered Honey.Grow.hall Honey.Grow.catalogue_of Honey.Grow.coverage2 Honey.Grow.coverage3 Honey.Grow.coverage4 Honey.forcing_of_bins Honey.Coding.inject Honey.Coding.price_iff Honey.Coding.distribution Honey.mass_of_bins Frontier.recurrence Frontier.finish Frontier.open_root Frontier.settles_eq Frontier.Poly.at_add Frontier.Poly.at_delay Frontier.Poly.at_first Frontier.Matrix.step_sound Frontier.Matrix.node_sound Frontier.Matrix.check_all Frontier.Matrix.checked Honey.Links.same_states Honey.QuotientData.represent_both Honey.validate Honey.size_one Honey.J_spec Honey.J_le Honey.Grow.joint_of Honey.Grow.catalogue1 Honey.Grow.catalogue2 Honey.Grow.catalogue3 Honey.Grow.catalogue4 Honey.Grow.first_four Honey.Grow.first_J Honey.Grow.all_joint Honey.Grow.early_rigidity Honey.Grow.identify4 Honey.Grow.twin_pair Honey.Grow.leading_complete Honey.Grow.original57 Honey.Grow.example7 Honey.Grow.J_witnesses Frontier.floor_lower Frontier.payable Frontier.alternative Frontier.weaken_at Frontier.relax Honey.Merge.mobile Honey.Overlap.perfect Honey.Overlap.merge Honey.Overlap.size Honey.QuotientData.bending Honey.QuotientData.port Honey.Ribbon.attach Honey.Ribbon.more Honey.Ribbon.end_at Honey.QuotientData.accommodate Honey.WheelLine.prefix_exists Honey.WheelLine.trail Honey.WheelLine.regular Honey.WheelLine.Extra10.distribution Honey.WheelLine.Extra12.distribution Honey.EndPatch.precise Honey.strict_H Honey.band_witness Honey.band_clear Honey.EndPatch.pad Honey.EndPatch.thick Honey.no_center Honey.extra_ten Honey.extra_twelve Honey.inner_interval Honey.outer_exact Honey.outer_sizes Honey.near_minimum Net.exists_width Net.split_good Net.route_width Net.Good.spanning Net.Good.tree_trivial Net.Good.even_cut Net.Good.chord_routes Honey.pick_sides Honey.BoundaryPick.connected Honey.Flat.parts Honey.RimParts.disjoint Honey.RimParts.congestion Honey.RimParts.local_bound Honey.has_treewidth Honey.width_mono Honey.Flat.width_upper Honey.Congruent.treewidth_eq Net.Subtree.share Net.deepest Net.minor_bound Net.model_bound Honey.LocalMinors.width_ring Honey.LocalMinors.width_triple Honey.LocalMinors.width_wheel Honey.width_two Honey.width_three Honey.width_four Honey.Flat.width_iff Honey.Flat.exact_four Net.HasWidth.glue Honey.Flat.bare Honey.Flat.width_two_iff Honey.Flat.width_three_iff Honey.Flat.core_unique Honey.Flat.core_rank Honey.projected_rank Honey.RimParts.local_projection Honey.Flat.cluster_width Honey.Flat.isolated_width Honey.World.buried_exists Honey.forced_width Honey.width_excess Honey.optimal_width Honey.width_three_all Honey.width_four_all Honey.first_four_width Honey.one_more_width Honey.separated_wheels Honey.tight_width Honey.tight_profile".split()}


def run():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, default=LOCAL/"mathlib4-v4.28.0")
    p.add_argument("--lean", default=str(DEFAULT_LEAN) if DEFAULT_LEAN.is_file() else shutil.which("lean"))
    p.add_argument("--replay", action="store_true",
                   help="After building, also replay Audit and all its imports from an empty kernel environment.")
    p.add_argument("--leanchecker", type=Path, help="Optional path to the Lean 4.28.0 leanchecker binary.")
    args = p.parse_args()
    if not args.lean:
        p.error("Supply --lean and --mathlib, using local v4.28.0 installations.")
    root = args.mathlib.resolve()
    lib = root/".lake"/"build"/"lib"/"lean"
    if not (lib/"Mathlib"/"Data"/"Finset"/"Card.olean").is_file():
        p.error("A prebuilt mathlib v4.28.0 checkout is required. Pass --mathlib PATH.")
    # A standalone mathlib checkout keeps dependencies below its own .lake.
    # In a project created with Lake it instead sits next to them.
    packages = root.parent if root.parent.name == "packages" else root/".lake"/"packages"
    deps = [d for d in sorted(packages.glob("*/.lake/build/lib/lean")) if d != lib]
    version = subprocess.check_output([args.lean, "--version"], encoding="utf-8").strip()
    print(version, flush=True)
    if "version 4.28.0," not in version:
        raise RuntimeError("This proof was checked with Lean 4.28.0.")
    with tempfile.TemporaryDirectory(prefix="hex-minimum-") as d:
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [d,lib,*deps]))
        if (set(NAMES) != {f.stem for f in HERE.glob("*.lean")} or len(set(NAMES)) != len(NAMES)):
            raise RuntimeError("Unexpected module list.")
        # Also check that every module is included in the transitive imports of Audit.
        reached = {"Audit"}
        for name in reversed(NAMES):
            if name not in reached:
                raise RuntimeError(f"Module {name} not imported by Audit.")
            for s in (HERE/(name+".lean")).read_text(encoding="utf-8").splitlines():
                if s.startswith("import ") and s.split()[1] in NAMES:
                    reached.add(s.split()[1])
        print(f"Project sources: {len(NAMES)} modules. Axiom checks: {len(EXPECTED)}.",flush=True)
        for name in NAMES:
            source = HERE/(name+".lean")
            if re.search(r"\b(sorry|admit|native_decide|axiom)\b",source.read_text(encoding="utf-8")):
                raise ValueError(f"Unexpected trusted primitive in {name}")
            args_list = [args.lean, "-j", "1", "-M", "3400", "-o",str(Path(d)/(name+".olean")),source.name]
            r = subprocess.run(args_list, cwd=HERE, env=env, encoding="utf-8",
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(r.stdout, end="", flush=True)
            if r.returncode or "warning:" in r.stdout:
                raise RuntimeError(f"{name}.lean did not pass the clean build.")
            print(source.name, "PASS", flush=True)
        reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", r.stdout)
        no_axioms = re.findall(r"'([^']+)' does not depend on any axioms", r.stdout)
        found = set(no_axioms) | {name for name,_ in reports}
        if found != EXPECTED or len(reports)+len(no_axioms) != len(EXPECTED):
            raise RuntimeError(f"Unexpected theorem list. Difference: {found ^ EXPECTED}")
        for name, axioms in reports:
            if set(axioms.split(", ")) - {"propext","Classical.choice","Quot.sound"}:
                raise RuntimeError(f"Additional axiom found: {name} {axioms}")
        print("Audit PASS. Only the standard axioms appear.", flush=True)
        if args.replay:
            tool = args.leanchecker
            if not tool:
                lean = Path(shutil.which(str(args.lean)) or args.lean)
                tool = lean.with_name("leanchecker"+lean.suffix)
            if not tool.is_file():
                raise FileNotFoundError("Use --leanchecker PATH to give the location of leanchecker.")
            print("Starting full kernel replay of Audit with all imported declarations.", flush=True)
            subprocess.run([str(tool.resolve()), "--fresh", "-v", "Audit"],
                           cwd=HERE, env=env, check=True)
            print("Replay PASS.", flush=True)


if __name__ == "__main__":
    run()
