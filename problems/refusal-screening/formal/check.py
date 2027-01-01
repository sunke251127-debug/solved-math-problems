"""Lean 4.28.0 with prebuilt Mathlib v4.28.0. No network or installation.
All local olean files are rebuilt in a fresh temporary directory.
"""
from pathlib import Path
import tempfile,os,sys,subprocess,re,argparse,shutil

HERE=Path(__file__).resolve().parent
BASE=Path(os.environ.get("LOCALAPPDATA","."))/"LeanToolchains"
LOCAL=BASE/"lean-4.28.0-windows/bin/lean.exe"
MODULES="Game Upper Lower Sharp Front Order Triple Rounds Sheet Ratio Comb Envelope Universal SuffixGame SuffixLower SuffixUpper RectSys RectRec RectFixed RectCuts RectJoin RectPlay RectCases RectLower RectSeq RectUpper RectBinary RectTools RectTree PairPerm PairBlock PairLoss PairLink PairWeight PairVertex PairSum PairGround PairSharp PairExact PairWalk PairStep PairCount PairStability BatchCore BatchPolicy BatchUnion BatchLimit CubeProduct CubeShift CubeBound CubeLink CubeGame PortCore PortExpose PortGame PortTensor PortPower PortModes PortSphere PortScale HitDual HitGap PlaneTerms PlaneLines PlaneLevels PlaneBound PlanePairs TripleSelect TripleCompress TripleCount TripleBound TripleError TripleCore TripleBuild TripleSharp PackCore PackMove PackWalk PackCount PackSpan ArcReach ArcTrees ArcTriangle ArcQuot SeatRows SeatArcs SeatBound RoutePack RouteRows RoutePair RouteBound RouteHall RouteDisjoint RouteSharp RouteWeave RouteTree RouteGrid RouteCross RoutePeak RouteSupport ArcLimit ArcFault ArcBlock ArcCost ArcParallel CellLabels CellDiagram CellRow CellCost CellGrid CellBudget CellChoose CellProject CellMiddle CellMass CellStairs CellAttain CellMaximum CellDense CellUnconditional TransitionPair TransitionShare TransitionParity TransitionSmall TransitionRoot TransitionMix TransitionSum TransitionPayers ForestPair ForestOrdered ForestCross ForestConstants ForestLift ForestOrder ForestScale ForestChoice ForestEnergy ObserveCore ObserveWeight ObserveFreeze ObserveTwins ObserveReply ObserveLower ObserveScan ObserveSize ObserveTable ObserveContain ObserveGuess ObserveJoint ObserveCovers ObserveFixed TreeCore TreeMask TreePrice TreeCount TreeLower TreeProbe TreeUpper TreeRounds TreeDecide TreeReach TreeTight TreeCube TreeRestrict TreeDelay TreeSchedule TreeTrade MeanLine MeanCell MeanPairs MeanSupport MeanSum MeanMixed MeanFibre MeanSpill MeanExact MeanCoins Audit".split()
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
EXPECTED.update("Screening.Layers."+s for s in "Walk.self Walk.arc Walk.trans Walk.mono Walk.flip Tied.self Tied.swap Tied.trans Tied.delete Roots.iff Roots.idem Roots.flip roots_exist Roots.expand Roots.forest Roots.internal Slim.no_triangle end_cases Slim.inj_side Slim.quarter Roots.step Roots.goes Roots.needed Needed.unique Needed.distinct Needed.no_skip Roots.external Roots.arcs Valid.reduce Seat.three Solo.single Follows.push Follows.tie Solo.tied ArcRows.base ArcRows.rest ArcRows.needed ArcRows.unary shrink_score grow_score Valid.dense Valid.bound Pivotal.witness miss Pack.col in_core Pack.locate core_size pick_core Pack.at_slot Pack.size Pack.extract Pack.min_le Pack.fit Pack.row Pack.rows Rows.avoid Rows.must Rows.diff Rows.sparse Rows.never Rows.solo Rows.at_left Rows.at_right Rows.at_middle Rows.light Rows.valid Pack.zero Pack.one Ends.cut Ends.deficit Ends.assign hop.start hop.finish Ends.link Pack.make Ends.routes Floors.pack Pack.minimum mem_votes Minimum.zero Minimum.one Pivotal.mono pivotal_of all_vote thread weave_cut weave_left weave_right weave_min tree_min tree_middle tree_last tree_full grid_road grid_cut grid_min grid_diag grid_cross grid_full balanced tree_value grid_value Realizes.maximum two_examples exact_zero exact_one Blocks.more Blocks.thin pivotal_iff_irred determines_iff pivotal_iff_protect".split())

def reports(stdout,expected):
    core={"propext","Classical.choice","Quot.sound"}
    pattern=r"^'([^'\n]+)' (?:depends on axioms: \[([^\]\n]*)\]|does not depend on any axioms)$"
    pairs=re.findall(pattern,stdout,re.MULTILINE)
    if len(pairs)!=len(expected) or {name for name,_ in pairs}!=expected:
        raise ValueError("Missing, duplicate or unexpected Lean axiom reports",pairs)
    for name,x in pairs:
        if x and set(x.split(", ")) - core:
            raise ValueError((name,x))
    return len(pairs)

EXPECTED.update("Screening.Layers."+s for s in "Needed.bound directed_grid double_star arc_maximum left_mono replace_walk MinimalKeep.local_need local_minimal self_minimal copy_mem forced_copies replace_faults LocalNeed.blocker blocker_local minimal_iff_cost preserver_cost MinimalKeep.copy_bound Needed.parallel fault_lower".split())
EXPECTED.update("Screening.Cells."+s for s in "sparse_labels post_bound diag_inj diagonal_payment row_charge paid_total pay_differences intersections common_and_difference diagram_le_charge condition_of_degrees grid_row grid_one diagram_insert grid_payment Avoids.reduce contact_budget group_iff support_iff total_groups choose_routes group_forced selection_budget chosen_bound mem_centers select_centers middle_upper middle_degree width_iff mass_pos sum_fee mass_cell mass_total crowd_size prefix_card stairs_route stairs_active stairs_cut stairs_vote stair_center stair_count stair_left stair_right stair_sizes stair_selection stair_nesting stair_condition fixed_end_exact sum_on_support balance_grid dense_budget dense_middle fixed_end_lower dense_fixed_end_exact".split())
EXPECTED.update("Screening.Transition."+s for s in "pair_coarse two_directions one_direction charge_fine large_difference reciprocal split_charge charge_at_two_sets positive_sum weight_budget changes active_cost squares positive_side constants band_compare balanced_odd far_budget opposite enough_for_small small_finish deletion root_exists root_coefficient coefficient_bound linear_range rounding_interval rounded_first rounded_second gain mixed_beats_split sum_dispersion dispersion differences shared_product share_price uniform_price exclusive_capacity".split())
EXPECTED.update("Screening.Forest."+s for s in "remote one_small coarse_adjusted adjusted_large one_bound two_base extend_bound two_bound ordered_local order_square residual low_forces_residual price_extra small_surplus parity_reserve deletion_strict small_component split_product cubic_gap last_gap strict_comparison linear_allowance side_subtotal cost_share unique_isolator private_restored lift_witness overlap rooted sorted_linear centered_energy concentration parameters external_marks optional_count mark_rounding forced_degrees tree_not_optimal one_label need_private classify_external slope_bound tree_order".split())
EXPECTED.update("Screening.Observation."+s for s in "balanced_range mass_witness mass_more mass_drop put_else put_self mass_set majority twin_size twin_weight twin_mass leaf_bound freeze_legal free_step twin_legal twin_step constant_test fixed_step single_step reply price_bound homogeneous_lower scan_length scan_data scan_identifies homogeneous_tight leaf_unique child_separation binary_bound sparse_bound isolation identical_iff first_optional_budget pair_optional_budget code_injective pop_card pop_mass out_weight out_injective containment_limit sized_sparse containment_lower in_population equality_read guess_length guess_size guess_unique critical_tight joint_lower joint_scan joint_637 refusal_cap fill_cap cover_critical cover_short cover_almost_full must_isolate charge_distinct".split())
EXPECTED.update("Screening.TreeTests."+s for s in "insensitive switches test_shape mark_inj count_slots cap_floor agree_elsewhere sensitive_mass pay_delta width_lower simulate_step simulate_max simulate_bound word_iff binary_count residual_count needs_flip state_count to_power sign_bound polarity_bound union_limit relative_lower knows_all single_lower too_small mark_mem probe_cap probe_answer gate_cap gate_answer initial_size initial_cap initial_data finish_size finish_cap final_bit single_upper single_exact flatten two_lower readout_correct two_upper history_bound used_valid used_history strategy_lower impossible read_depth read_limit update_ok read_exact adaptive_exact exact_tradeoff maximal_gap differ_free constant_or_exclude extends_old extends_new drop_one keep_cube box_size box_fits box_member batch_lower probe_inj probes_size probes_valid readFirst_data later_cost later_size later_identity schedule batch_exact".split())
EXPECTED.update("Screening.TreeMean."+s for s in "expansion budget_product below_line short_cell long_cell bits_for_sign bits_both footprint pair_stats support paired_line spare_bits uniform_line sum_line mean_information mean_pure mixed_step strict_spare strict_step mean_mixed clear_answers common_word inner_count knows_pairs cell_size sum_cells sum_paired split_total pristine half_words spare_count by_fibre final_mean uniform_lower first_independent total_upper mean_exact average_coin no_random_saving".split())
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
        count=reports(proc.stdout,EXPECTED)
        print(f"Verified {count} axiom reports, only standard axioms.")
if __name__=="__main__":run()
