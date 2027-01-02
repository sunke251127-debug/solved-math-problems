"""Lean 4.28.0 with prebuilt Mathlib v4.28.0. No network or installation.
All local olean files are rebuilt in a fresh temporary directory.
"""
from pathlib import Path
import tempfile,os,sys,subprocess,re,argparse,shutil

HERE=Path(__file__).resolve().parent
BASE=Path(os.environ.get("LOCALAPPDATA","."))/"LeanToolchains"
LOCAL=BASE/"lean-4.28.0-windows/bin/lean.exe"

def module_order():
    """Lake and the clean, one-file-at-a-time audit share the same source list."""
    cfg = (HERE / "lakefile.toml").read_text(encoding="utf8")
    if sys.version_info >= (3, 11):
        import tomllib
        library, = tomllib.loads(cfg)["lean_lib"]
        assert library["name"] == "Audit"
        modules = library["globs"]
    else:
        # Python 3.10 has no tomllib. The explicit globs array is valid JSON too.
        import json
        entries = re.findall(r"^globs\s*=\s*(\[[^\]]*\])", cfg, re.M)
        array, = entries
        modules = json.loads(array)
    if not modules or modules[-1] != "Audit":
        raise ValueError("The final module must be Audit.")
    return modules


MODULES = module_order()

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
EXPECTED.update("Screening.Split."+s for s in "reduceWitness reduce liftBound twicePairs best_range value_poly value_diff unique_best value_le group_cost profile_eq attained boundary cover_gain three incidence_swap charge_two sum_allot accounting balance finish pair_at primary_win extra_win win_unique claim_win exclusive claim_mass inside_gain outside_gain price_gain both_gains zero_skip positive_bonus chord early_exterior early_room lower_bonus mid_bonus late_bonus relative_primary basic_ratio event_ratio primary_room rates collect portion rate_comparison large_edge bare_price bare_alloc long_room crude_cost long_edge factorization baseline scale_lower strict_local headroom weighted_headroom capped full greatest formula triples_at_three".split())
EXPECTED.update("Screening.Split.Ordering."+s for s in "rate_pos size_pos size_formula average constant mono integrate skipped after retain_step project pool_size pool_pos split_first hit_yes hit_no hit_nonneg hit_le early_here early_lost early_skip early_same local_first local_both first_rec unif_one single both_drop swap_both both_rec smaller unif_two root_sum root_mono root_constant span_card span_flip erase_card erase_gaps erase_out level_drop level_at endpoint pool_reduce follow weighted_pair skipped_root root_partition price_inside price_outside primary_formula award_pair atom mass paid_primary patch_eq adjacent distinct other_side by_nbr degree patch_size nearby degree_le leaders_card serial_first local_serial serial_formula member_leader arena_cover arena_edge arena_length arena_extra arena_bound two_factors price_order arena_price missing_in missing_out inside_charge outside_charge fresh cost_data extra_sum primary_local allocation oriented witness_floor degree_cap sum_fraction margin_eq price_clean row_cost edge_margin filled_adj filled_eq universal choose_tests count_filled filled_exact minimum_bound hit_as_pairs reassign minimum_cover change_cost one_per_pair tiny_cover gain_chain prescribed upper exact_value".split())
EXPECTED.update("Screening.Split.Recovery."+s for s in "miss_pair spoke_ne missed_points proposed_size forced_proposal two_points classify exclusive tagged_pass necessary_proposal transfer between_min between_rank between_pass proposal_min minimum_minimal omit_min minimal_eq small_list covers_fan fibre_size fibre_disjoint fibre_away extract between_size sufficient necessary rigid_iff window_rigid classification certified minima core read_group".split())
EXPECTED.update("Screening.Split.Three."+s for s in "gain_comm gain_of_sub no_gain gain_cases rebate_sub special_sub special_swap correction_swap correction_turn two_unions union_rotate union_switch triple_card envelope Labels.left Labels.mid Labels.right Labels.size Labels.swap Labels.turn forced no_other force_row row_rest one_extra both_extra save_row abs_gain path both_rebates one single triangle tick_bound booked no_rebate one_rebate union_rebate all_rebates inside exterior internal split_graph total_nonneg total_union column_sum inside_sum six_sum decompose basic_swap basic_turn chain comparable baseline empty_turn single_outside private_bound exceptional no_edges empty_bound one_bound path_bound complete_bound dichotomy graph upper exact_value equal_rows full_rows triangle_tight prescribed".split())
EXPECTED.update("Screening.Split.Wide."+s for s in "first_term compare_line compare_arc cap both adjust narrow broad square gap symmetric_gap curve_eq rounding maximum total_max adjacency miss_symm partition missing_right force also_force block cost cross_bd support_cover support_sum diff_id one_inner inner crossing_bound basic_bounds distributed one_outer outer nonpos present absent_strict by_row twice all_adj one_row one_ticket total_ticket flip unit double other extra shape prescribed".split())
EXPECTED.update("Screening.Split.High."+s for s in "avg_mul two_formula three_drop three_swap three_formula flip pair_left pos_left no_loop leaf_unique in_omit omit_sub omit_leaf share_le ways_pair mem_ways mem_deck separated primary_live special_live live earlier centre rival tag_unique claim_unit bound_tied twin_bound others atom_limit budget credit_pair patch_both head_bank side_bank pocket_bank combined affine Along.step Along.compare cube_pos at_pos rate_comparison ends cube_mono rate_lower tie_lower heavy_lower wind_lower Panel.lim Panel.high far_cap stem arm_mem vacant_count leaves_in_arm peak_rec peak_eq peak_target full_cover in_supp small_graph extend_cover inflate cut_capped mark_triples absent_cost make_cover as_graph restored initial side_split wind_sum tie_sum leaf_sum account_arm two_credit one_credit Drop.lower outside lost pair_drop star_drop toll_balance Drop.expense has_nbr lost_nbr star_missing star_gone star_toll owner owned pair_gone incident_card isolated large_endpoint source owner_of_empty restriction leaf_owner star_witness leaf_restriction padded regular_data leaf_data sum_load size_of_uniform edge_check equality inductive_step by_induction from_marks uniform_bound high_bound all_cases Frame.square Frame.size_rel Frame.primary frame_scale unit_scale slope_order Scale.Bpos Scale.Apos Scale.compare Scale.fpos Scale.estimate Scale.wind Scale.simple Scale.from_low Scale.endpoint Scale.interpolate tie_test high_four high_eight high_three high_two regular_identity from_pays from_small large_pays passed_pairs passed_leaves Npos quotient c3_cast c3_pos head_floor wind_floor rate_floor min_floor tie_floor heavy_floor one_floor two_floor lift_floor head_linear proxy_floor up_spec band_spec Frame.bounds layer_spec finite_one finite_two two_thirds split_shape extra_large dual factor_three factor_big leaf_identity Room.slack Room.recip Room.head Interval.first Interval.last last_neighbour strong_leaf third_leaf big_leaf tangent line_test light_leaf upper_R has_room leaf_large leaf".split())
EXPECTED.update("Screening.Split.Packet."+s for s in "mask_eq mask_hit clear_clean Clean.step Clean.low drop_count drop_le code_split code_dom Entry.left Entry.right Entry.push check_weights read_loc Small.up word_read Small.add word_mul word_zero cost_mono Span.up Span.add Span.mix mix_len eval_mix code_mix cost_mix code_add cost_add Eval.nonneg Eval.plus Eval.minus Eval.times number_eval atom_eval Eval.lt Eval.le linked plug_back inc_back bump_back Link.plugged Link.increased Link.bumped sound Sends.seed Sends.polynomial raw_sends val_sends gap_eval Eval.isN eval_lo eval_mid picked part positive leaf_good valid layout_exists Layout.parameters Layout.large Layout.eta_lower basic_eta curve_loss Layout.rule Layout.rule_extra large_tax large_loss Ranges.build Setting.htq Setting.low Setting.all Setting.account admissible_arith Setting.fits Side.value scaling gap_to_comp eta_mono fee_identity rule_mono Setting.mono Setting.row_value Setting.bill Setting.price split_at ordered Complete.good all_inputs one_layout Setting.zero_budget prices every_price b10_1 b11_1 b11_2 b11_3 b11_4 b11_5 b11_6 b11_7 b20_1 b20_2 b20_3 b21_1 b21_2 b21_3 b21_4 b21_5 b21_6 b21_7 b21_8 b21_9 b30_1 b30_2 b31_1 b31_2 b31_3 b31_4 b31_5 b31_6 b31_7 b31_8 b31_9 b40_1 b40_2 b40_3 b40_4 b40_5 b41_1 b41_2 b41_3 b41_4 b41_5 b41_6 b41_7 b41_8 b41_9 b41_10 b41_11 b41_12 b50_1 b50_2 b50_3 b50_4 b50_5 b50_6 b50_7 b50_8 b50_9 b50_10 b51_1 b51_2 b51_3 b51_4 b51_5 b51_6 b51_7 b51_8 b51_9 b51_10 b51_11 b51_12 b51_13 b51_14 b51_15 b51_16 b51_17 b51_18 b51_19 b51_20 b51_21 b51_22 b51_23 b51_24 b51_25 b51_26 b51_27 b51_28 b51_29 b51_30 b51_31 b51_32 b51_33 b51_34 b51_35 b51_36 b51_37 b51_38 b51_39 b51_40 b51_41 b51_42 b51_43 b51_44 b51_45 b51_46 b51_47 b51_48 b51_49 b51_50 b51_51 b51_52 b51_53 b51_54 b51_55 b51_56 b51_57 b51_58 b51_59 b51_60 b51_61 b51_62 b51_63 b51_64 b51_65 b51_66 b51_67 b51_68 b51_69 b51_70 b51_71 b51_72 b51_73 b51_74 b51_75 b51_76 b51_77 b51_78 b51_79 b51_80 b60_1 b60_2 b60_3 b60_4 b60_5 b60_6 b60_7 b60_8 b60_9 b60_10 b61_1 b61_2 b61_3 b61_4 b61_5 b61_6 b61_7 b61_8 b61_9 b61_10 b61_11 b61_12 b61_13 b61_14 b61_15 b61_16 b61_17 b61_18 b61_19 b61_20 b61_21 b61_22 b61_23 b61_24 b61_25 b61_26 b61_27 b61_28 b61_29 b61_30 b61_31 b61_32 b61_33 b61_34 b61_35 b61_36 b61_37 b61_38 b61_39 b61_40 b61_41 b61_42 b61_43 b61_44 b61_45 b61_46 b61_47 b61_48 b61_49 b61_50 b61_51 b61_52 b61_53 b61_54 b61_55 b61_56 b61_57 b61_58 b61_59 b61_60 b61_61 b61_62 b61_63 b61_64 b61_65 b61_66 b61_67 b61_68 b61_69 b61_70 b61_71 b61_72 b61_73 b61_74 b61_75 b61_76 b61_77 b61_78 b61_79 b61_80 b61_81 b61_82 checked10 checked11 checked20 checked21 checked30 checked31 checked40 checked41 checked50 checked51 checked60 checked61".split())
EXPECTED.update("Screening.Split.Direct."+s for s in "node_eq leaves_sub leaf_diff leaf_cover leaf_bound leaf_row row_occurs coverage support_two support_credit level_sym level_min distribute cross_sum subprice inner_cost interior_point interior upper_ext exterior to_missing ext_full row_pos on_row total plain_mono anchored oriented paired flat_small full_missing spread at_pair internal_complete complete_case minimum_case smaller prescribed from_scalar complete arithmetic scalar rigid middle".split())
EXPECTED.update("Screening.Hits."+s for s in "selectSubfamily selectionWith".split())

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
            jobs=["-j1"] if nm.startswith(("SplitBatch","SplitHighFinite")) else []
            proc=subprocess.run([args.lean,*jobs,"-M","3500","-o",nm+".olean",fn],
                cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf8")
            print(proc.stdout,end="",flush=True)
            if proc.returncode or 'warning:' in proc.stdout:raise RuntimeError(fn)
            print(fn,"PASS",flush=True)
        count=reports(proc.stdout,EXPECTED)
        print(f"Verified {count} axiom reports, only standard axioms.")
if __name__=="__main__":run()
