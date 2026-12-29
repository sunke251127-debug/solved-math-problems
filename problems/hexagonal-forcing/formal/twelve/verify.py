"""Kernel replay for the contact and extremal tables, with optional distribution.

Use 'plan' to check the dependency partition. A core build runs check.py
with --replay --export DIR. Build each part (0 through 25) with 'piece'.
The final 'join' requires all 27 same-source bundles. 'local' builds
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
PARTS = PAGES+15
SIZE = {10: 60, 11: 157, 12: 411, 13: 1097}
TABLES = [f"Table{n}" for n in SIZE]
GLUE = TABLES + ["Complete6", "ChartJoin", "GeneralJoint", "MomentLaw", "JointWings", "BottomLaw", "StepLaw",
                 "Line000", "Line010", "Line100", "DeepKeys", "LongResult", "WideResult", "SharedResult",
                 "NineCollection"] + ["Test9p"+format(i, "05b").translate(str.maketrans("01","12")) for i in range(32)] + [
                 "NineKeys", "NineCoverage", "NineResults", "Middle12Data", "TwelveReport", "LastAudit"]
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
Hex.Honey.closest18
Hex.Honey.Grow.book000
Hex.Honey.Grow.book100
Hex.Honey.Grow.book010
Hex.Honey.Grow.unique_long11
Hex.Honey.Grow.unique_long12
Hex.Honey.Grow.eleven_band
Hex.Honey.Grow.twelve_bands
Hex.Honey.Grow.complete_joint11
Hex.Honey.Grow.complete_joint12
Hex.Honey.Grow.multiplicities11
Hex.Honey.Grow.multiplicities12
Hex.Honey.Grow.spectra11
Hex.Honey.Grow.spectra12
Hex.Honey.World.assembly11
Hex.Honey.World.assembly12
Hex.Honey.World.bottom12
Hex.Honey.jointN_eleven_twelve
Hex.Honey.jointN_to_twelve
Hex.Honey.Grow.WideList.all_rows
Hex.Honey.Grow.WideList.unique
Hex.Honey.Grow.wide_coverage
Hex.Honey.Grow.complete11
Hex.Honey.Grow.N_eleven
Hex.Honey.Grow.class11c0p01_ok
Hex.Honey.Grow.class11c0p02_ok
Hex.Honey.Grow.class11c0p03_ok
Hex.Honey.Grow.class11c1p01_ok
Hex.Honey.Grow.class11c1p02_ok
Hex.Honey.Grow.class11c1p03_ok
Hex.Honey.Grow.class11c1p04_ok
Hex.Honey.Grow.class11c1p05_ok
Hex.Honey.Grow.class11c1p12_ok
Hex.Honey.Grow.class11c1p13_ok
Hex.Honey.Grow.class11c1p14_ok
Hex.Honey.Grow.class11c1p24_ok
Hex.Honey.Grow.class11c3p01_ok
Hex.Honey.Grow.class11c3p03_ok
Hex.Honey.Grow.class11c3p04_ok
Hex.Honey.Grow.class11c3p05_ok
Hex.Honey.Grow.case_table11
Hex.Honey.Grow.central_case11
Hex.Honey.Grow.central_iff11
Hex.Honey.Grow.central_counts11
Hex.Honey.Grow.central_numbers11
Hex.Honey.Grow.shared_centers11
Hex.Honey.Grow.joint_only11
Hex.Honey.Grow.shared_counts11
Hex.Honey.Grow.by_hue11
Hex.Honey.Grow.joint_diff11
Hex.Honey.Grow.by_base11
Hex.Honey.World.root_demand
Hex.Honey.World.debit_subset
Hex.Honey.World.fee_pair
Hex.Honey.World.loss_fee
Hex.Honey.World.minus_unique
Hex.Honey.World.negative_once
Hex.Honey.World.loss_iff
Hex.Honey.World.valence_same
Hex.Honey.World.losses_same
Hex.Honey.World.forks_same
Hex.Honey.World.ternary_root
Hex.Honey.World.root_cost
Hex.Honey.World.positive_unique
Hex.Honey.World.root_near
Hex.Honey.World.root_alone
Hex.Honey.World.loss_arity
Hex.Honey.RightExtension.refl
Hex.Honey.RightExtension.live
Hex.Honey.RightExtension.trans
Hex.Honey.Required.translate
Hex.Honey.Reset.translate
Hex.Honey.FirstTile.append_right
Hex.Honey.World.pair_value
Hex.Honey.World.full_arm
Hex.Honey.World.hub_tally
Hex.Honey.World.distinct_arms
Hex.Honey.World.arms_count
Hex.Honey.World.local_surplus
Hex.Honey.World.total_surplus
Hex.Honey.World.full_degree
Hex.Honey.World.surplus_one
Hex.Honey.World.nine_joint
Hex.Honey.World.ten_negative_tree
Hex.Honey.World.paid_away
Hex.Honey.World.trine_populations
Hex.Honey.World.flat_away
Hex.Honey.World.trine_census
Hex.Honey.World.trine_plain
Hex.Honey.region_of_list
Hex.Honey.TrineCopy.inner_cell
Hex.Honey.TrineCopy.entire_region
Hex.Honey.World.area_recognize
Hex.Honey.World.touch_by_lists
Hex.Honey.mode_listed
Hex.Honey.mode_list_count
Hex.Honey.mode_period
Hex.Honey.last_mode_change
Hex.Honey.mode_count_period
Hex.Honey.mode_count_bound
Hex.Honey.large_mode_iff
Hex.Honey.mode_period_iff
Hex.Honey.ListedEnd.extreme
Hex.Honey.TrineCopy.room_left
Hex.Honey.TrineCopy.entire_room
Hex.Honey.linked_meets
Hex.Honey.certify_junction
Hex.Honey.certified_world
Hex.Honey.mark_end
Hex.Honey.World.named_fork
Hex.Honey.Coding.exposes
Hex.Honey.World.decoded_order
Hex.Honey.World.decoded_injective
Hex.Honey.World.decoded_lab
Hex.Honey.World.decoded_surjective
Hex.Honey.World.decoded_end
Hex.Honey.World.decoded_room
Hex.Honey.Grow.thin_fifths
Hex.Honey.Grow.thin_rule
Hex.Honey.trine_tables
Hex.Honey.Grow.inspection3
Hex.Honey.World.hook_frame
Hex.Honey.World.tripod_layout
Hex.Honey.World.demand_pos
Hex.Honey.World.fork_bound
Hex.Honey.World.limited_triples
Hex.Honey.World.coloured_dock
Hex.Honey.World.thin_colour
Hex.Honey.World.thin_count
Hex.Honey.World.minor_fifth
Hex.Honey.World.free_profile
Hex.Honey.World.hub_three_joints
Hex.Honey.World.loss_branch
Hex.Honey.World.light_root
Hex.Honey.World.residue_one_profile
Hex.Honey.World.ninth_shape
Hex.Honey.World.points_arm
Hex.Honey.World.points_end
Hex.Honey.World.dock_home
Hex.Honey.World.dock_remote
Hex.Honey.World.through_seat
Hex.Honey.World.skip_by_chart
Hex.Honey.Grow.germStep0
Hex.Honey.Grow.germStep1
Hex.Honey.Grow.germStep2
Hex.Honey.Grow.germStep3
Hex.Honey.Grow.germStep20
Hex.Honey.Grow.germStep21
Hex.Honey.Grow.germStep22
Hex.Honey.Grow.germStep23
Hex.Honey.Grow.germStep4
Hex.Honey.Grow.germStep5
Hex.Honey.Grow.germStep6
Hex.Honey.Grow.germStep7
Hex.Honey.Grow.germStep8
Hex.Honey.Grow.germStep9
Hex.Honey.Grow.germStep10
Hex.Honey.Grow.germStep11
Hex.Honey.Grow.germStep12
Hex.Honey.Grow.germStep13
Hex.Honey.Grow.germStep14
Hex.Honey.Grow.germStep15
Hex.Honey.Grow.germStep16
Hex.Honey.Grow.germStep17
Hex.Honey.Grow.germStep18
Hex.Honey.Grow.germStep19
Hex.Honey.TrineCopy.panel
Hex.Honey.World.panel_multiplicity
Hex.Honey.World.plain_panel
Hex.Honey.World.ordinary_panel
Hex.Honey.World.signed_panel
Hex.Honey.World.regular_panel
Hex.Honey.Grow.stamp_checked
Hex.Honey.Grow.stamp_applies
Hex.Honey.Grow.noRing
Hex.Honey.Grow.prongs_complete
Hex.Honey.Grow.inspect_trine
Hex.Honey.Grow.trine_complete
Hex.Honey.World.mode_transfer
Hex.Honey.World.mode_iff
Hex.Honey.projected_mode
Hex.Honey.trine_attains
Hex.Honey.minimum_world
Hex.Honey.World.trine_bound
Hex.Honey.plain_mode_if_zero
Hex.Honey.shape_mode
Hex.Honey.JunctionRay.at_level
Hex.Honey.no_shared_third
Hex.Honey.all_modes
Hex.Honey.mode_classification
Hex.Honey.trine_spectrum
Hex.Honey.World.front_fence
Hex.Honey.World.back_fence
Hex.Honey.World.meets_fence
Hex.Honey.World.occupies_fence
Hex.Honey.World.dock_relative
Hex.Honey.World.real_ear
Hex.Honey.World.label_ear
Hex.Honey.World.bound_ears
Hex.Honey.trine_rays
Hex.Honey.junction_exact
Hex.Honey.junction_list
Hex.Honey.junction_number
Hex.Honey.junction_period
Hex.Honey.junction_period_iff
Hex.Honey.junction_statistics
Hex.Honey.maximum_triples
Hex.Honey.negative_iff
Hex.Honey.two_first_areas
Hex.Honey.TrineCopy.ptr
Hex.Honey.TrineCopy.pull
Hex.Honey.TrineCopy.representative
Hex.Honey.TrineCopy.reflects
Hex.Honey.TrineCopy.faithful
Hex.Honey.TrineCopy.order_iff
Hex.Honey.TrineCopy.unique_fibre
Hex.Honey.TrineCopy.extremal
Hex.Honey.TrineCopy.original
Hex.Honey.TrineCopy.corner_label
Hex.Honey.TrineCopy.room_at
Hex.Honey.TrineCopy.keep_fork
Hex.Honey.FirstTile.replicate
Hex.Honey.FirstTile.extend_minimal
Hex.Honey.Grow.trine4x0
Hex.Honey.Grow.trine4x1
Hex.Honey.Grow.trine4x2
Hex.Honey.Grow.trine4x3
Hex.Honey.Grow.trine4x4
Hex.Honey.Grow.trine4x5
Hex.Honey.Grow.trine5x0
Hex.Honey.Grow.trine5x1
Hex.Honey.Grow.trine5x2
Hex.Honey.Grow.trine7x0
Hex.Honey.Grow.trine7x1
Hex.Honey.Grow.trine7x2
Hex.Honey.Grow.trine7x3
Hex.Honey.Grow.trine7x4
Hex.Honey.Grow.trine7x5
Hex.Honey.Grow.trine7x6
Hex.Honey.Grow.trine7x7
Hex.Honey.Grow.trine7x8
Hex.Honey.Grow.trine7x9
Hex.Honey.Grow.trine7x10
Hex.Honey.Grow.trine7x11
Hex.Honey.Grow.trine7x12
Hex.Honey.Grow.trine7x13
Hex.Honey.Grow.trine7x14
Hex.Honey.Grow.trine7x15
Hex.Honey.Grow.trine7x16
Hex.Honey.Grow.trine7x17
Hex.Honey.Grow.trine7x18
Hex.Honey.Grow.trine7x19
Hex.Honey.Grow.trine7x20
Hex.Honey.Grow.trine7x21
Hex.Honey.Grow.trine7x22
Hex.Honey.Grow.trine7x23
Hex.Honey.Grow.trine7x24
Hex.Honey.Grow.trine7x25
Hex.Honey.Grow.trine7x26
Hex.Honey.Grow.trine7x27
Hex.Honey.Grow.trine7x28
Hex.Honey.Grow.trine7x29
Hex.Honey.Grow.trine7x30
Hex.Honey.Grow.trine7x31
Hex.Honey.Grow.trine7x32
Hex.Honey.Grow.trine7x33
Hex.Honey.Grow.trine7x34
Hex.Honey.Grow.trine7x35
Hex.Honey.Grow.trine7x36
Hex.Honey.Grow.trine7x37
Hex.Honey.Grow.trine7x38
Hex.Honey.Grow.trine7x39
Hex.Honey.Grow.trine7x40
Hex.Honey.Grow.trine7x41
Hex.Honey.Grow.trine7x42
Hex.Honey.Grow.trine7x43
Hex.Honey.Grow.trine7x44
Hex.Honey.Grow.trine7x45
Hex.Honey.Grow.trine7x46
Hex.Honey.Grow.trine7x47
Hex.Honey.Grow.trineGrid4
Hex.Honey.Grow.trineGrid5
Hex.Honey.Grow.trineGrid7
Hex.Honey.World.no_trine_mode
Hex.Honey.World.has_mode
Hex.Honey.World.unique_mode
Hex.Honey.World.residue_two_single
Hex.Honey.World.mode_necessary
Hex.Honey.full_floor
Hex.Honey.seed_ok
Hex.Honey.TrineSeed.copy
Hex.Honey.TrineSeed.iterate
Hex.Honey.World.port_budget
Hex.Honey.World.two_port_card
Hex.Honey.World.root_nonnegative
Hex.Honey.World.loss_hub
Hex.Honey.TrineCopy.count_ports
Hex.Frontier.Matrix.valid_of_portion
Hex.Frontier.Matrix.gather
Hex.Frontier.Matrix.certify_assembled
Hex.Frontier.Matrix.floor_assembled
Hex.Honey.World.low_forks
Hex.Honey.World.elbow_pair
Hex.Honey.World.stamp3
Hex.Honey.Grow.germSteps
Hex.Honey.Grow.germs_all
Hex.Honey.World.light_fifth_min
Hex.Honey.World.two_sites
Hex.Honey.World.all_shared_target
Hex.Honey.World.fork_two_root
Hex.Honey.World.double_profile
Hex.Honey.World.two_first_form
Hex.Honey.Grow.TrineW10x2.cell_list
Hex.Honey.Grow.TrineW10x2.fit
Hex.Honey.Grow.TrineW10x2.ordered
Hex.Honey.Grow.TrineW10x2.accounted
Hex.Honey.Grow.TrineW10x2.row_check
Hex.Honey.Grow.TrineW10x2.central_region
Hex.Honey.Grow.TrineW10x2.central_size
Hex.Honey.Grow.TrineW10x2.central_contacts
Hex.Honey.Grow.TrineW10x2.elbow_region
Hex.Honey.Grow.TrineW10x2.elbow_size
Hex.Honey.Grow.TrineW10x2.elbow_contacts
Hex.Honey.Grow.TrineW10x2.profile_ray
Hex.Honey.Grow.TrineW10x2.junction_report
Hex.Honey.Grow.TrineW10x2.output_label
Hex.Honey.Grow.TrineW10x2.seed
Hex.Honey.Grow.TrineW10x2.marked0
Hex.Honey.Grow.TrineW10x2.away0
Hex.Honey.Grow.TrineW10x2.ray
Hex.Honey.Grow.TrineW10x2.junction_example
Hex.Honey.Grow.TrineW10x2b.cell_list
Hex.Honey.Grow.TrineW10x2b.fit
Hex.Honey.Grow.TrineW10x2b.ordered
Hex.Honey.Grow.TrineW10x2b.accounted
Hex.Honey.Grow.TrineW10x2b.row_check
Hex.Honey.Grow.TrineW10x2b.central_region
Hex.Honey.Grow.TrineW10x2b.central_size
Hex.Honey.Grow.TrineW10x2b.central_contacts
Hex.Honey.Grow.TrineW10x2b.elbow_region
Hex.Honey.Grow.TrineW10x2b.elbow_size
Hex.Honey.Grow.TrineW10x2b.elbow_contacts
Hex.Honey.Grow.TrineW10x2b.profile_ray
Hex.Honey.Grow.TrineW10x2b.junction_report
Hex.Honey.Grow.TrineW10x2b.output_label
Hex.Honey.Grow.TrineW10x2b.seed
Hex.Honey.Grow.TrineW10x2b.marked0
Hex.Honey.Grow.TrineW10x2b.away0
Hex.Honey.Grow.TrineW10x2b.ray
Hex.Honey.Grow.TrineW10x2b.junction_example
Hex.Honey.Grow.TrineW10x4.cell_list
Hex.Honey.Grow.TrineW10x4.fit
Hex.Honey.Grow.TrineW10x4.ordered
Hex.Honey.Grow.TrineW10x4.accounted
Hex.Honey.Grow.TrineW10x4.row_check
Hex.Honey.Grow.TrineW10x4.central_region
Hex.Honey.Grow.TrineW10x4.central_size
Hex.Honey.Grow.TrineW10x4.central_contacts
Hex.Honey.Grow.TrineW10x4.profile_ray
Hex.Honey.Grow.TrineW10x4.junction_report
Hex.Honey.Grow.TrineW10x4.output_label
Hex.Honey.Grow.TrineW10x4.seed
Hex.Honey.Grow.TrineW10x4.marked0
Hex.Honey.Grow.TrineW10x4.away0
Hex.Honey.Grow.TrineW10x4.ray
Hex.Honey.Grow.TrineW10x4.junction_example
Hex.Honey.Grow.TrineW10x7.cell_list
Hex.Honey.Grow.TrineW10x7.fit
Hex.Honey.Grow.TrineW10x7.ordered
Hex.Honey.Grow.TrineW10x7.accounted
Hex.Honey.Grow.TrineW10x7.row_check
Hex.Honey.Grow.TrineW10x7.central_region
Hex.Honey.Grow.TrineW10x7.central_size
Hex.Honey.Grow.TrineW10x7.central_contacts
Hex.Honey.Grow.TrineW10x7.profile_ray
Hex.Honey.Grow.TrineW10x7.junction_report
Hex.Honey.Grow.TrineW10x7.output_label
Hex.Honey.Grow.TrineW10x7.seed
Hex.Honey.Grow.TrineW10x7.marked0
Hex.Honey.Grow.TrineW10x7.away0
Hex.Honey.Grow.TrineW10x7.ray
Hex.Honey.Grow.TrineW10x7.junction_example
Hex.Honey.Grow.TrineW13x5.cell_list
Hex.Honey.Grow.TrineW13x5.fit
Hex.Honey.Grow.TrineW13x5.ordered
Hex.Honey.Grow.TrineW13x5.accounted
Hex.Honey.Grow.TrineW13x5.row_check
Hex.Honey.Grow.TrineW13x5.central_region
Hex.Honey.Grow.TrineW13x5.central_size
Hex.Honey.Grow.TrineW13x5.central_contacts
Hex.Honey.Grow.TrineW13x5.profile_ray
Hex.Honey.Grow.TrineW13x5.junction_report
Hex.Honey.Grow.TrineW13x5.output_label
Hex.Honey.Grow.TrineW13x5.seed
Hex.Honey.Grow.TrineW13x5.marked0
Hex.Honey.Grow.TrineW13x5.away0
Hex.Honey.Grow.TrineW13x5.ray
Hex.Honey.Grow.TrineW13x5.junction_example
Hex.Honey.Grow.TrineW14x2.cell_list
Hex.Honey.Grow.TrineW14x2.fit
Hex.Honey.Grow.TrineW14x2.ordered
Hex.Honey.Grow.TrineW14x2.accounted
Hex.Honey.Grow.TrineW14x2.row_check
Hex.Honey.Grow.TrineW14x2.central_region
Hex.Honey.Grow.TrineW14x2.central_size
Hex.Honey.Grow.TrineW14x2.central_contacts
Hex.Honey.Grow.TrineW14x2.profile_ray
Hex.Honey.Grow.TrineW14x2.junction_report
Hex.Honey.Grow.TrineW14x2.output_label
Hex.Honey.Grow.TrineW14x2.seed
Hex.Honey.Grow.TrineW14x2.marked0
Hex.Honey.Grow.TrineW14x2.away0
Hex.Honey.Grow.TrineW14x2.marked1
Hex.Honey.Grow.TrineW14x2.away1
Hex.Honey.Grow.TrineW14x2.ray
Hex.Honey.Grow.TrineW14x2.junction_example
Hex.Honey.Grow.TrineW14x5.cell_list
Hex.Honey.Grow.TrineW14x5.fit
Hex.Honey.Grow.TrineW14x5.ordered
Hex.Honey.Grow.TrineW14x5.accounted
Hex.Honey.Grow.TrineW14x5.row_check
Hex.Honey.Grow.TrineW14x5.central_region
Hex.Honey.Grow.TrineW14x5.central_size
Hex.Honey.Grow.TrineW14x5.central_contacts
Hex.Honey.Grow.TrineW14x5.elbow_region
Hex.Honey.Grow.TrineW14x5.elbow_size
Hex.Honey.Grow.TrineW14x5.elbow_contacts
Hex.Honey.Grow.TrineW14x5.profile_ray
Hex.Honey.Grow.TrineW14x5.junction_report
Hex.Honey.Grow.TrineW14x5.output_label
Hex.Honey.Grow.TrineW14x5.seed
Hex.Honey.Grow.TrineW14x5.marked0
Hex.Honey.Grow.TrineW14x5.away0
Hex.Honey.Grow.TrineW14x5.ray
Hex.Honey.Grow.TrineW14x5.junction_example
Hex.Honey.Grow.TrineW14x5b.cell_list
Hex.Honey.Grow.TrineW14x5b.fit
Hex.Honey.Grow.TrineW14x5b.ordered
Hex.Honey.Grow.TrineW14x5b.accounted
Hex.Honey.Grow.TrineW14x5b.row_check
Hex.Honey.Grow.TrineW14x5b.central_region
Hex.Honey.Grow.TrineW14x5b.central_size
Hex.Honey.Grow.TrineW14x5b.central_contacts
Hex.Honey.Grow.TrineW14x5b.elbow_region
Hex.Honey.Grow.TrineW14x5b.elbow_size
Hex.Honey.Grow.TrineW14x5b.elbow_contacts
Hex.Honey.Grow.TrineW14x5b.profile_ray
Hex.Honey.Grow.TrineW14x5b.junction_report
Hex.Honey.Grow.TrineW14x5b.output_label
Hex.Honey.Grow.TrineW14x5b.seed
Hex.Honey.Grow.TrineW14x5b.marked0
Hex.Honey.Grow.TrineW14x5b.away0
Hex.Honey.Grow.TrineW14x5b.ray
Hex.Honey.Grow.TrineW14x5b.junction_example
Hex.Honey.Grow.TrineW18x4.cell_list
Hex.Honey.Grow.TrineW18x4.fit
Hex.Honey.Grow.TrineW18x4.ordered
Hex.Honey.Grow.TrineW18x4.accounted
Hex.Honey.Grow.TrineW18x4.row_check
Hex.Honey.Grow.TrineW18x4.central_region
Hex.Honey.Grow.TrineW18x4.central_size
Hex.Honey.Grow.TrineW18x4.central_contacts
Hex.Honey.Grow.TrineW18x4.profile_ray
Hex.Honey.Grow.TrineW18x4.junction_report
Hex.Honey.Grow.TrineW18x4.output_label
Hex.Honey.Grow.TrineW18x4.seed
Hex.Honey.Grow.TrineW18x4.marked0
Hex.Honey.Grow.TrineW18x4.away0
Hex.Honey.Grow.TrineW18x4.marked1
Hex.Honey.Grow.TrineW18x4.away1
Hex.Honey.Grow.TrineW18x4.ray
Hex.Honey.Grow.TrineW18x4.junction_example
Hex.Honey.Grow.TrineW5x2.cell_list
Hex.Honey.Grow.TrineW5x2.fit
Hex.Honey.Grow.TrineW5x2.ordered
Hex.Honey.Grow.TrineW5x2.accounted
Hex.Honey.Grow.TrineW5x2.row_check
Hex.Honey.Grow.TrineW5x2.central_region
Hex.Honey.Grow.TrineW5x2.central_size
Hex.Honey.Grow.TrineW5x2.central_contacts
Hex.Honey.Grow.TrineW5x2.profile_ray
Hex.Honey.Grow.TrineW5x2.junction_report
Hex.Honey.Grow.TrineW5x2.output_label
Hex.Honey.Grow.TrineW5x2.seed
Hex.Honey.Grow.TrineW6x2.cell_list
Hex.Honey.Grow.TrineW6x2.fit
Hex.Honey.Grow.TrineW6x2.ordered
Hex.Honey.Grow.TrineW6x2.accounted
Hex.Honey.Grow.TrineW6x2.row_check
Hex.Honey.Grow.TrineW6x2.central_region
Hex.Honey.Grow.TrineW6x2.central_size
Hex.Honey.Grow.TrineW6x2.central_contacts
Hex.Honey.Grow.TrineW6x2.profile_ray
Hex.Honey.Grow.TrineW6x2.junction_report
Hex.Honey.Grow.TrineW6x2.output_label
Hex.Honey.Grow.TrineW6x2.seed
Hex.Honey.Grow.TrineW9x2.cell_list
Hex.Honey.Grow.TrineW9x2.fit
Hex.Honey.Grow.TrineW9x2.ordered
Hex.Honey.Grow.TrineW9x2.accounted
Hex.Honey.Grow.TrineW9x2.row_check
Hex.Honey.Grow.TrineW9x2.central_region
Hex.Honey.Grow.TrineW9x2.central_size
Hex.Honey.Grow.TrineW9x2.central_contacts
Hex.Honey.Grow.TrineW9x2.profile_ray
Hex.Honey.Grow.TrineW9x2.junction_report
Hex.Honey.Grow.TrineW9x2.output_label
Hex.Honey.Grow.TrineW9x2.seed
Hex.Honey.Grow.TrineW9x2.marked0
Hex.Honey.Grow.TrineW9x2.away0
Hex.Honey.Grow.TrineW9x2.ray
Hex.Honey.Grow.TrineW9x2.junction_example
Hex.Honey.World.fork_budget
Hex.Honey.World.area_budget
Hex.Honey.World.fork_limit
Hex.Honey.World.two_forks_min
Hex.Honey.World.six_no_triples
Hex.Honey.World.fork_min
Hex.Honey.World.loss_min
Hex.Honey.PivotAt.need
Hex.Honey.pivot_start
Hex.Honey.OverlapAt.keep_pivot
Hex.Honey.OverlapAt.grow_at
Hex.Honey.OverlapAt.grow_pivot
Hex.Honey.Permits.keeps
Hex.Honey.Chart.permits_map
Hex.Honey.Chart.held_at_map
Hex.Honey.Chart.base_map
Hex.Honey.LockedArm.map
Hex.Honey.World.uniform_block
Hex.Honey.World.pivot_end
Hex.Honey.World.pivot_triple
Hex.Honey.SupportedPivot.add
Hex.Honey.SupportedPivot.triple
Hex.Honey.SupportedPivot.join_two
Hex.Honey.QuotientData.CenterTable.pivot
Hex.Honey.QuotientData.CenterTable.arm
Hex.Honey.LockedArm.turn
Hex.Honey.Grow.PivotBoard.far
Hex.Honey.Grow.PivotBoard.free
Hex.Honey.Grow.PivotBoard.len
Hex.Honey.Grow.PivotPins.add
Hex.Honey.Grow.PivotPins.nil
Hex.Honey.Grow.PivotBoard.append
Hex.Honey.Grow.TripleStock.sound
Hex.Honey.Grow.sound_pivot
Hex.Honey.Grow.Booklet.pivot
Hex.Honey.Grow.PivotBook.add
Hex.Honey.World.place_inverse
Hex.Honey.World.place_vertex
Hex.Honey.World.place_state
Hex.Honey.World.place_step
Hex.Honey.World.place_same
Hex.Honey.World.place_lab
Hex.Honey.World.place_restore
Hex.Honey.World.place_recover
Hex.Honey.World.place_order
Hex.Honey.World.place_end
Hex.Honey.World.place_room
Hex.Honey.World.place_count
Hex.Honey.World.place_fork_bound
Hex.Honey.World.place_forks
Hex.Honey.Congruent.keeps_triple
Hex.Honey.Grow.CountsClasses.unique
Hex.Honey.Grow.Tagged.classified
Hex.Honey.Grow.PivotBook.catalogue
Hex.Honey.Grow.CountsClasses.lower
Hex.Honey.World.nine_star
Hex.Honey.World.NineStar.mem
Hex.Honey.World.NineStar.arity
Hex.Honey.World.NineStar.linked
Hex.Honey.World.NineStar.find_arm
Hex.Honey.World.NineArm.short
Hex.Honey.World.NineArm.post_ne
Hex.Honey.World.NineArm.off_room
Hex.Honey.World.NineArm.off_parent
Hex.Honey.World.NineArm.far
Hex.Honey.World.NineArm.back
Hex.Honey.World.NineArm.outside
Hex.Honey.World.NineArm.separate
Hex.Honey.World.NineArm.at_hub
Hex.Honey.Grow.rear_nbr
Hex.Honey.World.show_at_triple
Hex.Honey.World.NineStar.small_crown
Hex.Honey.World.SmallCrown.center_cell
Hex.Honey.World.SmallCrown.rear
Hex.Honey.World.SmallCrown.crown_size
Hex.Honey.World.SmallCrown.gets_crown
Hex.Honey.World.NineArm.across
Hex.Honey.World.NineArm.clear
Hex.Honey.World.NineArm.placed
Hex.Honey.World.NineStar.all_cells
Hex.Honey.World.NineStar.covered
Hex.Honey.cover_ternary_nine
Hex.Honey.Grow.PivotList.all_rows
Hex.Honey.Grow.PivotList.all_layouts
Hex.Honey.Grow.PivotList.coverage
Hex.Honey.Grow.PivotList.complete
Hex.Honey.Grow.PivotList.count
Hex.Honey.Grow.PivotList.count_iff
Hex.Honey.Grow.all_locks_nine
Hex.Frontier.fixed_alternative
Hex.Frontier.alternatives_at_sink
Hex.Honey.same_price
Hex.Honey.Chart.uniform_map
Hex.Honey.Chart.price_map
Hex.Honey.PricedArm.turn
Hex.Honey.QuotientData.CenterTable.priced_at
Hex.Honey.QuotientData.CenterTable.priced_arm
Hex.Honey.PivotAt.priced
Hex.Honey.PricedPivot.fixed
Hex.Honey.OverlapAt.add_prices
Hex.Honey.PricedArm.attach
Hex.Honey.SupportedPivot.charge_pair
Hex.Honey.World.ten_branch_loss
Hex.Honey.World.ten_loss_iff
Hex.Honey.World.extend_zone
Hex.Honey.World.place_rest
Hex.Honey.World.place_zone
Hex.Honey.World.place_branch
Hex.Honey.World.place_negative_ten
Hex.Honey.Congruent.keeps_negative_ten
Hex.Honey.OverlapAt.extend_state
Hex.Honey.OverlapAt.extend_varies
Hex.Honey.OverlapAt.extend_spoke
Hex.Honey.OverlapAt.extend_side
Hex.Honey.OverlapAt.extend_mark
Hex.Honey.Chart.separate_verts
Hex.Honey.Chart.varies_map
Hex.Honey.Chart.spoke_map
Hex.Honey.Chart.side_map
Hex.Honey.Chart.mark_map
Hex.Honey.MarkedLimb.map
Hex.Honey.MarkedLimb.turn
Hex.Honey.World.side_gate
Hex.Honey.World.varies_rest
Hex.Honey.World.spoke_joint
Hex.Honey.World.different_side
Hex.Honey.World.marked_negative
Hex.Honey.QuotientData.CenterTable.side
Hex.Honey.QuotientData.CenterTable.varies
Hex.Honey.QuotientData.CenterTable.spoke
Hex.Honey.QuotientData.CenterTable.marked
Hex.Honey.SupportedPivot.negative
Hex.Honey.Grow.three_phases
Hex.Honey.Grow.read_marks
Hex.Honey.World.three_by_phase
Hex.Honey.World.three_form
Hex.Honey.World.loss_pair_hue
Hex.Honey.World.ten_star
Hex.Honey.World.TenStar.apart
Hex.Honey.World.TenStar.inside
Hex.Honey.World.TenStar.shared
Hex.Honey.World.TenStar.make_arm
Hex.Honey.World.TenStar.two_arms
Hex.Honey.World.TenStar.last_side
Hex.Honey.Grow.fork_row
Hex.Honey.World.NineArm.fork_size
Hex.Honey.World.NineArm.fork_comm
Hex.Honey.World.NineArm.fork_at
Hex.Honey.World.NineArm.fork_list
Hex.Honey.World.NineArm.fork_across
Hex.Honey.World.at_crown
Hex.Honey.World.short_across
Hex.Honey.World.TenStar.total
Hex.Honey.World.TenStar.covered
Hex.Honey.cover_negative_ten
Hex.Honey.Grow.PricedBoard.far
Hex.Honey.Grow.PricedBoard.free
Hex.Honey.Grow.PricedBoard.len
Hex.Honey.Grow.PricedPins.add
Hex.Honey.Grow.PricedPins.nil
Hex.Honey.Grow.PricedBoard.append
Hex.Honey.Grow.SideSignals.add
Hex.Honey.Grow.SideSignals.nil
Hex.Honey.Grow.SideSignals.append
Hex.Honey.Grow.CrownPin.switch
Hex.Honey.Grow.NegativeStock.sound
Hex.Honey.Grow.sound_negative
Hex.Honey.Grow.Booklet.negative
Hex.Honey.Grow.NegativeBook.add
Hex.Honey.Grow.NegativeBook.catalogue
Hex.Honey.World.place_area
Hex.Honey.World.place_port
Hex.Honey.World.place_clip_sub
Hex.Honey.World.place_clip_eq
Hex.Honey.Grow.retaining
Hex.Honey.Grow.fixed_hub_test
Hex.Honey.Grow.anchor_unique
Hex.Honey.Grow.marked_hub_unique
Hex.Honey.World.thirteen_hub
Hex.Honey.World.keep_hub_area
Hex.Honey.World.rigid_at_hub
Hex.Honey.World.rigid_loss
Hex.Honey.World.loss_degree
Hex.Honey.World.negative_hub_iff
Hex.Honey.World.loss_pattern
Hex.Honey.World.only_loss_hub
Hex.Honey.World.locate_loss
Hex.Honey.World.place_degree_le
Hex.Honey.World.place_degree_eq
Hex.Honey.World.place_loss
Hex.Honey.Pose.direction
Hex.Honey.Pose.home_point
Hex.Honey.Pose.compose
Hex.Honey.Pose.reverse
Hex.Honey.ParityMotion.congruent
Hex.Honey.ParityMotion.symm
Hex.Honey.ParityMotion.trans
Hex.Honey.ParityMotion.refl
Hex.Honey.Grow.DirectCount.unique
Hex.Honey.Grow.DirectCount.from_type
Hex.Honey.Grow.reversed_by
Hex.Honey.Asymmetric.no_flip
Hex.Honey.Grow.choose_by
Hex.Honey.Grow.CountsClasses.doubled
Hex.Honey.negative_asymmetric
Hex.Honey.negative_no_flip
Hex.Honey.Congruent.keeps_negative
Hex.Honey.negative_direct
Hex.Honey.negative_ten_direct
Hex.Honey.Grow.SignedList.directed
Hex.Honey.Grow.SignedList.directed_iff
Hex.Honey.Grow.Doubles.menu
Hex.Honey.Grow.SignedList.all_rows
Hex.Honey.Grow.SignedList.all_layouts
Hex.Honey.Grow.SignedList.coverage
Hex.Honey.Grow.SignedList.complete
Hex.Honey.Grow.SignedList.count
Hex.Honey.Grow.SignedList.count_iff
Hex.Honey.Grow.all_short_costs
Hex.Honey.Grow.all_long_costs
Hex.Honey.ThreeArms.Block.attach
Hex.Honey.ThreeArms.Block.branches
Hex.Honey.ThreeArms.Centre.rotates
Hex.Honey.ThreeArms.Centre.flower_optimal
Hex.Honey.ThreeArms.Centre.realizes
Hex.Honey.ThreeArms.rotate
Hex.Honey.ThreeArms.turn_three
Hex.Honey.ThreeArms.turn_union
Hex.Honey.ThreeArms.turn_card
Hex.Honey.ThreeArms.turn_branch
Hex.Honey.ThreeArms.rise_branch
Hex.Honey.ThreeArms.gap
Hex.Honey.ThreeArms.rotate_apart
Hex.Honey.ThreeArms.first_gap
Hex.Honey.ThreeArms.outside
Hex.Honey.Grow.Band9ES.witness
Hex.Honey.Grow.Band9ES.cover
Hex.Honey.Grow.Band9FS.witness
Hex.Honey.Grow.Band9FS.cover
Hex.Honey.Grow.Band9HD.witness
Hex.Honey.Grow.Band9HD.cover
Hex.Honey.Grow.Band9HE.witness
Hex.Honey.Grow.Band9HE.cover
Hex.Honey.Grow.Band9SB.witness
Hex.Honey.Grow.Band9SB.cover
Hex.Honey.Grow.Band9SE.witness
Hex.Honey.Grow.Band9SE.cover
Hex.Honey.Grow.Band9SF.witness
Hex.Honey.Grow.Band9SF.cover
Hex.Honey.Grow.Band9TR.witness
Hex.Honey.Grow.Analysis.card_mem
Hex.Honey.Grow.Analysis.extra_mem
Hex.Honey.Grow.Analysis.extra_separate
Hex.Honey.Grow.Analysis.direct_separate
Hex.Honey.Grow.Analysis.direct_cover
Hex.Honey.Grow.Analysis.direct_count
Hex.Honey.Renewal.join
Hex.Honey.QuotientData.CenterTable.renewal
Hex.Honey.Grow.NineBook.witness
Hex.Honey.Grow.NineBook.coverage
Hex.Honey.Grow.NineBook.unique
Hex.Honey.Grow.report9
Hex.Honey.Grow.complete9
Hex.Honey.Grow.N_nine
Hex.Honey.Grow.direct_nine
Hex.Honey.Grow.mirror_nine
Hex.Honey.Grow.half_nine
Hex.Honey.Grow.rigid_nine
Hex.Honey.Grow.nine_symmetries
Hex.Honey.Grow.mirror_or_half
Hex.Honey.Grow.classify_nine
Hex.Honey.Grow.classify_nine_direct
Hex.Honey.World.NineMiddle.sep
Hex.Honey.World.NineMiddle.small
Hex.Honey.World.NineMiddle.six
Hex.Honey.World.NineMiddle.unit
Hex.Honey.World.NineMiddle.edge
Hex.Honey.World.NineMiddle.visible
Hex.Honey.World.NineMiddle.bent
Hex.Honey.World.binary_of_no_triples
Hex.Honey.World.joint_sum_two
Hex.Honey.World.joint_cost_one
Hex.Honey.World.joint_cost_two
Hex.Honey.World.binary_leaf_flat
Hex.Honey.World.hub_only_zero
Hex.Honey.World.nine_ends
Hex.Honey.World.six_long
Hex.Honey.World.five_regions
Hex.Honey.World.four_regions
Hex.Honey.World.five_centre
Hex.Honey.World.eight_centre
Hex.Honey.World.four_centre
Hex.Honey.World.full_six
Hex.Honey.World.double_zero
Hex.Honey.World.bare_six
Hex.Honey.World.bare_eight
Hex.Honey.Charge.Pruned.keep
Hex.Honey.World.pair_at
Hex.Honey.World.NineMiddle.one_side
Hex.Honey.World.NineMiddle.orient
Hex.Honey.World.NineMiddle.single_bend
Hex.Honey.World.ninth_binary
Hex.Honey.World.two_joint_centre
Hex.Honey.World.flat_frame_order
Hex.Honey.World.ninth_flat
Hex.Honey.World.flat_area
Hex.Honey.World.three_regions
Hex.Honey.QuotientData.credit_right
Hex.Honey.QuotientData.CenterTable.half
Hex.Honey.HalfCredit.fork
Hex.Honey.Grow.sound_half
Hex.Honey.Grow.ten_marked
Hex.Honey.World.ten_leaf
Hex.Honey.World.BentNine.distinct
Hex.Honey.World.BentNine.short
Hex.Honey.World.NineMiddle.two_arms
Hex.Honey.World.NineMiddle.double_bend
Hex.Honey.World.locate_middle
Hex.Honey.World.ninth_positive
Hex.Honey.World.BentNine.branch_side
Hex.Honey.World.BentNine.leaf_clear
Hex.Honey.World.BentNine.reached
Hex.Honey.World.BentNine.two_paths
Hex.Honey.Grow.extend_leads
Hex.Honey.Grow.extend_hub
Hex.Honey.Grow.cover_nine
Hex.Honey.Grow.chart_route
Hex.Honey.Grow.by_chart
Hex.Honey.Grow.Leads.mono
Hex.Honey.Grow.no_left
Hex.Honey.Grow.no_right
Hex.Honey.World.leaf_side
Hex.Honey.World.twin_leaves
Hex.Honey.World.TwoSides.swap
Hex.Honey.World.TwoSides.locate
Hex.Honey.World.Key.inactive_missing
Hex.Honey.World.Key.prices
Hex.Honey.World.ten_clip
Hex.Honey.Quartic.possible
Hex.Honey.Quartic.turning
Hex.Honey.Quartic.moved
Hex.Honey.Quartic.oriented
Hex.Honey.Quartic.pose
Hex.Honey.Quartic.obstructs_flip
Hex.Honey.Quartic.obstructs_turn
Hex.Honey.Congruent.fourth
Hex.Honey.Grow.QPage.add
Hex.Honey.Grow.QPage.cover
Hex.Honey.Grow.QPage.book
Hex.Honey.Grow.QBook.add
Hex.Honey.Grow.QBook.total
Hex.Honey.Grow.QBook.complete
Hex.Honey.Grow.QBook.analysis
Hex.Honey.Grow.Analysis.signs
Hex.Honey.Grow.Analysis.filter_count
Hex.Honey.Grow.Analysis.mirror_iff
Hex.Honey.Grow.Analysis.mirror_count
Hex.Honey.Grow.Analysis.half_count
Hex.Honey.Quartic.residue_bound
Hex.Honey.Quartic.signed_bound
Hex.Honey.Quartic.label_as_residue
Hex.Honey.Quartic.direct_label
Hex.Honey.Quartic.direct_test
Hex.Honey.Grow.QBook.residue_iff
Hex.Honey.Grow.QBook.signed_iff
Hex.Honey.Grow.QBook.empty_book
Hex.Honey.Quartic.eval3_add
Hex.Honey.Quartic.eval3_one
Hex.Honey.Quartic.eval3_list
Hex.Honey.Quartic.exact_cubic
Hex.Honey.Quartic.obstructs_half
Hex.Honey.Quartic.half_move
Hex.Honey.Quartic.mirror_move
Hex.Honey.Quartic.axis_move
Hex.Honey.Quartic.phase_zero
Hex.Honey.Quartic.cubic_move
Hex.Honey.Quartic.Signs.move
Hex.Honey.ParityMotion.zero_of_flip
Hex.Honey.Quartic.Signs.only_half
Hex.Honey.Quartic.checked_ok
Hex.Honey.Quartic.table_exact
Hex.Honey.Quartic.Measured.add
Hex.Honey.Quartic.Measured.make
Hex.Honey.Grow.QBook.report
Hex.Honey.Grow.FullReport.tests
Hex.Honey.Grow.FullReport.symmetry_counts
Hex.Honey.Pose.zero_translation
Hex.Honey.Quartic.Signs.nonempty
Hex.Honey.Quartic.Signs.rigidity
Hex.Honey.Quartic.Signs.either
Hex.Honey.Grow.Analysis.spin_iff
Hex.Honey.Grow.Analysis.disjoint_tests
Hex.Honey.Grow.Analysis.asymmetric_count
Hex.Honey.Quartic.read_append
Hex.Honey.Quartic.read_info
Hex.Honey.Quartic.eval_add
Hex.Honey.Quartic.eval_one
Hex.Honey.Quartic.eval_list
Hex.Honey.Quartic.exact_moment
Hex.Honey.Quartic.equal_label
Hex.Honey.release_end
Hex.Honey.Grow.review_app
Hex.Honey.Grow.review_six
Hex.Honey.Grow.addP10_checked
Hex.Honey.no_sixth
Hex.Honey.optimal_rotation
Hex.Honey.threefold_no_half
Hex.Honey.Pose.spin_map
Hex.Honey.Pose.spin_keep
Hex.Honey.Sixth.triangular
Hex.Honey.Sixth.buried_cell
Hex.Honey.Grow.SpinEnd86.shell
Hex.Honey.Grow.SpinEnd86.table
Hex.Honey.Grow.SpinEnd86.seed
Hex.Honey.Grow.SpinHub.shell
Hex.Honey.Grow.SpinHub.table
Hex.Honey.Grow.SpinHub.sharp
Hex.Honey.Grow.SpinHub.rotation
Hex.Honey.Grow.SpinHub.socket0
Hex.Honey.Grow.SpinHub.socket1
Hex.Honey.Grow.SpinHub.socket2
Hex.Honey.Grow.SpinHub.payment
Hex.Honey.Grow.SpinHub.origin
Hex.Honey.Grow.SpinSix.shell
Hex.Honey.Grow.SpinSix.table
Hex.Honey.Grow.SpinSix.sharp
Hex.Honey.Grow.SpinSix.rotation
Hex.Honey.threefold_optima
Hex.Honey.Grow.SpinStep98.shell
Hex.Honey.Grow.SpinStep98.table
Hex.Honey.Grow.SpinStep98.seed
Hex.Honey.Grow.SpinStep98.socket0
Hex.Honey.Grow.SpinStep98.payment
Hex.Honey.Grow.SpinStep98.step
Hex.Honey.Grow.allTenMarks
Hex.Honey.World.ThirdTurn.fixed_ports
Hex.Honey.World.ThirdTurn.no_defect
Hex.Honey.World.ThirdTurn.no_triples
Hex.Honey.World.ThirdTurn.free_terminals
Hex.Honey.World.core_move
Hex.Honey.World.ThirdTurn.central_area
Hex.Honey.World.ThirdTurn.center_size
Hex.Honey.World.ThirdTurn.fixed_cell
Hex.Honey.World.ThirdTurn.unique_center
Hex.Honey.ThirdAction.inj
Hex.Honey.ThirdAction.sum_three
Hex.Honey.ThirdAction.card_three
Hex.Honey.Triangular.cycles
Hex.Honey.Triangular.unique
Hex.Honey.Triangular.no_pair
Hex.Honey.World.ThirdTurn.divisibility
Hex.Honey.threefold_residue
Hex.Honey.threefold_no_triples
Hex.Honey.World.ThirdTurn.area
Hex.Honey.World.ThirdTurn.port
Hex.Honey.World.ThirdTurn.room
Hex.Honey.World.ThirdTurn.clip_size
Hex.Honey.World.ThirdTurn.triple_image
Hex.Honey.World.ThirdTurn.area_action
Hex.Honey.World.ThirdTurn.gate_action
Hex.Honey.World.ThirdTurn.port_size
Hex.Honey.World.ThirdTurn.no_edge
Hex.Honey.ThreeCredit.first
Hex.Honey.ThreeCredit.fork
Hex.Honey.QuotientData.Socket.charge
Hex.Honey.QuotientData.CenterTable.discount
Hex.Honey.QuotientData.CenterTable.optimal_floor
Hex.Honey.QuotientData.CenterTable.three
Hex.Honey.World.clip_centered
Hex.Honey.World.ThirdTurn.six_center
Hex.Honey.Chart.pull_pair
Hex.Honey.World.read_roster
Hex.Honey.World.roster_branch
Hex.Honey.dihedral_order
Hex.Honey.dihedral_optima
Hex.Honey.OnRay.move
Hex.Honey.OnRay.chart
Hex.Honey.OnRay.orbit
Hex.Honey.Triangular.bary_zero
Hex.Honey.bary_fixed
Hex.Honey.Pose.involutive_mirror
Hex.Honey.Pose.involutive_chart
Hex.Honey.Grow.MirrorSix.separate
Hex.Honey.Grow.MirrorSix.sheet
Hex.Honey.Grow.MirrorSix.center
Hex.Honey.Grow.MirrorSix.checkdue000
Hex.Honey.Grow.MirrorSix.checkdue001
Hex.Honey.Grow.MirrorSix.checkdue010
Hex.Honey.Grow.MirrorSix.checkdue011
Hex.Honey.Grow.MirrorSix.checkdue100
Hex.Honey.Grow.MirrorSix.checkdue101
Hex.Honey.Grow.MirrorSix.checkdue110
Hex.Honey.Grow.MirrorSix.checkdue111
Hex.Honey.Grow.MirrorSix.payment
Hex.Honey.World.Mirror.large_center
Hex.Honey.World.ThirdTurn.next
Hex.Honey.World.Mirror.next
Hex.Honey.World.ThirdTurn.some_light
Hex.Honey.World.Mirror.unique_area
Hex.Honey.World.Mirror.area_of_cell
Hex.Honey.World.Mirror.no_fixed_room
Hex.Honey.World.ThirdTurn.reflection
Hex.Honey.Grow.MirrorSix.shell
Hex.Honey.Grow.MirrorSix.table
Hex.Honey.Grow.MirrorSix.socket0
Hex.Honey.Grow.MirrorSix.socket1
Hex.Honey.Grow.MirrorSix.socket2
Hex.Honey.Grow.MirrorSix.socket3
Hex.Honey.Grow.MirrorSix.socket4
Hex.Honey.Grow.MirrorSix.socket5
Hex.Honey.Grow.MirrorSix.sharp
Hex.Honey.Grow.MirrorSix.rotation
Hex.Honey.Grow.MirrorSix.mirror
Hex.Honey.Congruent.take_mirror
Hex.Honey.mirror_at_three
Hex.Honey.mirror_from_turn
Hex.Honey.World.Mirror.fixed_here
Hex.Honey.World.ThirdTurn.rays
Hex.Honey.World.ThirdTurn.wing_misses
Hex.Honey.World.ThirdTurn.no_small_center
Hex.Honey.World.ThirdTurn.order_bound
Hex.Honey.mirror_axis_colour
Hex.Honey.World.Mirror.area
Hex.Honey.World.Mirror.port
Hex.Honey.World.Mirror.room
Hex.Honey.World.Mirror.area_action
Hex.Honey.World.Mirror.gate_action
Hex.Honey.World.Mirror.port_size
Hex.Honey.World.Mirror.free_terminals
Hex.Honey.paired_card
Hex.Honey.QuotientData.Socket.bill
Hex.Honey.QuotientData.CenterTable.mixed
Hex.Honey.QuotientData.three_pairs
Hex.Honey.mem_port_rim
Hex.Honey.MultiCredit.attach
Hex.Honey.MultiCredit.close
Hex.Honey.Apart.lift_sdiff
Hex.Honey.Grow.rayBlock_of_review
Hex.Honey.World.ray_neighbour
Hex.Honey.World.ray_wing
Hex.Honey.Grow.roster0
Hex.Honey.Grow.rayPoses0
Hex.Honey.Grow.roster1
Hex.Honey.Grow.rayPoses1
Hex.Honey.Grow.roster2
Hex.Honey.Grow.rayPoses2
Hex.Honey.Grow.roster3
Hex.Honey.Grow.rayPoses3
Hex.Honey.Grow.roster4
Hex.Honey.Grow.rayPoses4
Hex.Honey.Grow.roster5
Hex.Honey.Grow.rayPoses5
Hex.Honey.Grow.obstruction0
Hex.Honey.Grow.obstruction1
Hex.Honey.Grow.obstruction2
Hex.Honey.Grow.obstruction3
Hex.Honey.Grow.obstruction4
Hex.Honey.Grow.obstruction5
Hex.Honey.Grow.all_obstructions
Hex.Honey.Grow.addRay_checked
Hex.Honey.only_three_optima
Hex.Honey.two_rotation_types
Hex.Honey.ThreeArms.lifted_arm
Hex.Honey.ThreeArms.Block.raised_arms
Hex.Honey.ThreeArms.MirrorCentre.realize
Hex.Honey.ThreeArms.reflect_map
Hex.Honey.ThreeArms.lift_map
Hex.Honey.ThreeArms.reflect_card
Hex.Honey.ThreeArms.reflect_union
Hex.Honey.ThreeArms.reflect_twice
Hex.Honey.ThreeArms.reflect_turn
Hex.Honey.ThreeArms.orbit_turn
Hex.Honey.ThreeArms.orbit_reflect
Hex.Honey.ThreeArms.dihedral_symmetry
Hex.Honey.ThreeArms.reflect_apart
Hex.Honey.ThreeArms.inside.sep
Hex.Honey.ThreeArms.inside.mirror_sep
Hex.Honey.ThreeArms.inside.cross
Hex.Honey.ThreeArms.rotate_credit
Hex.Honey.ThreeArms.turn_strip
Hex.Honey.ThreeArms.grow_three
Hex.Honey.ThreeArms.MirrorCentre.join
Hex.Honey.QuotientData.PortSheet.nil
Hex.Honey.QuotientData.CenterTable.enter
Hex.Honey.QuotientData.CenterTable.settle
Hex.Honey.ThreeArms.Block.branches_with
Hex.Honey.ThreeArms.Centre.unreflected
Hex.Honey.ThreeArms.chiral_step
Hex.Honey.ThreeArms.chiral_six
Hex.Net.level_map
Hex.Net.tree_fixed_unique
Hex.Honey.PointGroup.direct_angles
Hex.Honey.PointGroup.possible_counts
Hex.Honey.PointGroup.is_half_size
Hex.Honey.PointGroup.is_third_size
Hex.Honey.PointGroup.subtract_angle
Hex.Honey.PointGroup.reverse_angles
Hex.Honey.PointGroup.no_reversing
Hex.Honey.PointGroup.transfer
Hex.Honey.preserve_exclusions
Hex.Honey.World.PairAxes.different
Hex.Honey.World.PairAxes.detect
Hex.Honey.IsHalfTurn.point
Hex.Honey.IsHalfTurn.twice
Hex.Honey.IsHalfTurn.switch
Hex.Honey.bary_injective
Hex.Honey.Pose.mirror_square
Hex.Honey.IsHalfTurn.other
Hex.Honey.World.PairAxes.of_axes
Hex.Honey.World.PairAxes.axes
Hex.Honey.World.PairAxes.commute
Hex.Honey.World.PairAxes.fixed
Hex.Honey.Pose.in_chart
Hex.Honey.Pose.swap_near
Hex.Honey.Chart.swap_if
Hex.Honey.FourArms.Narrow.height
Hex.Honey.FourArms.Narrow.single
Hex.Honey.FourArms.Narrow.turn
Hex.Honey.FourArms.Pairs.yield_both
Hex.Honey.QuotientData.balance_duo
Hex.Honey.QuotientData.free_floor
Hex.Honey.QuotientData.double_floor
Hex.Honey.FourArms.right_separate
Hex.Honey.FourArms.left_out
Hex.Honey.FourArms.half_out
Hex.Honey.FourArms.symmetric.across_turn
Hex.Honey.FourArms.symmetric.along_mirror
Hex.Honey.FourArms.mirror_range
Hex.Honey.FourArms.half_range
Hex.Honey.QuotientData.Discounts.both_true
Hex.Honey.Grow.BoxBase2.shell
Hex.Honey.Grow.BoxBase2.table
Hex.Honey.Grow.BoxBase2.socket0
Hex.Honey.Grow.BoxBase2.socket1
Hex.Honey.Grow.BoxBase2.socket2
Hex.Honey.Grow.BoxBase2.socket3
Hex.Honey.Grow.BoxBase2.checkdue00
Hex.Honey.Grow.BoxBase2.checkdue01
Hex.Honey.Grow.BoxBase2.checkdue10
Hex.Honey.Grow.BoxBase2.checkdue11
Hex.Honey.Grow.BoxBase2.payment
Hex.Honey.Grow.BoxBase2.separate
Hex.Honey.Grow.BoxBase2.sheet
Hex.Honey.Grow.BoxBase2.axes
Hex.Honey.Grow.BoxBase2.center
Hex.Honey.Grow.BoxBase3.shell
Hex.Honey.Grow.BoxBase3.table
Hex.Honey.Grow.BoxBase3.socket0
Hex.Honey.Grow.BoxBase3.socket1
Hex.Honey.Grow.BoxBase3.socket2
Hex.Honey.Grow.BoxBase3.socket3
Hex.Honey.Grow.BoxBase3.sharp
Hex.Honey.Grow.BoxBase3.checkdue00
Hex.Honey.Grow.BoxBase3.checkdue01
Hex.Honey.Grow.BoxBase3.checkdue10
Hex.Honey.Grow.BoxBase3.checkdue11
Hex.Honey.Grow.BoxBase3.payment
Hex.Honey.Grow.BoxBase3.plain
Hex.Honey.Grow.BoxBase3.separate
Hex.Honey.Grow.BoxBase3.sheet
Hex.Honey.Grow.BoxBase3.axes
Hex.Honey.Grow.BoxBase3.center
Hex.Honey.Grow.BoxBase3.all
Hex.Honey.Grow.BoxBase3.first
Hex.Honey.Grow.BoxBase4.shell
Hex.Honey.Grow.BoxBase4.table
Hex.Honey.Grow.BoxBase4.socket0
Hex.Honey.Grow.BoxBase4.socket1
Hex.Honey.Grow.BoxBase4.socket2
Hex.Honey.Grow.BoxBase4.socket3
Hex.Honey.Grow.BoxBase4.sharp
Hex.Honey.Grow.BoxBase4.checkdue00
Hex.Honey.Grow.BoxBase4.checkdue01
Hex.Honey.Grow.BoxBase4.checkdue10
Hex.Honey.Grow.BoxBase4.checkdue11
Hex.Honey.Grow.BoxBase4.payment
Hex.Honey.Grow.BoxBase4.plain
Hex.Honey.Grow.BoxBase4.separate
Hex.Honey.Grow.BoxBase4.sheet
Hex.Honey.Grow.BoxBase4.axes
Hex.Honey.Grow.BoxBase4.center
Hex.Honey.Grow.BoxBase4.all
Hex.Honey.Grow.BoxBase4.first
Hex.Honey.Grow.BoxBase5.shell
Hex.Honey.Grow.BoxBase5.table
Hex.Honey.Grow.BoxBase5.socket0
Hex.Honey.Grow.BoxBase5.socket1
Hex.Honey.Grow.BoxBase5.socket2
Hex.Honey.Grow.BoxBase5.socket3
Hex.Honey.Grow.BoxBase5.sharp
Hex.Honey.Grow.BoxBase5.checkdue00
Hex.Honey.Grow.BoxBase5.checkdue01
Hex.Honey.Grow.BoxBase5.checkdue10
Hex.Honey.Grow.BoxBase5.checkdue11
Hex.Honey.Grow.BoxBase5.payment
Hex.Honey.Grow.BoxBase5.separate
Hex.Honey.Grow.BoxBase5.sheet
Hex.Honey.Grow.BoxBase5.axes
Hex.Honey.Grow.BoxBase5.center
Hex.Honey.Grow.BoxBase5.all
Hex.Honey.Grow.BoxBase6.shell
Hex.Honey.Grow.BoxBase6.table
Hex.Honey.Grow.BoxBase6.socket0
Hex.Honey.Grow.BoxBase6.socket1
Hex.Honey.Grow.BoxBase6.socket2
Hex.Honey.Grow.BoxBase6.socket3
Hex.Honey.Grow.BoxBase6.sharp
Hex.Honey.Grow.BoxBase6.checkdue00
Hex.Honey.Grow.BoxBase6.checkdue01
Hex.Honey.Grow.BoxBase6.checkdue10
Hex.Honey.Grow.BoxBase6.checkdue11
Hex.Honey.Grow.BoxBase6.payment
Hex.Honey.Grow.BoxBase6.separate
Hex.Honey.Grow.BoxBase6.sheet
Hex.Honey.Grow.BoxBase6.axes
Hex.Honey.Grow.BoxBase6.center
Hex.Honey.Grow.BoxBase6.all
Hex.Honey.FourArms.SocketCenter.add
Hex.Honey.FourArms.SocketCenter.extend
Hex.Honey.FourArms.strip
Hex.Honey.FourArms.attach_pair
Hex.Honey.FourArms.attach_box
Hex.Honey.FourArms.box_exists
Hex.Honey.FourArms.left_xy
Hex.Honey.FourArms.half_xy
Hex.Honey.FourArms.left_left
Hex.Honey.FourArms.half_half
Hex.Honey.FourArms.commute
Hex.Honey.FourArms.left_union
Hex.Honey.FourArms.half_union
Hex.Honey.FourArms.left_both
Hex.Honey.FourArms.symmetric.axes
Hex.Honey.FourArms.symmetric.whole
Hex.Honey.FourArms.sector.pair
Hex.Honey.FourArms.sector.upper
Hex.Honey.FourArms.sector.far
Hex.Honey.FourArms.mapped_apart
Hex.Honey.Grow.BoxSide3.shell
Hex.Honey.Grow.BoxSide3.table
Hex.Honey.Grow.BoxSide3.starter
Hex.Honey.Grow.BoxSide3.socket0
Hex.Honey.Grow.BoxSide3.payment
Hex.Honey.Grow.BoxSide3.ready
Hex.Honey.Grow.BoxSide3.all
Hex.Honey.Grow.BoxSide4.shell
Hex.Honey.Grow.BoxSide4.table
Hex.Honey.Grow.BoxSide4.starter
Hex.Honey.Grow.BoxSide4.socket0
Hex.Honey.Grow.BoxSide4.payment
Hex.Honey.Grow.BoxSide4.ready
Hex.Honey.Grow.BoxSide4.all
Hex.Honey.FourArms.put_xy
Hex.Honey.FourArms.tail_exists
Hex.Honey.FourArms.Tail.safe
Hex.Honey.FourArms.SimpleCenter.long
Hex.Honey.PointGroup.base_sign
Hex.Honey.PointGroup.align_axis
Hex.Honey.PointGroup.block_point
Hex.Honey.PointGroup.first_counts
Hex.Honey.PointGroup.periodic_counts
Hex.Honey.PointGroup.count_range
Hex.Honey.PointGroup.five_types
Hex.Honey.PointGroup.Common.move
Hex.Honey.PointGroup.HasPoint.move
Hex.Honey.PointGroup.edge_not_fixed
Hex.Honey.PointGroup.half_point
Hex.Honey.Connector.join
Hex.Honey.QuotientData.CenterTable.connector
Hex.Honey.FourArms.Zone.cost
Hex.Honey.FourArms.deep_tests
Hex.Honey.FourArms.Deep.extend
Hex.Honey.World.Wheel.moves_area
Hex.Honey.World.Wheel.moves_room
Hex.Honey.World.Wheel.dock_fixed
Hex.Honey.World.Wheel.dock_swap
Hex.Honey.World.Wheel.diagonal
Hex.Honey.RangeProof.Ends.unique
Hex.Honey.RangeProof.Ends.join
Hex.Honey.RangeProof.Ends.add
Hex.Honey.RangeProof.Ends.sub
Hex.Honey.RangeProof.Bounds.join
Hex.Honey.RangeProof.Bounds.limits
Hex.Honey.no_single_even_four
Hex.Honey.RangeProof.Ends.add_min
Hex.Honey.RangeProof.Ends.sub_min
Hex.Honey.RangeProof.same_pose
Hex.Honey.RangeProof.Bounds.no_even
Hex.Honey.IsHalfTurn.fixed_cell_unique
Hex.Honey.IsHalfTurn.side_law
Hex.Honey.IsHalfTurn.fixed_edge_unique
Hex.Honey.IsHalfTurn.cell_iff
Hex.Honey.IsHalfTurn.edge_iff
Hex.Honey.FourArms.Side.toe
Hex.Honey.FourArms.Toe.grow
Hex.Honey.orbit_card_four
Hex.Honey.PointGroup.GridType.move
Hex.Honey.PointGroup.GridType.same
Hex.Honey.PointGroup.Conjugate.take
Hex.Honey.PointGroup.conjugate_iff
Hex.Honey.PointGroup.lift_injective
Hex.Honey.PointGroup.project_menu
Hex.Honey.PointGroup.menu_image
Hex.Honey.PointGroup.same_counts
Hex.Honey.PointGroup.seven_models
Hex.Honey.PointGroup.menu_periods
Hex.Honey.PointGroup.grid_orders
Hex.Honey.PointGroup.grid_spectrum
Hex.Honey.PointGroup.normal_form
Hex.Honey.PointGroup.grid_complete
Hex.Honey.PointGroup.GridType.unique
Hex.Honey.IsHalfTurn.edge_twice
Hex.Honey.IsHalfTurn.vertex_twice
Hex.Honey.IsHalfTurn.vertex_new
Hex.Honey.IsHalfTurn.side_target
Hex.Honey.IsHalfTurn.moved_cell
Hex.Honey.IsHalfTurn.moved_side
Hex.Honey.IsHalfTurn.moved_vertex
Hex.Honey.IsHalfTurn.vertices_even
Hex.Honey.IsHalfTurn.edge_fixed
Hex.Honey.World.Wheel.arity_same
Hex.Honey.World.Wheel.even_triples
Hex.Honey.World.Wheel.simple_joints
Hex.Honey.IsHalfTurn.contact_iff
Hex.Honey.IsHalfTurn.centre_kind
Hex.Honey.IsHalfTurn.odd_size
Hex.Honey.IsHalfTurn.centre_orders
Hex.Honey.hub_reflections
Hex.Honey.Grow.NearAxis.close
Hex.Honey.Grow.hubBlock_of_review
Hex.Honey.Grow.hub_stops
Hex.Honey.PointGroup.carried_axes
Hex.Honey.PointGroup.first_type
Hex.Honey.PointGroup.second_no_third
Hex.Honey.PointGroup.second_type
Hex.Honey.World.Wheel.start_image
Hex.Honey.World.Wheel.outside_even
Hex.Honey.FourArms.Deep.one
Hex.Honey.FourArms.Deep.bare
Hex.Honey.FourArms.measured_branch
Hex.Honey.FourArms.measured_tail
Hex.Honey.PointGroup.anchored_sum
Hex.Honey.PointGroup.edge_direction
Hex.Honey.PointGroup.edge_model
Hex.Honey.Grow.MiniBare4.shell
Hex.Honey.Grow.MiniBare4.table
Hex.Honey.Grow.MiniBare4.sharp
Hex.Honey.Grow.MiniBare4.box
Hex.Honey.Grow.MiniBare4.witness
Hex.Honey.Grow.MiniBare5.shell
Hex.Honey.Grow.MiniBare5.table
Hex.Honey.Grow.MiniBare5.sharp
Hex.Honey.Grow.MiniBare5.box
Hex.Honey.Grow.MiniBare5.witness
Hex.Honey.Grow.MiniBare6.shell
Hex.Honey.Grow.MiniBare6.table
Hex.Honey.Grow.MiniBare6.sharp
Hex.Honey.Grow.MiniBare6.box
Hex.Honey.Grow.MiniBare6.witness
Hex.Honey.Grow.MiniHalf3.shell
Hex.Honey.Grow.MiniHalf3.table
Hex.Honey.Grow.MiniHalf3.sharp
Hex.Honey.Grow.MiniHalf3.box
Hex.Honey.Grow.MiniHalf3.witness
Hex.Honey.Grow.MiniHalf4.shell
Hex.Honey.Grow.MiniHalf4.table
Hex.Honey.Grow.MiniHalf4.sharp
Hex.Honey.Grow.MiniHalf4.box
Hex.Honey.Grow.MiniHalf4.witness
Hex.Honey.Grow.MiniHalf5.shell
Hex.Honey.Grow.MiniHalf5.table
Hex.Honey.Grow.MiniHalf5.sharp
Hex.Honey.Grow.MiniHalf5.box
Hex.Honey.Grow.MiniHalf5.witness
Hex.Honey.Grow.MiniHalf6.shell
Hex.Honey.Grow.MiniHalf6.table
Hex.Honey.Grow.MiniHalf6.sharp
Hex.Honey.Grow.MiniHalf6.box
Hex.Honey.Grow.MiniHalf6.witness
Hex.Honey.Grow.MiniMirror4.shell
Hex.Honey.Grow.MiniMirror4.table
Hex.Honey.Grow.MiniMirror4.sharp
Hex.Honey.Grow.MiniMirror4.box
Hex.Honey.Grow.MiniMirror4.witness
Hex.Honey.Grow.MiniMirror5.shell
Hex.Honey.Grow.MiniMirror5.table
Hex.Honey.Grow.MiniMirror5.sharp
Hex.Honey.Grow.MiniMirror5.box
Hex.Honey.Grow.MiniMirror5.witness
Hex.Honey.Grow.MiniMirror6.shell
Hex.Honey.Grow.MiniMirror6.table
Hex.Honey.Grow.MiniMirror6.sharp
Hex.Honey.Grow.MiniMirror6.box
Hex.Honey.Grow.MiniMirror6.witness
Hex.Honey.World.Wheel.fixed_private
Hex.Honey.World.Wheel.fence
Hex.Honey.PointGroup.mirror_point
Hex.Honey.PointGroup.one_pose
Hex.Honey.PointGroup.one_center
Hex.Honey.World.Wheel.odd_tag
Hex.Honey.World.Wheel.exclude_seven
Hex.Honey.World.Wheel.exclude_zero
Hex.Honey.PointGroup.angle_iff
Hex.Honey.PointGroup.exists_iff
Hex.Honey.PointGroup.orientation_unique
Hex.Honey.PointGroup.times_map
Hex.Honey.PointGroup.mate_card
Hex.Honey.World.Wheel.fixed_three
Hex.Honey.World.Wheel.no_double
Hex.Honey.World.Wheel.no_triple
Hex.Honey.World.Wheel.fixed_incident
Hex.Honey.World.Wheel.one_region
Hex.Honey.PointGroup.locate_zero
Hex.Honey.PointGroup.locate_next
Hex.Honey.PointGroup.block_edge
Hex.Honey.World.PairAxes.ledger
Hex.Honey.World.PairAxes.outside
Hex.Honey.World.PairAxes.near_many
Hex.Honey.World.PairAxes.near_small
Hex.Honey.World.PairAxes.light_neighbour
Hex.Honey.order_ledger
Hex.Honey.World.Wheel.preserves_tag
Hex.Honey.World.PairAxes.count_four
Hex.Honey.World.PairAxes.tag_residue
Hex.Honey.two_axes_optima
Hex.Honey.World.PairAxes.hub_stop
Hex.Honey.World.PairAxes.order
Hex.Honey.World.two_axes_order
Hex.Honey.World.Wheel.parent_area
Hex.Honey.World.Wheel.parent_gate
Hex.Honey.PointGroup.third_point
Hex.Honey.PointGroup.point_orders
Hex.Honey.PointGroup.counts
Hex.Honey.PointGroup.bare_iff
Hex.Honey.PointGroup.mirror_iff
Hex.Honey.PointGroup.half_only_iff
Hex.Honey.PointGroup.axes_iff
Hex.Honey.PointGroup.unique_type
Hex.Honey.long_even
Hex.Honey.even_only_optima
Hex.Honey.Unturned.trivial
Hex.Honey.RangeProof.Bounds.off_axis
Hex.Honey.RangeProof.Bounds.bare
Hex.Honey.RangeProof.Bounds.skew
Hex.Honey.RangeProof.Bounds.gap
Hex.Honey.RangeProof.Bounds.single
Hex.Honey.RangeProof.Bounds.translate
Hex.Honey.RangeProof.Bounds.socket_map
Hex.Honey.RangeProof.Bounds.mirror
Hex.Honey.RangeProof.Bounds.flip
Hex.Honey.release_once
Hex.Honey.FourArms.combined_range
Hex.Honey.FourArms.preserving_single
Hex.Honey.FourArms.single_base
Hex.Honey.FourArms.keep_xy
Hex.Honey.FourArms.reflected_reflected
Hex.Honey.FourArms.keep_both
Hex.Honey.FourArms.across_gap
Hex.Honey.FourArms.flipped_ranges
Hex.Honey.FourArms.UpperPair.series
Hex.Honey.Grow.SameSeed10.shell
Hex.Honey.Grow.SameSeed10.table
Hex.Honey.Grow.SameSeed10.socket0
Hex.Honey.Grow.SameSeed10.socket1
Hex.Honey.Grow.SameSeed10.sharp
Hex.Honey.Grow.SameSeed10.start
Hex.Honey.Grow.SameSeed5.shell
Hex.Honey.Grow.SameSeed5.table
Hex.Honey.Grow.SameSeed5.sharp
Hex.Honey.Grow.SameSeed5.start
Hex.Honey.Grow.SameSeed6.shell
Hex.Honey.Grow.SameSeed6.table
Hex.Honey.Grow.SameSeed6.sharp
Hex.Honey.Grow.SameSeed6.start
Hex.Honey.Grow.SameSeed9.shell
Hex.Honey.Grow.SameSeed9.table
Hex.Honey.Grow.SameSeed9.socket0
Hex.Honey.Grow.SameSeed9.socket1
Hex.Honey.Grow.SameSeed9.sharp
Hex.Honey.Grow.SameSeed9.start
Hex.Honey.Grow.SameStep10.payment
Hex.Honey.Grow.SameStep10.sheet
Hex.Honey.Grow.SameStep10.seed
Hex.Honey.Grow.SameStep10.long
Hex.Honey.Grow.SameStep3.payment
Hex.Honey.Grow.SameStep3.sheet
Hex.Honey.Grow.SameStep3.seed
Hex.Honey.Grow.SameStep3.long
Hex.Honey.Grow.SameStep4.payment
Hex.Honey.Grow.SameStep4.sheet
Hex.Honey.Grow.SameStep4.seed
Hex.Honey.Grow.SameStep4.long
Hex.Honey.Grow.SameStep5.payment
Hex.Honey.Grow.SameStep5.sheet
Hex.Honey.Grow.SameStep5.seed
Hex.Honey.Grow.SameStep5.long
Hex.Honey.Grow.SameStep6.payment
Hex.Honey.Grow.SameStep6.sheet
Hex.Honey.Grow.SameStep6.seed
Hex.Honey.Grow.SameStep6.long
Hex.Honey.Grow.SameStep9.payment
Hex.Honey.Grow.SameStep9.sheet
Hex.Honey.Grow.SameStep9.seed
Hex.Honey.Grow.SameStep9.long
Hex.Honey.Pose.axis_colour
Hex.Honey.Pose.axis_map
Hex.Honey.Congruent.take_axis
Hex.Honey.PointGroup.third_changes
Hex.Honey.PointGroup.one_sign
Hex.Honey.PointGroup.one_has_sign
Hex.Honey.PointGroup.multi_sign
Hex.Honey.PointGroup.contained
Hex.Honey.PointGroup.listed
Hex.Honey.PointGroup.standard_order
Hex.Honey.PointGroup.early_fine_counts
Hex.Honey.PointGroup.fine_frequencies
Hex.Honey.PointGroup.fine_range
Hex.Honey.PointGroup.fine_card
Hex.Honey.PointGroup.six_signs
Hex.Honey.PointGroup.seven_signs
Hex.Honey.PointGroup.forget_sign
Hex.Honey.PointGroup.sign_periods
Hex.Honey.PointGroup.in_fine
Hex.Honey.PointGroup.detail_listed
Hex.Honey.PointGroup.fine_shift
Hex.Honey.TwoAxes.small
Hex.Honey.all_axes
Hex.Honey.single_axes
Hex.Honey.PointGroup.detail_single
Hex.Honey.PointGroup.detail_exchange
Hex.Honey.PointGroup.detailed_spectrum
Hex.Honey.order_three_turns
Hex.Honey.Unturned.min_order
Hex.Honey.PointGroup.anchored_unique
Hex.Honey.PointGroup.matches_model
Hex.Honey.QuotientData.CenterTable.steady
Hex.Honey.QuotientData.two_pairs
Hex.Honey.QuotientData.paired_bill
Hex.Honey.Steady.attach
Hex.Honey.Steady.close
Hex.Honey.Bundle.attach
Hex.Honey.Bundle.close
Hex.Honey.ArmPrice.move
Hex.Honey.PointGroup.palette_member
Hex.Honey.PointGroup.menu_iff
Hex.Honey.PointGroup.all_models
Hex.Honey.PointGroup.palette_iff
Hex.Honey.FourArms.thin_tests
Hex.Honey.FourArms.Thin.extend
Hex.Honey.PointGroup.third_size
Hex.Honey.PointGroup.sizes
Hex.Honey.PointGroup.thirds
Hex.Honey.PointGroup.triple_axes
Hex.Honey.PointGroup.translate_class
Hex.Honey.AxisSign.mirror
Hex.Honey.SingleAxis.forget
Hex.Honey.TwoAxes.both_signs
Hex.Honey.Partition.to_left
Hex.Honey.Partition.to_right
Hex.Net.fixed_predecessor
Hex.Honey.PointGroup.asymmetric_iff
Hex.Honey.Pose.carried_map
Hex.Honey.Pose.carried_keeps
Hex.Honey.Congruent.take_half
Hex.Honey.Congruent.take_third
Hex.Honey.PointGroup.zero_mem
Hex.Honey.PointGroup.plus_mem
Hex.Honey.PointGroup.half_iff
Hex.Honey.PointGroup.third_iff
Hex.Honey.PointGroup.sixth_iff
Hex.Honey.PointGroup.distinct_rotations
Hex.Honey.Grow.TwinBase2.sheetAlong
Hex.Honey.Grow.TwinBase2.separateAlong
Hex.Honey.Grow.TwinBase2.priceAlong
Hex.Honey.Grow.TwinBase2.liveAlong
Hex.Honey.Grow.TwinBase2.sheetAcross
Hex.Honey.Grow.TwinBase2.separateAcross
Hex.Honey.Grow.TwinBase2.priceAcross
Hex.Honey.Grow.TwinBase2.liveAcross
Hex.Honey.Grow.TwinBase2.slim
Hex.Honey.Grow.TwinBase2.fast
Hex.Honey.Grow.TwinBase2.twin
Hex.Honey.Grow.TwinBase3.sheetAlong
Hex.Honey.Grow.TwinBase3.separateAlong
Hex.Honey.Grow.TwinBase3.priceAlong
Hex.Honey.Grow.TwinBase3.liveAlong
Hex.Honey.Grow.TwinBase3.fixedAlong
Hex.Honey.Grow.TwinBase3.sheetAcross
Hex.Honey.Grow.TwinBase3.separateAcross
Hex.Honey.Grow.TwinBase3.priceAcross
Hex.Honey.Grow.TwinBase3.liveAcross
Hex.Honey.Grow.TwinBase3.fixedAcross
Hex.Honey.Grow.TwinBase3.slim
Hex.Honey.Grow.TwinBase3.fast
Hex.Honey.Grow.TwinBase3.twin
Hex.Honey.Grow.TwinBase3.paid
Hex.Honey.Grow.TwinBase4.sheetAlong
Hex.Honey.Grow.TwinBase4.separateAlong
Hex.Honey.Grow.TwinBase4.priceAlong
Hex.Honey.Grow.TwinBase4.liveAlong
Hex.Honey.Grow.TwinBase4.fixedAlong
Hex.Honey.Grow.TwinBase4.sheetAcross
Hex.Honey.Grow.TwinBase4.separateAcross
Hex.Honey.Grow.TwinBase4.priceAcross
Hex.Honey.Grow.TwinBase4.liveAcross
Hex.Honey.Grow.TwinBase4.fixedAcross
Hex.Honey.Grow.TwinBase4.slim
Hex.Honey.Grow.TwinBase4.fast
Hex.Honey.Grow.TwinBase4.twin
Hex.Honey.Grow.TwinBase4.paid
Hex.Honey.Grow.TwinBase5.sheetAlong
Hex.Honey.Grow.TwinBase5.separateAlong
Hex.Honey.Grow.TwinBase5.priceAlong
Hex.Honey.Grow.TwinBase5.liveAlong
Hex.Honey.Grow.TwinBase5.fixedAlong
Hex.Honey.Grow.TwinBase5.sheetAcross
Hex.Honey.Grow.TwinBase5.separateAcross
Hex.Honey.Grow.TwinBase5.priceAcross
Hex.Honey.Grow.TwinBase5.liveAcross
Hex.Honey.Grow.TwinBase5.fixedAcross
Hex.Honey.Grow.TwinBase5.slim
Hex.Honey.Grow.TwinBase5.fast
Hex.Honey.Grow.TwinBase5.twin
Hex.Honey.Grow.TwinBase5.paid
Hex.Honey.Grow.TwinBase6.sheetAlong
Hex.Honey.Grow.TwinBase6.separateAlong
Hex.Honey.Grow.TwinBase6.priceAlong
Hex.Honey.Grow.TwinBase6.liveAlong
Hex.Honey.Grow.TwinBase6.sheetAcross
Hex.Honey.Grow.TwinBase6.separateAcross
Hex.Honey.Grow.TwinBase6.priceAcross
Hex.Honey.Grow.TwinBase6.liveAcross
Hex.Honey.Grow.TwinBase6.slim
Hex.Honey.Grow.TwinBase6.fast
Hex.Honey.Grow.TwinBase6.twin
Hex.Honey.Grow.TwinExtra2.seed
Hex.Honey.Grow.TwinExtra2.alternative
Hex.Honey.Grow.TwinExtra2.bare
Hex.Honey.Grow.TwinExtra2.twin
Hex.Honey.Grow.TwinExtra3.seed
Hex.Honey.Grow.TwinExtra3.alternative
Hex.Honey.Grow.TwinExtra3.bare
Hex.Honey.Grow.TwinExtra3.twin
Hex.Honey.Grow.TwinExtra4.seed
Hex.Honey.Grow.TwinExtra4.alternative
Hex.Honey.Grow.TwinExtra4.bare
Hex.Honey.Grow.TwinExtra4.twin
Hex.Honey.Grow.TwinExtra5.seed
Hex.Honey.Grow.TwinExtra5.alternative
Hex.Honey.Grow.TwinExtra5.bare
Hex.Honey.Grow.TwinHub.shell
Hex.Honey.Grow.TwinHub.table
Hex.Honey.Grow.TwinHub.socket0
Hex.Honey.Grow.TwinHub.socket1
Hex.Honey.Grow.TwinHub.socket2
Hex.Honey.Grow.TwinHub.axes
Hex.Honey.Grow.TwinHub.sheetAlong
Hex.Honey.Grow.TwinHub.separateAlong
Hex.Honey.Grow.TwinHub.priceAlong
Hex.Honey.Grow.TwinHub.fixedAlong
Hex.Honey.Grow.TwinHub.sheetAcross
Hex.Honey.Grow.TwinHub.separateAcross
Hex.Honey.Grow.TwinHub.priceAcross
Hex.Honey.Grow.TwinHub.fixedAcross
Hex.Honey.Grow.TwinHub.slim
Hex.Honey.Grow.TwinHub.paid
Hex.Honey.Grow.TwinOther.shell
Hex.Honey.Grow.TwinOther.table
Hex.Honey.Grow.TwinOther.fixed
Hex.Honey.Grow.TwinSide2.shell
Hex.Honey.Grow.TwinSide2.table
Hex.Honey.Grow.TwinSide2.starter
Hex.Honey.Grow.TwinSide2.socket0
Hex.Honey.Grow.TwinSide2.payment
Hex.Honey.Grow.TwinSide2.ready
Hex.Honey.Grow.TwinSide5.shell
Hex.Honey.Grow.TwinSide5.table
Hex.Honey.Grow.TwinSide5.starter
Hex.Honey.Grow.TwinSide5.socket0
Hex.Honey.Grow.TwinSide5.payment
Hex.Honey.Grow.TwinSide5.ready
Hex.Honey.large_twins
Hex.Honey.half_only_optima
Hex.Honey.odd_only_optima
Hex.Honey.mirror_only_optima
Hex.Honey.asymmetric_optima
Hex.Honey.PointGroup.period_of
Hex.Honey.PointGroup.period_required
Hex.Honey.PointGroup.periods
Hex.Honey.PointGroup.all_six
Hex.Honey.PointGroup.at_least_three
Hex.Honey.PointGroup.spectrum
Hex.Honey.FourArms.uneven
Hex.Honey.FourArms.Toe.other
Hex.Honey.World.Wheel.transport
Hex.Honey.World.Wheel.edge_count
Hex.Honey.World.Wheel.count_areas
Hex.Honey.World.Wheel.center
Hex.Honey.World.Wheel.unique
Hex.Honey.World.Wheel.area
Hex.Honey.World.Wheel.port
Hex.Honey.World.Wheel.room
Hex.Honey.World.Wheel.area_action
Hex.Honey.World.Wheel.gate_action
Hex.Honey.World.Wheel.port_size
Hex.Honey.World.Wheel.free_terminals
Hex.Honey.RangeProof.Ends.parallel
Hex.Honey.RangeProof.Ends.opposed
Hex.Honey.RangeProof.Ends.paired
Hex.Honey.RangeProof.Bounds.center
Hex.Honey.RangeProof.Bounds.equal_pair
Hex.Honey.RangeProof.Bounds.equal_three
Hex.Honey.Anchor8.classify
Hex.Honey.Anchor8.move
Hex.Honey.World.anchor
Hex.Honey.World.other_joint
Hex.Honey.World.other_unique
Hex.Honey.World.other_inj
Hex.Honey.World.zeroPorts_sub_joint
Hex.Honey.World.downstream_card
Hex.Honey.World.joint_degree
Hex.Honey.World.at_downstream
Hex.Honey.World.at_upstream
Hex.Honey.Grow.relocate_actual
Hex.Honey.Grow.NoSlot.reject
Hex.Honey.Grow.NoSlot.outside
Hex.Honey.Grow.Saddle.Badge.flip
Hex.Honey.Grow.Saddle.Badge.match_left
Hex.Honey.Grow.Saddle.Badge.pair
Hex.Honey.Grow.Saddle.Badge.reroot
Hex.Honey.Grow.Saddle.Badge.carry
Hex.Honey.Grow.CountsClasses.rewrite
Hex.Honey.Grow.Saddle.no_entries
Hex.Honey.Grow.Saddle.unite
Hex.Honey.Grow.Saddle.direct_union
Hex.Honey.Grow.Saddle.same_hands
Hex.Honey.Grow.Saddle.count_hands
Hex.Honey.Grow.Saddle.middle_stable
Hex.Honey.Grow.Saddle.Complete.count
Hex.Honey.Grow.Saddle.Complete.subset
Hex.Honey.Grow.Saddle.Complete.rest
Hex.Honey.Grow.Saddle.Complete.half
Hex.Honey.Grow.Saddle.Complete.keep
Hex.Honey.Grow.Saddle.Complete.swap
Hex.Honey.Grow.Saddle.Complete.mirror
Hex.Honey.Grow.Saddle.Complete.symmetric
Hex.Honey.Grow.Saddle.Complete.rigid
Hex.Honey.Grow.Saddle.Complete.direct
Hex.Honey.World.cover_centre12
Hex.Honey.Grow.Central12c0.geometry
Hex.Honey.Grow.Central12c0.socket0
Hex.Honey.Grow.Central12c0.solid0
Hex.Honey.Grow.Central12c0.socket1
Hex.Honey.Grow.Central12c0.solid1
Hex.Honey.Grow.Central12c0.socket11
Hex.Honey.Grow.Central12c0.solid2
Hex.Honey.Grow.Central12c0.socket14
Hex.Honey.Grow.Central12c0.solid3
Hex.Honey.Grow.Central12c0.minimum
Hex.Honey.Grow.Central12c0.center01
Hex.Honey.Grow.Central12c0.center02
Hex.Honey.Grow.Central12c0.center03
Hex.Honey.Grow.Central12c1.geometry
Hex.Honey.Grow.Central12c1.socket8
Hex.Honey.Grow.Central12c1.solid0
Hex.Honey.Grow.Central12c1.socket17
Hex.Honey.Grow.Central12c1.solid1
Hex.Honey.Grow.Central12c1.socket19
Hex.Honey.Grow.Central12c1.solid2
Hex.Honey.Grow.Central12c1.minimum
Hex.Honey.Grow.Central12c1.center01
Hex.Honey.Grow.Central12c1.center02
Hex.Honey.Grow.Central12c1.center12
Hex.Honey.Grow.Central12c2.geometry
Hex.Honey.Grow.Central12c2.socket0
Hex.Honey.Grow.Central12c2.solid0
Hex.Honey.Grow.Central12c2.socket1
Hex.Honey.Grow.Central12c2.solid1
Hex.Honey.Grow.Central12c2.socket12
Hex.Honey.Grow.Central12c2.solid2
Hex.Honey.Grow.Central12c2.socket14
Hex.Honey.Grow.Central12c2.solid3
Hex.Honey.Grow.Central12c2.minimum
Hex.Honey.Grow.Central12c2.center01
Hex.Honey.Grow.Central12c2.center02
Hex.Honey.Grow.Central12c2.center03
Hex.Honey.Grow.Central12c2.center12
Hex.Honey.Grow.Central12c4.geometry
Hex.Honey.Grow.Central12c4.socket0
Hex.Honey.Grow.Central12c4.solid0
Hex.Honey.Grow.Central12c4.socket1
Hex.Honey.Grow.Central12c4.solid1
Hex.Honey.Grow.Central12c4.socket7
Hex.Honey.Grow.Central12c4.solid2
Hex.Honey.Grow.Central12c4.socket22
Hex.Honey.Grow.Central12c4.solid3
Hex.Honey.Grow.Central12c4.socket25
Hex.Honey.Grow.Central12c4.solid4
Hex.Honey.Grow.Central12c4.minimum
Hex.Honey.Grow.Central12c4.center01
Hex.Honey.Grow.Central12c4.center02
Hex.Honey.Grow.Central12c4.center03
Hex.Honey.Grow.Central12c4.center04
Hex.Honey.Grow.Central12c4.center12
Hex.Honey.Grow.Central12c4.center13
Hex.Honey.Grow.Central12c4.center14
Hex.Honey.Grow.Central12c4.center23
Hex.Honey.Grow.Central12c4.center24
Hex.Honey.Grow.Central12c4.center34
Hex.Honey.Grow.Central12c5.geometry
Hex.Honey.Grow.Central12c5.socket0
Hex.Honey.Grow.Central12c5.solid0
Hex.Honey.Grow.Central12c5.socket1
Hex.Honey.Grow.Central12c5.solid1
Hex.Honey.Grow.Central12c5.socket11
Hex.Honey.Grow.Central12c5.solid2
Hex.Honey.Grow.Central12c5.socket22
Hex.Honey.Grow.Central12c5.solid3
Hex.Honey.Grow.Central12c5.socket23
Hex.Honey.Grow.Central12c5.solid4
Hex.Honey.Grow.Central12c5.socket24
Hex.Honey.Grow.Central12c5.solid5
Hex.Honey.Grow.Central12c5.minimum
Hex.Honey.Grow.Central12c5.center01
Hex.Honey.Grow.Central12c5.center02
Hex.Honey.Grow.Central12c5.center03
Hex.Honey.Grow.Central12c5.center04
Hex.Honey.Grow.Central12c5.center05
Hex.Honey.Grow.Central12c5.center12
Hex.Honey.Grow.Central12c5.center13
Hex.Honey.Grow.Central12c5.center14
Hex.Honey.Grow.Central12c5.center24
Hex.Honey.Grow.Central12c6.geometry
Hex.Honey.Grow.Central12c6.socket0
Hex.Honey.Grow.Central12c6.solid0
Hex.Honey.Grow.Central12c6.socket1
Hex.Honey.Grow.Central12c6.solid1
Hex.Honey.Grow.Central12c6.socket2
Hex.Honey.Grow.Central12c6.solid2
Hex.Honey.Grow.Central12c6.socket15
Hex.Honey.Grow.Central12c6.solid3
Hex.Honey.Grow.Central12c6.socket16
Hex.Honey.Grow.Central12c6.solid4
Hex.Honey.Grow.Central12c6.socket17
Hex.Honey.Grow.Central12c6.solid5
Hex.Honey.Grow.Central12c6.minimum
Hex.Honey.Grow.Central12c6.center01
Hex.Honey.Grow.Central12c6.center02
Hex.Honey.Grow.Central12c6.center03
Hex.Honey.Grow.Central12c6.center04
Hex.Honey.Grow.Central12c6.center05
Hex.Honey.Grow.Central12c6.center12
Hex.Honey.Grow.Central12c6.center13
Hex.Honey.Grow.Central12c6.center15
Hex.Honey.Grow.Central12c6.center23
Hex.Honey.Grow.Central12c7.geometry
Hex.Honey.Grow.Central12c7.socket6
Hex.Honey.Grow.Central12c7.solid0
Hex.Honey.Grow.Central12c7.socket22
Hex.Honey.Grow.Central12c7.solid1
Hex.Honey.Grow.Central12c7.minimum
Hex.Honey.Grow.Central12c7.center01
Hex.Honey.World.middle_size12
Hex.Honey.World.centre_side12
Hex.Honey.World.centre_layout12
Hex.Honey.World.centre_seats12
Hex.Honey.World.middle_sink
Hex.Honey.World.central_leg
Hex.Honey.BalancedClip.move
Hex.Honey.BalancedClip.recognize
Hex.Honey.Grow.centrePairs12c0
Hex.Honey.Grow.centrePairs12c1
Hex.Honey.Grow.centrePairs12c2
Hex.Honey.Grow.centrePairs12c3
Hex.Honey.Grow.centrePairs12c4
Hex.Honey.Grow.centrePairs12c5
Hex.Honey.Grow.centrePairs12c6
Hex.Honey.Grow.centrePairs12c7
Hex.Honey.Grow.Saddle.Charted.within
Hex.Honey.Grow.Saddle.Charted.join
Hex.Honey.Grow.Saddle.Charted.measure
Hex.Honey.Grow.Check12c0p01.matrix
Hex.Honey.Grow.Check12c0p01x0.matrix
Hex.Honey.Grow.Check12c0p01x3.matrix
Hex.Honey.Grow.Check12c0p01x6.matrix
Hex.Honey.Grow.Check12c0p02.matrix
Hex.Honey.Grow.Check12c0p02x0.matrix
Hex.Honey.Grow.Check12c0p02x3.matrix
Hex.Honey.Grow.Check12c0p02x6.matrix
Hex.Honey.Grow.Check12c0p03.matrix
Hex.Honey.Grow.Check12c0p03x0.matrix
Hex.Honey.Grow.Check12c0p03x3.matrix
Hex.Honey.Grow.Check12c0p03x6.matrix
Hex.Honey.Grow.Check12c1p01.matrix
Hex.Honey.Grow.Check12c1p01x0.matrix
Hex.Honey.Grow.Check12c1p01x3.matrix
Hex.Honey.Grow.Check12c1p01x6.matrix
Hex.Honey.Grow.Check12c1p02.matrix
Hex.Honey.Grow.Check12c1p02x0.matrix
Hex.Honey.Grow.Check12c1p02x3.matrix
Hex.Honey.Grow.Check12c1p02x6.matrix
Hex.Honey.Grow.Check12c1p12.matrix
Hex.Honey.Grow.Check12c1p12x0.matrix
Hex.Honey.Grow.Check12c1p12x3.matrix
Hex.Honey.Grow.Check12c2p01.matrix
Hex.Honey.Grow.Check12c2p01x0.matrix
Hex.Honey.Grow.Check12c2p01x3.matrix
Hex.Honey.Grow.Check12c2p01x6.matrix
Hex.Honey.Grow.Check12c2p02.matrix
Hex.Honey.Grow.Check12c2p02x0.matrix
Hex.Honey.Grow.Check12c2p02x3.matrix
Hex.Honey.Grow.Check12c2p02x6.matrix
Hex.Honey.Grow.Check12c2p03.matrix
Hex.Honey.Grow.Check12c2p03x0.matrix
Hex.Honey.Grow.Check12c2p03x3.matrix
Hex.Honey.Grow.Check12c2p03x6.matrix
Hex.Honey.Grow.Check12c2p12.matrix
Hex.Honey.Grow.Check12c2p12x0.matrix
Hex.Honey.Grow.Check12c2p12x3.matrix
Hex.Honey.Grow.Check12c2p12x6.matrix
Hex.Honey.Grow.Check12c4p01.matrix
Hex.Honey.Grow.Check12c4p01x0.matrix
Hex.Honey.Grow.Check12c4p02.matrix
Hex.Honey.Grow.Check12c4p02x0.matrix
Hex.Honey.Grow.Check12c4p03.matrix
Hex.Honey.Grow.Check12c4p03x0.matrix
Hex.Honey.Grow.Check12c4p04.matrix
Hex.Honey.Grow.Check12c4p04x0.matrix
Hex.Honey.Grow.Check12c4p12.matrix
Hex.Honey.Grow.Check12c4p12x0.matrix
Hex.Honey.Grow.Check12c4p13.matrix
Hex.Honey.Grow.Check12c4p13x0.matrix
Hex.Honey.Grow.Check12c4p14.matrix
Hex.Honey.Grow.Check12c4p14x0.matrix
Hex.Honey.Grow.Check12c4p23.matrix
Hex.Honey.Grow.Check12c4p23x0.matrix
Hex.Honey.Grow.Check12c4p23x3.matrix
Hex.Honey.Grow.Check12c4p23x6.matrix
Hex.Honey.Grow.Check12c4p24.matrix
Hex.Honey.Grow.Check12c4p24x0.matrix
Hex.Honey.Grow.Check12c4p24x3.matrix
Hex.Honey.Grow.Check12c4p24x6.matrix
Hex.Honey.Grow.Check12c4p34.matrix
Hex.Honey.Grow.Check12c4p34x0.matrix
Hex.Honey.Grow.Check12c5p01.matrix
Hex.Honey.Grow.Check12c5p01x0.matrix
Hex.Honey.Grow.Check12c5p01x3.matrix
Hex.Honey.Grow.Check12c5p02.matrix
Hex.Honey.Grow.Check12c5p02x0.matrix
Hex.Honey.Grow.Check12c5p02x3.matrix
Hex.Honey.Grow.Check12c5p03.matrix
Hex.Honey.Grow.Check12c5p03x0.matrix
Hex.Honey.Grow.Check12c5p03x3.matrix
Hex.Honey.Grow.Check12c5p04.matrix
Hex.Honey.Grow.Check12c5p04x0.matrix
Hex.Honey.Grow.Check12c5p04x3.matrix
Hex.Honey.Grow.Check12c5p05.matrix
Hex.Honey.Grow.Check12c5p05x0.matrix
Hex.Honey.Grow.Check12c5p05x3.matrix
Hex.Honey.Grow.Check12c5p12.matrix
Hex.Honey.Grow.Check12c5p12x0.matrix
Hex.Honey.Grow.Check12c5p12x3.matrix
Hex.Honey.Grow.Check12c5p13.matrix
Hex.Honey.Grow.Check12c5p13x0.matrix
Hex.Honey.Grow.Check12c5p13x3.matrix
Hex.Honey.Grow.Check12c5p14.matrix
Hex.Honey.Grow.Check12c5p14x0.matrix
Hex.Honey.Grow.Check12c5p14x3.matrix
Hex.Honey.Grow.Check12c5p24.matrix
Hex.Honey.Grow.Check12c5p24x0.matrix
Hex.Honey.Grow.Check12c5p24x3.matrix
Hex.Honey.Grow.Check12c5p24x6.matrix
Hex.Honey.Grow.Check12c6p01.matrix
Hex.Honey.Grow.Check12c6p01x0.matrix
Hex.Honey.Grow.Check12c6p01x3.matrix
Hex.Honey.Grow.Check12c6p01x6.matrix
Hex.Honey.Grow.Check12c6p02.matrix
Hex.Honey.Grow.Check12c6p02x0.matrix
Hex.Honey.Grow.Check12c6p02x3.matrix
Hex.Honey.Grow.Check12c6p02x6.matrix
Hex.Honey.Grow.Check12c6p03.matrix
Hex.Honey.Grow.Check12c6p03x0.matrix
Hex.Honey.Grow.Check12c6p03x3.matrix
Hex.Honey.Grow.Check12c6p03x6.matrix
Hex.Honey.Grow.Check12c6p04.matrix
Hex.Honey.Grow.Check12c6p04x0.matrix
Hex.Honey.Grow.Check12c6p04x3.matrix
Hex.Honey.Grow.Check12c6p04x6.matrix
Hex.Honey.Grow.Check12c6p05.matrix
Hex.Honey.Grow.Check12c6p05x0.matrix
Hex.Honey.Grow.Check12c6p05x3.matrix
Hex.Honey.Grow.Check12c6p05x6.matrix
Hex.Honey.Grow.Check12c6p12.matrix
Hex.Honey.Grow.Check12c6p12x0.matrix
Hex.Honey.Grow.Check12c6p12x3.matrix
Hex.Honey.Grow.Check12c6p13.matrix
Hex.Honey.Grow.Check12c6p13x0.matrix
Hex.Honey.Grow.Check12c6p13x3.matrix
Hex.Honey.Grow.Check12c6p15.matrix
Hex.Honey.Grow.Check12c6p15x0.matrix
Hex.Honey.Grow.Check12c6p15x3.matrix
Hex.Honey.Grow.Check12c6p23.matrix
Hex.Honey.Grow.Check12c6p23x0.matrix
Hex.Honey.Grow.Check12c6p23x3.matrix
Hex.Honey.Grow.Check12c7p01.matrix
Hex.Honey.Grow.Check12c7p01x0.matrix
Hex.Honey.Grow.Check12c7p01x3.matrix
Hex.Honey.Grow.Check12c7p01x6.matrix
Hex.Honey.Grow.Saddle.Exchange.restore
Hex.Honey.Grow.Saddle.MotionRule.fixed
Hex.Honey.Grow.Saddle.MotionRule.satisfies
Hex.Honey.Grow.Saddle.side_of_pair
Hex.Honey.Grow.Saddle.Side.hits
Hex.Honey.Grow.Saddle.Side.map
Hex.Honey.Pendants.Bundle.hit
Hex.Honey.Pendants.Bundle.home
Hex.Honey.Pendants.Bundle.onto
Hex.Honey.Pendants.Bundle.within
Hex.Honey.Pendants.Bundle.with_leg
Hex.Honey.Pendants.Bundle.bare
Hex.Honey.Pendants.Recognized.avoid
Hex.Honey.Pendants.Recognized.recover
Hex.Honey.Pendants.Recognized.rigid
Hex.Honey.Pendants.short12
Hex.Honey.Pendants.Pendant.compare
Hex.Honey.Pendants.Pendant.equal
Hex.Honey.Pendants.Pendant.pin
Hex.Honey.Pendants.stem_sub
Hex.Honey.Pendants.stem_forward
Hex.Honey.Pendants.stem_map
Hex.Honey.Pendants.Spread.anchor
Hex.Honey.Pendants.Spread.project
Hex.Honey.Pendants.Bundle.fold
Hex.Honey.Pendants.Ready.rigid
Hex.Honey.Pendants.Bundle.read
Hex.Honey.Pendants.Ready.matches
Hex.Honey.Pendants.frame_map
Hex.Honey.Pendants.Ready.frames
Hex.Honey.Pendants.Ready.pins
Hex.Honey.Pendants.Ready.at_pin
Hex.Honey.Pendants.Ready.cardinal
Hex.Honey.Pendants.in_fibre
Hex.Honey.Pendants.Spread.own
Hex.Honey.Pendants.Spread.fixed
Hex.Honey.Pendants.Spread.includes
Hex.Honey.Pendants.Spread.volume
Hex.Honey.Grow.Saddle.half_twelve
Hex.Honey.Grow.Saddle.keep_twelve
Hex.Honey.Grow.Saddle.exchange_twelve
Hex.Honey.Grow.Saddle.mirrors_twelve
Hex.Honey.Grow.Saddle.symmetries_twelve
Hex.Honey.Grow.Saddle.two_cases
Hex.Honey.Grow.Saddle.two_direct
Hex.Honey.Grow.no_slot0in0
Hex.Honey.Grow.no_slot0in1
Hex.Honey.Grow.no_slot0in2
Hex.Honey.Grow.no_slot0in3
Hex.Honey.Grow.no_slot0in4
Hex.Honey.Grow.no_slot0in5
Hex.Honey.Grow.no_slot0in6
Hex.Honey.Grow.no_slot0in7
Hex.Honey.Grow.no_slot1in0
Hex.Honey.Grow.no_slot1in1
Hex.Honey.Grow.no_slot1in2
Hex.Honey.Grow.no_slot1in3
Hex.Honey.Grow.no_slot1in4
Hex.Honey.Grow.no_slot1in5
Hex.Honey.Grow.no_slot1in6
Hex.Honey.Grow.no_slot1in7
Hex.Honey.Grow.no_slot2in0
Hex.Honey.Grow.no_slot2in1
Hex.Honey.Grow.no_slot2in2
Hex.Honey.Grow.no_slot2in3
Hex.Honey.Grow.no_slot2in4
Hex.Honey.Grow.no_slot2in5
Hex.Honey.Grow.no_slot2in6
Hex.Honey.Grow.no_slot2in7
Hex.Honey.Grow.no_slot3in0
Hex.Honey.Grow.no_slot3in1
Hex.Honey.Grow.no_slot3in2
Hex.Honey.Grow.no_slot3in3
Hex.Honey.Grow.no_slot3in4
Hex.Honey.Grow.no_slot3in5
Hex.Honey.Grow.no_slot3in6
Hex.Honey.Grow.no_slot3in7
Hex.Honey.World.over_three
Hex.Honey.World.exact_three
Hex.Honey.Congruent.class12
Hex.Honey.Class12.read
Hex.Honey.partition12
Hex.Honey.Grow.follows_of_move
Hex.Honey.Grow.Follows.apart
Hex.Honey.Grow.keeps_of_aligned
Hex.Honey.Grow.Quad12.follow
Hex.Honey.Grow.star_orders
Hex.Honey.World.four_by_phase
Hex.Honey.World.full_hub
Hex.Honey.Grow.StarBoard.add
Hex.Honey.Grow.StarPanel.far
Hex.Honey.Grow.StarPanel.free
Hex.Honey.Grow.StarPanel.size
Hex.Honey.Grow.left_more
Hex.Honey.QuotientData.CenterTable.start_site
Hex.Honey.QuotientData.CenterTable.seed
Hex.Honey.World.side_of_four
Hex.Honey.StarStage.join4
Hex.Honey.union_sizes4
Hex.Honey.fresh4
Hex.Honey.Grow.Saddle.certify_board
Hex.Honey.Grow.Saddle.empty_stats
Hex.Honey.Grow.Saddle.total_stats
Hex.Honey.Grow.Saddle.separated_parts
Hex.Honey.Grow.Saddle.pair_cover
Hex.Honey.Buffered.map
Hex.Honey.buffered_of_sides
Hex.Honey.World.off_other_clip
Hex.Honey.World.balanced_unique
Hex.Honey.Grow.Middle12.verified
Hex.Honey.Grow.Middle12.covered
Hex.Honey.Grow.Middle12.report
Hex.Honey.no_nest
Hex.Honey.World.three_is_clip
Hex.Honey.SolidOn.obtain
Hex.Honey.Credit.open_pair
Hex.Honey.World.in_hubSet
Hex.Honey.World.in_sinkSet
Hex.Honey.World.union_areas
Hex.Honey.World.Rooted.ordinary_side
Hex.Honey.World.Rooted.pair_flow
Hex.Honey.World.Rooted.reverse_flow
Hex.Honey.World.Rooted.on_arrow
Hex.Honey.World.Rooted.sink_out
Hex.Honey.World.Rooted.hub_out
Hex.Honey.Grow.Saddle.good_page
Hex.Honey.Grow.Saddle.best4_fixed
Hex.Honey.Grow.Saddle.Good.rigid
Hex.Honey.Grow.Saddle.all_separate
Hex.Honey.Grow.Saddle.extend_page
Hex.Honey.Grow.Page12c0.review
Hex.Honey.Grow.Page12c0.markers
Hex.Honey.Grow.Page12c0.ready
Hex.Honey.Grow.Page12c0.cover
Hex.Honey.Grow.Page12c1.review
Hex.Honey.Grow.Page12c1.markers
Hex.Honey.Grow.Page12c1.ready
Hex.Honey.Grow.Page12c1.cover
Hex.Honey.Grow.Page12c2.review
Hex.Honey.Grow.Page12c2.markers
Hex.Honey.Grow.Page12c2.ready
Hex.Honey.Grow.Page12c2.cover
Hex.Honey.Grow.Page12c3.review
Hex.Honey.Grow.Page12c3.markers
Hex.Honey.Grow.Page12c3.ready
Hex.Honey.Grow.Page12c3.cover
Hex.Honey.Grow.Page12c4.review
Hex.Honey.Grow.Page12c4.markers
Hex.Honey.Grow.Page12c4.ready
Hex.Honey.Grow.Page12c4.cover
Hex.Honey.Grow.Page12c5.review
Hex.Honey.Grow.Page12c5.markers
Hex.Honey.Grow.Page12c5.ready
Hex.Honey.Grow.Page12c5.cover
Hex.Honey.Grow.Page12c6.review
Hex.Honey.Grow.Page12c6.markers
Hex.Honey.Grow.Page12c6.ready
Hex.Honey.Grow.Page12c6.cover
Hex.Honey.Grow.Page12c7.review
Hex.Honey.Grow.Page12c7.markers
Hex.Honey.Grow.Page12c7.ready
Hex.Honey.Grow.Page12c7.cover
Hex.Honey.Grow.Pair12c0p01.rule
Hex.Honey.Grow.Pair12c0p01.closed
Hex.Honey.Grow.Pair12c0p02.rule
Hex.Honey.Grow.Pair12c0p02.closed
Hex.Honey.Grow.Pair12c0p03.rule
Hex.Honey.Grow.Pair12c0p03.closed
Hex.Honey.Grow.Pair12c1p01.rule
Hex.Honey.Grow.Pair12c1p01.closed
Hex.Honey.Grow.Pair12c1p02.rule
Hex.Honey.Grow.Pair12c1p02.closed
Hex.Honey.Grow.Pair12c1p12.rule
Hex.Honey.Grow.Pair12c1p12.closed
Hex.Honey.Grow.Pair12c2p01.rule
Hex.Honey.Grow.Pair12c2p01.closed
Hex.Honey.Grow.Pair12c2p02.rule
Hex.Honey.Grow.Pair12c2p02.closed
Hex.Honey.Grow.Pair12c2p03.rule
Hex.Honey.Grow.Pair12c2p03.closed
Hex.Honey.Grow.Pair12c2p12.rule
Hex.Honey.Grow.Pair12c2p12.closed
Hex.Honey.Grow.Pair12c4p01.rule
Hex.Honey.Grow.Pair12c4p01.closed
Hex.Honey.Grow.Pair12c4p02.rule
Hex.Honey.Grow.Pair12c4p02.closed
Hex.Honey.Grow.Pair12c4p03.rule
Hex.Honey.Grow.Pair12c4p03.closed
Hex.Honey.Grow.Pair12c4p04.rule
Hex.Honey.Grow.Pair12c4p04.closed
Hex.Honey.Grow.Pair12c4p12.rule
Hex.Honey.Grow.Pair12c4p12.closed
Hex.Honey.Grow.Pair12c4p13.rule
Hex.Honey.Grow.Pair12c4p13.closed
Hex.Honey.Grow.Pair12c4p14.rule
Hex.Honey.Grow.Pair12c4p14.closed
Hex.Honey.Grow.Pair12c4p23.rule
Hex.Honey.Grow.Pair12c4p23.closed
Hex.Honey.Grow.Pair12c4p24.rule
Hex.Honey.Grow.Pair12c4p24.closed
Hex.Honey.Grow.Pair12c4p34.rule
Hex.Honey.Grow.Pair12c4p34.closed
Hex.Honey.Grow.Pair12c5p01.rule
Hex.Honey.Grow.Pair12c5p01.closed
Hex.Honey.Grow.Pair12c5p02.rule
Hex.Honey.Grow.Pair12c5p02.closed
Hex.Honey.Grow.Pair12c5p03.rule
Hex.Honey.Grow.Pair12c5p03.closed
Hex.Honey.Grow.Pair12c5p04.rule
Hex.Honey.Grow.Pair12c5p04.closed
Hex.Honey.Grow.Pair12c5p05.rule
Hex.Honey.Grow.Pair12c5p05.closed
Hex.Honey.Grow.Pair12c5p12.rule
Hex.Honey.Grow.Pair12c5p12.closed
Hex.Honey.Grow.Pair12c5p13.rule
Hex.Honey.Grow.Pair12c5p13.closed
Hex.Honey.Grow.Pair12c5p14.rule
Hex.Honey.Grow.Pair12c5p14.closed
Hex.Honey.Grow.Pair12c5p24.rule
Hex.Honey.Grow.Pair12c5p24.closed
Hex.Honey.Grow.Pair12c6p01.rule
Hex.Honey.Grow.Pair12c6p01.closed
Hex.Honey.Grow.Pair12c6p02.rule
Hex.Honey.Grow.Pair12c6p02.closed
Hex.Honey.Grow.Pair12c6p03.rule
Hex.Honey.Grow.Pair12c6p03.closed
Hex.Honey.Grow.Pair12c6p04.rule
Hex.Honey.Grow.Pair12c6p04.closed
Hex.Honey.Grow.Pair12c6p05.rule
Hex.Honey.Grow.Pair12c6p05.closed
Hex.Honey.Grow.Pair12c6p12.rule
Hex.Honey.Grow.Pair12c6p12.closed
Hex.Honey.Grow.Pair12c6p13.rule
Hex.Honey.Grow.Pair12c6p13.closed
Hex.Honey.Grow.Pair12c6p15.rule
Hex.Honey.Grow.Pair12c6p15.closed
Hex.Honey.Grow.Pair12c6p23.rule
Hex.Honey.Grow.Pair12c6p23.closed
Hex.Honey.Grow.Pair12c7p01.rule
Hex.Honey.Grow.Pair12c7p01.closed
Hex.Honey.Pendants.chart_back
Hex.Honey.Pendants.image_connected
Hex.Honey.Pendants.EndAt.map
Hex.Honey.Pendants.Mouth.map
Hex.Honey.Pendants.Pendant.map
Hex.Honey.Pendants.Pendant.enter
Hex.Honey.Grow.listed12A
Hex.Honey.Grow.positive12A
Hex.Honey.Grow.listed12B
Hex.Honey.Grow.positive12B
Hex.Honey.Grow.listed12C
Hex.Honey.Grow.positive12C
Hex.Honey.Grow.listed12D
Hex.Honey.Grow.positive12D
Hex.Honey.World.placed_gate_inj
Hex.Honey.World.image_area_ne
Hex.Honey.World.place_joint
Hex.Honey.World.place_degrees_le
Hex.Honey.World.place_degrees
Hex.Honey.Grow.side6D_pass
Hex.Honey.Grow.Rack12c0p0.screen
Hex.Honey.Grow.Rack12c0p0.board
Hex.Honey.Grow.Rack12c0p0.shelf
Hex.Honey.Grow.Rack12c0p0x0.limb
Hex.Honey.Grow.Rack12c0p0x0.board
Hex.Honey.Grow.Rack12c0p0x12.limb
Hex.Honey.Grow.Rack12c0p0x12.board
Hex.Honey.Grow.Rack12c0p0x24.limb
Hex.Honey.Grow.Rack12c0p0x24.board
Hex.Honey.Grow.Rack12c0p0x36.limb
Hex.Honey.Grow.Rack12c0p0x36.board
Hex.Honey.Grow.Rack12c0p0x48.limb
Hex.Honey.Grow.Rack12c0p0x48.board
Hex.Honey.Grow.Rack12c0p0x60.limb
Hex.Honey.Grow.Rack12c0p0x60.board
Hex.Honey.Grow.Rack12c0p0x72.limb
Hex.Honey.Grow.Rack12c0p0x72.board
Hex.Honey.Grow.Rack12c0p0x84.limb
Hex.Honey.Grow.Rack12c0p0x84.board
Hex.Honey.Grow.Rack12c0p1.screen
Hex.Honey.Grow.Rack12c0p1.board
Hex.Honey.Grow.Rack12c0p1.shelf
Hex.Honey.Grow.Rack12c0p1x0.limb
Hex.Honey.Grow.Rack12c0p1x0.board
Hex.Honey.Grow.Rack12c0p1x12.limb
Hex.Honey.Grow.Rack12c0p1x12.board
Hex.Honey.Grow.Rack12c0p1x24.limb
Hex.Honey.Grow.Rack12c0p1x24.board
Hex.Honey.Grow.Rack12c0p1x36.limb
Hex.Honey.Grow.Rack12c0p1x36.board
Hex.Honey.Grow.Rack12c0p1x48.limb
Hex.Honey.Grow.Rack12c0p1x48.board
Hex.Honey.Grow.Rack12c0p1x60.limb
Hex.Honey.Grow.Rack12c0p1x60.board
Hex.Honey.Grow.Rack12c0p1x72.limb
Hex.Honey.Grow.Rack12c0p1x72.board
Hex.Honey.Grow.Rack12c0p1x84.limb
Hex.Honey.Grow.Rack12c0p1x84.board
Hex.Honey.Grow.Rack12c0p2.screen
Hex.Honey.Grow.Rack12c0p2.board
Hex.Honey.Grow.Rack12c0p2.shelf
Hex.Honey.Grow.Rack12c0p2x0.limb
Hex.Honey.Grow.Rack12c0p2x0.board
Hex.Honey.Grow.Rack12c0p2x12.limb
Hex.Honey.Grow.Rack12c0p2x12.board
Hex.Honey.Grow.Rack12c0p2x24.limb
Hex.Honey.Grow.Rack12c0p2x24.board
Hex.Honey.Grow.Rack12c0p2x36.limb
Hex.Honey.Grow.Rack12c0p2x36.board
Hex.Honey.Grow.Rack12c0p2x48.limb
Hex.Honey.Grow.Rack12c0p2x48.board
Hex.Honey.Grow.Rack12c0p2x60.limb
Hex.Honey.Grow.Rack12c0p2x60.board
Hex.Honey.Grow.Rack12c0p2x72.limb
Hex.Honey.Grow.Rack12c0p2x72.board
Hex.Honey.Grow.Rack12c0p2x84.limb
Hex.Honey.Grow.Rack12c0p2x84.board
Hex.Honey.Grow.Rack12c0p3.screen
Hex.Honey.Grow.Rack12c0p3.board
Hex.Honey.Grow.Rack12c0p3.shelf
Hex.Honey.Grow.Rack12c0p3x0.limb
Hex.Honey.Grow.Rack12c0p3x0.board
Hex.Honey.Grow.Rack12c0p3x12.limb
Hex.Honey.Grow.Rack12c0p3x12.board
Hex.Honey.Grow.Rack12c0p3x24.limb
Hex.Honey.Grow.Rack12c0p3x24.board
Hex.Honey.Grow.Rack12c0p3x36.limb
Hex.Honey.Grow.Rack12c0p3x36.board
Hex.Honey.Grow.Rack12c0p3x48.limb
Hex.Honey.Grow.Rack12c0p3x48.board
Hex.Honey.Grow.Rack12c0p3x60.limb
Hex.Honey.Grow.Rack12c0p3x60.board
Hex.Honey.Grow.Rack12c0p3x72.limb
Hex.Honey.Grow.Rack12c0p3x72.board
Hex.Honey.Grow.Rack12c0p3x84.limb
Hex.Honey.Grow.Rack12c0p3x84.board
Hex.Honey.Grow.Rack12c1p0.screen
Hex.Honey.Grow.Rack12c1p0.board
Hex.Honey.Grow.Rack12c1p0.shelf
Hex.Honey.Grow.Rack12c1p0x0.limb
Hex.Honey.Grow.Rack12c1p0x0.board
Hex.Honey.Grow.Rack12c1p0x12.limb
Hex.Honey.Grow.Rack12c1p0x12.board
Hex.Honey.Grow.Rack12c1p0x24.limb
Hex.Honey.Grow.Rack12c1p0x24.board
Hex.Honey.Grow.Rack12c1p0x36.limb
Hex.Honey.Grow.Rack12c1p0x36.board
Hex.Honey.Grow.Rack12c1p0x48.limb
Hex.Honey.Grow.Rack12c1p0x48.board
Hex.Honey.Grow.Rack12c1p0x60.limb
Hex.Honey.Grow.Rack12c1p0x60.board
Hex.Honey.Grow.Rack12c1p0x72.limb
Hex.Honey.Grow.Rack12c1p0x72.board
Hex.Honey.Grow.Rack12c1p0x84.limb
Hex.Honey.Grow.Rack12c1p0x84.board
Hex.Honey.Grow.Rack12c1p1.screen
Hex.Honey.Grow.Rack12c1p1.board
Hex.Honey.Grow.Rack12c1p1.shelf
Hex.Honey.Grow.Rack12c1p1x0.limb
Hex.Honey.Grow.Rack12c1p1x0.board
Hex.Honey.Grow.Rack12c1p1x12.limb
Hex.Honey.Grow.Rack12c1p1x12.board
Hex.Honey.Grow.Rack12c1p1x24.limb
Hex.Honey.Grow.Rack12c1p1x24.board
Hex.Honey.Grow.Rack12c1p1x36.limb
Hex.Honey.Grow.Rack12c1p1x36.board
Hex.Honey.Grow.Rack12c1p2.screen
Hex.Honey.Grow.Rack12c1p2.board
Hex.Honey.Grow.Rack12c1p2.shelf
Hex.Honey.Grow.Rack12c1p2x0.limb
Hex.Honey.Grow.Rack12c1p2x0.board
Hex.Honey.Grow.Rack12c1p2x12.limb
Hex.Honey.Grow.Rack12c1p2x12.board
Hex.Honey.Grow.Rack12c1p2x24.limb
Hex.Honey.Grow.Rack12c1p2x24.board
Hex.Honey.Grow.Rack12c1p2x36.limb
Hex.Honey.Grow.Rack12c1p2x36.board
Hex.Honey.Grow.Rack12c1p2x48.limb
Hex.Honey.Grow.Rack12c1p2x48.board
Hex.Honey.Grow.Rack12c1p2x60.limb
Hex.Honey.Grow.Rack12c1p2x60.board
Hex.Honey.Grow.Rack12c1p2x72.limb
Hex.Honey.Grow.Rack12c1p2x72.board
Hex.Honey.Grow.Rack12c1p2x84.limb
Hex.Honey.Grow.Rack12c1p2x84.board
Hex.Honey.Grow.Rack12c2p0.screen
Hex.Honey.Grow.Rack12c2p0.board
Hex.Honey.Grow.Rack12c2p0.shelf
Hex.Honey.Grow.Rack12c2p0x0.limb
Hex.Honey.Grow.Rack12c2p0x0.board
Hex.Honey.Grow.Rack12c2p0x12.limb
Hex.Honey.Grow.Rack12c2p0x12.board
Hex.Honey.Grow.Rack12c2p0x24.limb
Hex.Honey.Grow.Rack12c2p0x24.board
Hex.Honey.Grow.Rack12c2p0x36.limb
Hex.Honey.Grow.Rack12c2p0x36.board
Hex.Honey.Grow.Rack12c2p0x48.limb
Hex.Honey.Grow.Rack12c2p0x48.board
Hex.Honey.Grow.Rack12c2p0x60.limb
Hex.Honey.Grow.Rack12c2p0x60.board
Hex.Honey.Grow.Rack12c2p0x72.limb
Hex.Honey.Grow.Rack12c2p0x72.board
Hex.Honey.Grow.Rack12c2p0x84.limb
Hex.Honey.Grow.Rack12c2p0x84.board
Hex.Honey.Grow.Rack12c2p1.screen
Hex.Honey.Grow.Rack12c2p1.board
Hex.Honey.Grow.Rack12c2p1.shelf
Hex.Honey.Grow.Rack12c2p1x0.limb
Hex.Honey.Grow.Rack12c2p1x0.board
Hex.Honey.Grow.Rack12c2p1x12.limb
Hex.Honey.Grow.Rack12c2p1x12.board
Hex.Honey.Grow.Rack12c2p1x24.limb
Hex.Honey.Grow.Rack12c2p1x24.board
Hex.Honey.Grow.Rack12c2p1x36.limb
Hex.Honey.Grow.Rack12c2p1x36.board
Hex.Honey.Grow.Rack12c2p1x48.limb
Hex.Honey.Grow.Rack12c2p1x48.board
Hex.Honey.Grow.Rack12c2p1x60.limb
Hex.Honey.Grow.Rack12c2p1x60.board
Hex.Honey.Grow.Rack12c2p1x72.limb
Hex.Honey.Grow.Rack12c2p1x72.board
Hex.Honey.Grow.Rack12c2p1x84.limb
Hex.Honey.Grow.Rack12c2p1x84.board
Hex.Honey.Grow.Rack12c2p2.screen
Hex.Honey.Grow.Rack12c2p2.board
Hex.Honey.Grow.Rack12c2p2.shelf
Hex.Honey.Grow.Rack12c2p2x0.limb
Hex.Honey.Grow.Rack12c2p2x0.board
Hex.Honey.Grow.Rack12c2p2x12.limb
Hex.Honey.Grow.Rack12c2p2x12.board
Hex.Honey.Grow.Rack12c2p2x24.limb
Hex.Honey.Grow.Rack12c2p2x24.board
Hex.Honey.Grow.Rack12c2p2x36.limb
Hex.Honey.Grow.Rack12c2p2x36.board
Hex.Honey.Grow.Rack12c2p2x48.limb
Hex.Honey.Grow.Rack12c2p2x48.board
Hex.Honey.Grow.Rack12c2p2x60.limb
Hex.Honey.Grow.Rack12c2p2x60.board
Hex.Honey.Grow.Rack12c2p2x72.limb
Hex.Honey.Grow.Rack12c2p2x72.board
Hex.Honey.Grow.Rack12c2p2x84.limb
Hex.Honey.Grow.Rack12c2p2x84.board
Hex.Honey.Grow.Rack12c2p3.screen
Hex.Honey.Grow.Rack12c2p3.board
Hex.Honey.Grow.Rack12c2p3.shelf
Hex.Honey.Grow.Rack12c2p3x0.limb
Hex.Honey.Grow.Rack12c2p3x0.board
Hex.Honey.Grow.Rack12c2p3x12.limb
Hex.Honey.Grow.Rack12c2p3x12.board
Hex.Honey.Grow.Rack12c2p3x24.limb
Hex.Honey.Grow.Rack12c2p3x24.board
Hex.Honey.Grow.Rack12c2p3x36.limb
Hex.Honey.Grow.Rack12c2p3x36.board
Hex.Honey.Grow.Rack12c2p3x48.limb
Hex.Honey.Grow.Rack12c2p3x48.board
Hex.Honey.Grow.Rack12c2p3x60.limb
Hex.Honey.Grow.Rack12c2p3x60.board
Hex.Honey.Grow.Rack12c2p3x72.limb
Hex.Honey.Grow.Rack12c2p3x72.board
Hex.Honey.Grow.Rack12c2p3x84.limb
Hex.Honey.Grow.Rack12c2p3x84.board
Hex.Honey.Grow.Rack12c4p0.screen
Hex.Honey.Grow.Rack12c4p0.board
Hex.Honey.Grow.Rack12c4p0.shelf
Hex.Honey.Grow.Rack12c4p0x0.limb
Hex.Honey.Grow.Rack12c4p0x0.board
Hex.Honey.Grow.Rack12c4p0x12.limb
Hex.Honey.Grow.Rack12c4p0x12.board
Hex.Honey.Grow.Rack12c4p1.screen
Hex.Honey.Grow.Rack12c4p1.board
Hex.Honey.Grow.Rack12c4p1.shelf
Hex.Honey.Grow.Rack12c4p1x0.limb
Hex.Honey.Grow.Rack12c4p1x0.board
Hex.Honey.Grow.Rack12c4p1x12.limb
Hex.Honey.Grow.Rack12c4p1x12.board
Hex.Honey.Grow.Rack12c4p2.screen
Hex.Honey.Grow.Rack12c4p2.board
Hex.Honey.Grow.Rack12c4p2.shelf
Hex.Honey.Grow.Rack12c4p2x0.limb
Hex.Honey.Grow.Rack12c4p2x0.board
Hex.Honey.Grow.Rack12c4p2x12.limb
Hex.Honey.Grow.Rack12c4p2x12.board
Hex.Honey.Grow.Rack12c4p2x24.limb
Hex.Honey.Grow.Rack12c4p2x24.board
Hex.Honey.Grow.Rack12c4p2x36.limb
Hex.Honey.Grow.Rack12c4p2x36.board
Hex.Honey.Grow.Rack12c4p2x48.limb
Hex.Honey.Grow.Rack12c4p2x48.board
Hex.Honey.Grow.Rack12c4p2x60.limb
Hex.Honey.Grow.Rack12c4p2x60.board
Hex.Honey.Grow.Rack12c4p2x72.limb
Hex.Honey.Grow.Rack12c4p2x72.board
Hex.Honey.Grow.Rack12c4p2x84.limb
Hex.Honey.Grow.Rack12c4p2x84.board
Hex.Honey.Grow.Rack12c4p3.screen
Hex.Honey.Grow.Rack12c4p3.board
Hex.Honey.Grow.Rack12c4p3.shelf
Hex.Honey.Grow.Rack12c4p3x0.limb
Hex.Honey.Grow.Rack12c4p3x0.board
Hex.Honey.Grow.Rack12c4p3x12.limb
Hex.Honey.Grow.Rack12c4p3x12.board
Hex.Honey.Grow.Rack12c4p4.screen
Hex.Honey.Grow.Rack12c4p4.board
Hex.Honey.Grow.Rack12c4p4.shelf
Hex.Honey.Grow.Rack12c4p4x0.limb
Hex.Honey.Grow.Rack12c4p4x0.board
Hex.Honey.Grow.Rack12c4p4x12.limb
Hex.Honey.Grow.Rack12c4p4x12.board
Hex.Honey.Grow.Rack12c4p4x24.limb
Hex.Honey.Grow.Rack12c4p4x24.board
Hex.Honey.Grow.Rack12c4p4x36.limb
Hex.Honey.Grow.Rack12c4p4x36.board
Hex.Honey.Grow.Rack12c4p4x48.limb
Hex.Honey.Grow.Rack12c4p4x48.board
Hex.Honey.Grow.Rack12c5p0.screen
Hex.Honey.Grow.Rack12c5p0.board
Hex.Honey.Grow.Rack12c5p0.shelf
Hex.Honey.Grow.Rack12c5p0x0.limb
Hex.Honey.Grow.Rack12c5p0x0.board
Hex.Honey.Grow.Rack12c5p0x12.limb
Hex.Honey.Grow.Rack12c5p0x12.board
Hex.Honey.Grow.Rack12c5p0x24.limb
Hex.Honey.Grow.Rack12c5p0x24.board
Hex.Honey.Grow.Rack12c5p0x36.limb
Hex.Honey.Grow.Rack12c5p0x36.board
Hex.Honey.Grow.Rack12c5p0x48.limb
Hex.Honey.Grow.Rack12c5p0x48.board
Hex.Honey.Grow.Rack12c5p1.screen
Hex.Honey.Grow.Rack12c5p1.board
Hex.Honey.Grow.Rack12c5p1.shelf
Hex.Honey.Grow.Rack12c5p1x0.limb
Hex.Honey.Grow.Rack12c5p1x0.board
Hex.Honey.Grow.Rack12c5p1x12.limb
Hex.Honey.Grow.Rack12c5p1x12.board
Hex.Honey.Grow.Rack12c5p1x24.limb
Hex.Honey.Grow.Rack12c5p1x24.board
Hex.Honey.Grow.Rack12c5p1x36.limb
Hex.Honey.Grow.Rack12c5p1x36.board
Hex.Honey.Grow.Rack12c5p1x48.limb
Hex.Honey.Grow.Rack12c5p1x48.board
Hex.Honey.Grow.Rack12c5p1x60.limb
Hex.Honey.Grow.Rack12c5p1x60.board
Hex.Honey.Grow.Rack12c5p2.screen
Hex.Honey.Grow.Rack12c5p2.board
Hex.Honey.Grow.Rack12c5p2.shelf
Hex.Honey.Grow.Rack12c5p2x0.limb
Hex.Honey.Grow.Rack12c5p2x0.board
Hex.Honey.Grow.Rack12c5p2x12.limb
Hex.Honey.Grow.Rack12c5p2x12.board
Hex.Honey.Grow.Rack12c5p2x24.limb
Hex.Honey.Grow.Rack12c5p2x24.board
Hex.Honey.Grow.Rack12c5p2x36.limb
Hex.Honey.Grow.Rack12c5p2x36.board
Hex.Honey.Grow.Rack12c5p2x48.limb
Hex.Honey.Grow.Rack12c5p2x48.board
Hex.Honey.Grow.Rack12c5p2x60.limb
Hex.Honey.Grow.Rack12c5p2x60.board
Hex.Honey.Grow.Rack12c5p2x72.limb
Hex.Honey.Grow.Rack12c5p2x72.board
Hex.Honey.Grow.Rack12c5p2x84.limb
Hex.Honey.Grow.Rack12c5p2x84.board
Hex.Honey.Grow.Rack12c5p3.screen
Hex.Honey.Grow.Rack12c5p3.board
Hex.Honey.Grow.Rack12c5p3.shelf
Hex.Honey.Grow.Rack12c5p3x0.limb
Hex.Honey.Grow.Rack12c5p3x0.board
Hex.Honey.Grow.Rack12c5p3x12.limb
Hex.Honey.Grow.Rack12c5p3x12.board
Hex.Honey.Grow.Rack12c5p3x24.limb
Hex.Honey.Grow.Rack12c5p3x24.board
Hex.Honey.Grow.Rack12c5p3x36.limb
Hex.Honey.Grow.Rack12c5p3x36.board
Hex.Honey.Grow.Rack12c5p3x48.limb
Hex.Honey.Grow.Rack12c5p3x48.board
Hex.Honey.Grow.Rack12c5p3x60.limb
Hex.Honey.Grow.Rack12c5p3x60.board
Hex.Honey.Grow.Rack12c5p4.screen
Hex.Honey.Grow.Rack12c5p4.board
Hex.Honey.Grow.Rack12c5p4.shelf
Hex.Honey.Grow.Rack12c5p4x0.limb
Hex.Honey.Grow.Rack12c5p4x0.board
Hex.Honey.Grow.Rack12c5p4x12.limb
Hex.Honey.Grow.Rack12c5p4x12.board
Hex.Honey.Grow.Rack12c5p4x24.limb
Hex.Honey.Grow.Rack12c5p4x24.board
Hex.Honey.Grow.Rack12c5p4x36.limb
Hex.Honey.Grow.Rack12c5p4x36.board
Hex.Honey.Grow.Rack12c5p4x48.limb
Hex.Honey.Grow.Rack12c5p4x48.board
Hex.Honey.Grow.Rack12c5p4x60.limb
Hex.Honey.Grow.Rack12c5p4x60.board
Hex.Honey.Grow.Rack12c5p4x72.limb
Hex.Honey.Grow.Rack12c5p4x72.board
Hex.Honey.Grow.Rack12c5p4x84.limb
Hex.Honey.Grow.Rack12c5p4x84.board
Hex.Honey.Grow.Rack12c5p5.screen
Hex.Honey.Grow.Rack12c5p5.board
Hex.Honey.Grow.Rack12c5p5.shelf
Hex.Honey.Grow.Rack12c5p5x0.limb
Hex.Honey.Grow.Rack12c5p5x0.board
Hex.Honey.Grow.Rack12c5p5x12.limb
Hex.Honey.Grow.Rack12c5p5x12.board
Hex.Honey.Grow.Rack12c5p5x24.limb
Hex.Honey.Grow.Rack12c5p5x24.board
Hex.Honey.Grow.Rack12c5p5x36.limb
Hex.Honey.Grow.Rack12c5p5x36.board
Hex.Honey.Grow.Rack12c5p5x48.limb
Hex.Honey.Grow.Rack12c5p5x48.board
Hex.Honey.Grow.Rack12c6p0.screen
Hex.Honey.Grow.Rack12c6p0.board
Hex.Honey.Grow.Rack12c6p0.shelf
Hex.Honey.Grow.Rack12c6p0x0.limb
Hex.Honey.Grow.Rack12c6p0x0.board
Hex.Honey.Grow.Rack12c6p0x12.limb
Hex.Honey.Grow.Rack12c6p0x12.board
Hex.Honey.Grow.Rack12c6p0x24.limb
Hex.Honey.Grow.Rack12c6p0x24.board
Hex.Honey.Grow.Rack12c6p0x36.limb
Hex.Honey.Grow.Rack12c6p0x36.board
Hex.Honey.Grow.Rack12c6p0x48.limb
Hex.Honey.Grow.Rack12c6p0x48.board
Hex.Honey.Grow.Rack12c6p0x60.limb
Hex.Honey.Grow.Rack12c6p0x60.board
Hex.Honey.Grow.Rack12c6p0x72.limb
Hex.Honey.Grow.Rack12c6p0x72.board
Hex.Honey.Grow.Rack12c6p0x84.limb
Hex.Honey.Grow.Rack12c6p0x84.board
Hex.Honey.Grow.Rack12c6p1.screen
Hex.Honey.Grow.Rack12c6p1.board
Hex.Honey.Grow.Rack12c6p1.shelf
Hex.Honey.Grow.Rack12c6p1x0.limb
Hex.Honey.Grow.Rack12c6p1x0.board
Hex.Honey.Grow.Rack12c6p1x12.limb
Hex.Honey.Grow.Rack12c6p1x12.board
Hex.Honey.Grow.Rack12c6p1x24.limb
Hex.Honey.Grow.Rack12c6p1x24.board
Hex.Honey.Grow.Rack12c6p1x36.limb
Hex.Honey.Grow.Rack12c6p1x36.board
Hex.Honey.Grow.Rack12c6p1x48.limb
Hex.Honey.Grow.Rack12c6p1x48.board
Hex.Honey.Grow.Rack12c6p2.screen
Hex.Honey.Grow.Rack12c6p2.board
Hex.Honey.Grow.Rack12c6p2.shelf
Hex.Honey.Grow.Rack12c6p2x0.limb
Hex.Honey.Grow.Rack12c6p2x0.board
Hex.Honey.Grow.Rack12c6p2x12.limb
Hex.Honey.Grow.Rack12c6p2x12.board
Hex.Honey.Grow.Rack12c6p2x24.limb
Hex.Honey.Grow.Rack12c6p2x24.board
Hex.Honey.Grow.Rack12c6p2x36.limb
Hex.Honey.Grow.Rack12c6p2x36.board
Hex.Honey.Grow.Rack12c6p2x48.limb
Hex.Honey.Grow.Rack12c6p2x48.board
Hex.Honey.Grow.Rack12c6p3.screen
Hex.Honey.Grow.Rack12c6p3.board
Hex.Honey.Grow.Rack12c6p3.shelf
Hex.Honey.Grow.Rack12c6p3x0.limb
Hex.Honey.Grow.Rack12c6p3x0.board
Hex.Honey.Grow.Rack12c6p3x12.limb
Hex.Honey.Grow.Rack12c6p3x12.board
Hex.Honey.Grow.Rack12c6p3x24.limb
Hex.Honey.Grow.Rack12c6p3x24.board
Hex.Honey.Grow.Rack12c6p3x36.limb
Hex.Honey.Grow.Rack12c6p3x36.board
Hex.Honey.Grow.Rack12c6p3x48.limb
Hex.Honey.Grow.Rack12c6p3x48.board
Hex.Honey.Grow.Rack12c6p4.screen
Hex.Honey.Grow.Rack12c6p4.board
Hex.Honey.Grow.Rack12c6p4.shelf
Hex.Honey.Grow.Rack12c6p4x0.limb
Hex.Honey.Grow.Rack12c6p4x0.board
Hex.Honey.Grow.Rack12c6p4x12.limb
Hex.Honey.Grow.Rack12c6p4x12.board
Hex.Honey.Grow.Rack12c6p4x24.limb
Hex.Honey.Grow.Rack12c6p4x24.board
Hex.Honey.Grow.Rack12c6p4x36.limb
Hex.Honey.Grow.Rack12c6p4x36.board
Hex.Honey.Grow.Rack12c6p4x48.limb
Hex.Honey.Grow.Rack12c6p4x48.board
Hex.Honey.Grow.Rack12c6p4x60.limb
Hex.Honey.Grow.Rack12c6p4x60.board
Hex.Honey.Grow.Rack12c6p4x72.limb
Hex.Honey.Grow.Rack12c6p4x72.board
Hex.Honey.Grow.Rack12c6p4x84.limb
Hex.Honey.Grow.Rack12c6p4x84.board
Hex.Honey.Grow.Rack12c6p5.screen
Hex.Honey.Grow.Rack12c6p5.board
Hex.Honey.Grow.Rack12c6p5.shelf
Hex.Honey.Grow.Rack12c6p5x0.limb
Hex.Honey.Grow.Rack12c6p5x0.board
Hex.Honey.Grow.Rack12c6p5x12.limb
Hex.Honey.Grow.Rack12c6p5x12.board
Hex.Honey.Grow.Rack12c6p5x24.limb
Hex.Honey.Grow.Rack12c6p5x24.board
Hex.Honey.Grow.Rack12c6p5x36.limb
Hex.Honey.Grow.Rack12c6p5x36.board
Hex.Honey.Grow.Rack12c6p5x48.limb
Hex.Honey.Grow.Rack12c6p5x48.board
Hex.Honey.Grow.Rack12c7p0.screen
Hex.Honey.Grow.Rack12c7p0.board
Hex.Honey.Grow.Rack12c7p0.shelf
Hex.Honey.Grow.Rack12c7p0x0.limb
Hex.Honey.Grow.Rack12c7p0x0.board
Hex.Honey.Grow.Rack12c7p0x12.limb
Hex.Honey.Grow.Rack12c7p0x12.board
Hex.Honey.Grow.Rack12c7p0x24.limb
Hex.Honey.Grow.Rack12c7p0x24.board
Hex.Honey.Grow.Rack12c7p0x36.limb
Hex.Honey.Grow.Rack12c7p0x36.board
Hex.Honey.Grow.Rack12c7p0x48.limb
Hex.Honey.Grow.Rack12c7p0x48.board
Hex.Honey.Grow.Rack12c7p0x60.limb
Hex.Honey.Grow.Rack12c7p0x60.board
Hex.Honey.Grow.Rack12c7p0x72.limb
Hex.Honey.Grow.Rack12c7p0x72.board
Hex.Honey.Grow.Rack12c7p0x84.limb
Hex.Honey.Grow.Rack12c7p0x84.board
Hex.Honey.Grow.Rack12c7p1.screen
Hex.Honey.Grow.Rack12c7p1.board
Hex.Honey.Grow.Rack12c7p1.shelf
Hex.Honey.Grow.Rack12c7p1x0.limb
Hex.Honey.Grow.Rack12c7p1x0.board
Hex.Honey.Grow.Rack12c7p1x12.limb
Hex.Honey.Grow.Rack12c7p1x12.board
Hex.Honey.Grow.Rack12c7p1x24.limb
Hex.Honey.Grow.Rack12c7p1x24.board
Hex.Honey.Grow.Rack12c7p1x36.limb
Hex.Honey.Grow.Rack12c7p1x36.board
Hex.Honey.Grow.Rack12c7p1x48.limb
Hex.Honey.Grow.Rack12c7p1x48.board
Hex.Honey.Grow.Rack12c7p1x60.limb
Hex.Honey.Grow.Rack12c7p1x60.board
Hex.Honey.Grow.Rack12c7p1x72.limb
Hex.Honey.Grow.Rack12c7p1x72.board
Hex.Honey.Grow.Rack12c7p1x84.limb
Hex.Honey.Grow.Rack12c7p1x84.board
Hex.Honey.Grow.Saddle.identify
Hex.Honey.Grow.Saddle.Shelf.number
Hex.Honey.Grow.Saddle.Shelf.transfer
Hex.Honey.Grow.Saddle.Test.half_iff
Hex.Honey.Grow.Saddle.Test.keep_iff
Hex.Honey.Grow.Saddle.Test.swap_iff
Hex.Honey.Grow.Saddle.Test.mirror_iff
Hex.Honey.Grow.Saddle.Test.moved_iff
Hex.Honey.Grow.Saddle.Test.stable
Hex.Honey.Grow.Saddle.Test.symmetry
Hex.Honey.Grow.Saddle.Test.old_half
Hex.Honey.Grow.directly_measured
Hex.Honey.Grow.measured_analysis
Hex.Honey.World.Rooted.root_out
Hex.Honey.World.Rooted.root_in
Hex.Honey.World.Rooted.from_hub
Hex.Honey.World.Rooted.feeder
Hex.Honey.World.Rooted.arrows_to_root
Hex.Honey.World.root_degrees
Hex.Honey.World.arrow_adj
Hex.Honey.World.adj_arrows
Hex.Honey.World.Rooted.six_next
Hex.Honey.World.Rooted.ordinary_no_test
Hex.Honey.World.gap_test
Hex.Honey.Grow.Saddle.Roster.catalogue
Hex.Honey.Grow.Saddle.Roster.number
Hex.Honey.Grow.Saddle.Roster.select
Hex.Honey.Grow.Saddle.complete12
Hex.Honey.Grow.Saddle.Charted.add
Hex.Honey.Grow.Saddle.Charted.checked
Hex.Honey.Grow.Saddle.rows_length
Hex.Honey.Grow.Saddle.number_chosen
Hex.Honey.Grow.Saddle.Badge.left_eq
Hex.Honey.Grow.Saddle.Badge.right_eq
Hex.Honey.Grow.Saddle.same_badge
Hex.Honey.Grow.Saddle.cross_badge
Hex.Honey.Grow.turns12c0
Hex.Honey.Grow.turns12c1
Hex.Honey.Grow.turns12c2
Hex.Honey.Grow.turns12c3
Hex.Honey.Grow.turns12c4
Hex.Honey.Grow.turns12c5
Hex.Honey.Grow.turns12c6
Hex.Honey.Grow.turns12c7
Hex.Honey.QuotientData.CenterTable.solid_on
Hex.Honey.Credit.anchor8
Hex.Honey.Grow.Seed12.initial
Hex.Honey.Grow.Saddle.allowed
Hex.Honey.Grow.Saddle.Sheet.moves
Hex.Honey.Grow.Saddle.Sheet.unique
Hex.Honey.Grow.Saddle.Sheet.separated
Hex.Honey.guard_cover
Hex.Honey.guard
Hex.Honey.side_meets
Hex.Honey.Grow.Arm6x10.sleeve
Hex.Honey.Grow.Arm6x13.sleeve
Hex.Honey.Grow.Arm6x20.sleeve
Hex.Honey.Grow.Arm6x21.sleeve
Hex.Honey.Grow.Arm6x22.sleeve
Hex.Honey.Grow.Arm6x23.sleeve
Hex.Honey.Grow.Arm6x24.sleeve
Hex.Honey.Grow.Arm6x25.sleeve
Hex.Honey.Grow.Arm6x27.sleeve
Hex.Honey.Grow.Arm6x28.sleeve
Hex.Honey.Grow.Arm6x29.sleeve
Hex.Honey.Grow.Arm6x32.sleeve
Hex.Honey.Grow.Arm6x38.sleeve
Hex.Honey.Grow.Arm6x50.sleeve
Hex.Honey.Grow.Arm6x51.sleeve
Hex.Honey.Grow.Arm6x52.sleeve
Hex.Honey.Grow.Arm6x53.sleeve
Hex.Honey.Grow.Arm6x54.sleeve
Hex.Honey.Grow.Arm6x55.sleeve
Hex.Honey.Grow.Arm6x56.sleeve
Hex.Honey.Grow.Arm6x58.sleeve
Hex.Honey.Grow.Arm6x59.sleeve
Hex.Honey.Grow.Saddle.MarkedAt.rigid
Hex.Honey.Grow.Saddle.Center.draw
Hex.Honey.Grow.Saddle.Center.marks
Hex.Honey.QuotientData.CenterTable.socket_end
Hex.Honey.QuotientData.CenterTable.sleeve
Hex.Honey.Grow.Star12.complete
Hex.Honey.Grow.Star12.count
Hex.Honey.Grow.Star12.count_iff
Hex.Honey.Grow.Star12.analysis
Hex.Honey.Grow.Star12.breakdown
Hex.Honey.World.whole_star
Hex.Honey.cover_star12
Hex.Honey.World.star_prop
Hex.Honey.World.star_apart
Hex.Honey.Grow.Desk12.Approved.keeper
Hex.Honey.Grow.Desk12.catalogue
Hex.Honey.World.star12_of_degree
Hex.Honey.World.star12_iff
Hex.Honey.World.Tree12.four_ports
Hex.Honey.World.trace_degree
Hex.Honey.StarStage.finish
Hex.Honey.Grow.Star12.boards
Hex.Honey.Grow.Star12.stocks
Hex.Honey.Grow.Star12.all_pairs
Hex.Honey.Grow.Star12.normalized
Hex.Honey.Grow.Star12.exact_keys
Hex.Honey.Grow.Star12.distinct
Hex.Honey.Grow.Star12.count_labeled
Hex.Honey.World.Tree12.star_leaf
Hex.Honey.Grow.Desk12.Normalizes.complete
Hex.Honey.Grow.Desk12.Normalizes.cover
Hex.Honey.Grow.Star12.signs
Hex.Honey.Grow.Star12.unique_values
Hex.Honey.Grow.Desk12.ByHalf.lower
Hex.Honey.Grow.Desk12.BySwap.lower
Hex.Honey.Grow.Desk12.ByCross.lower
Hex.Honey.Grow.mem_sidePairs
Hex.Honey.Grow.Desk12.certified_exact
Hex.Honey.Grow.Desk12.Exhaustive.mem
Hex.Honey.Grow.Desk12.Approved.located
Hex.Honey.Grow.Saddle.StarSigns.no_mirror
Hex.Honey.Grow.Saddle.StarSigns.count_axis
Hex.Honey.Grow.Saddle.StarSigns.count_half
Hex.Honey.Grow.Saddle.StarSigns.symmetric
Hex.Honey.Grow.Saddle.star_apart
Hex.Honey.Grow.Saddle.combine_symmetric
Hex.Honey.Grow.start_four
Hex.Honey.Grow.star_optimal
Hex.Honey.Grow.Desk12.Approved.sound
Hex.Honey.PortSet.live
Hex.Honey.PortSet.dis
Hex.Honey.PortSet.lives
Hex.Honey.UnusedPort.next
Hex.Honey.StateWindow.trans
Hex.Honey.OverlapAt.window
Hex.Honey.World.edge_of_states
Hex.Honey.World.window_sub
Hex.Honey.World.window_live
Hex.Honey.World.window_order
Hex.Honey.World.window_block
Hex.Honey.World.Wheel.trunk
Hex.Honey.World.even_ports
Hex.Honey.World.no_thirds
Hex.Honey.World.wheel_of_motion
Hex.Honey.World.Wheel.fixed_root
Hex.Honey.World.Wheel.outside_root
Hex.Honey.Class12.symmetric
Hex.Honey.Class12.rigid
Hex.Honey.Grow.Saddle.Test.off
Hex.Honey.Grow.Saddle.Test.of_tally
Hex.Honey.Grow.Saddle.Test.plus
Hex.Honey.Grow.Saddle.Measured.add
Hex.Honey.Grow.Saddle.definite
Hex.Honey.Grow.Saddle.all_turns
Hex.Honey.Grow.Saddle.UniqueTurns.of_test
Hex.Honey.AttachedPort.next
Hex.Honey.StarTrace.glue
Hex.Honey.StarStage.attach
Hex.Honey.World.place_adj_area
Hex.Honey.World.place_root_test
Hex.Honey.World.place_gap_one
Hex.Honey.World.place_tree12
Hex.Honey.World.tree12_intrinsic
Hex.Honey.World.tree_of_twelve
Hex.Honey.World.unique_tree_twelve
Hex.Honey.World.pull_root
Hex.Honey.World.Rooted.dual_cover
Hex.Honey.World.Rooted.eight_options
Hex.Honey.Grow.Middle12.count
Hex.Honey.Grow.Middle12.count_iff
Hex.Honey.Grow.Middle12.breakdown
Hex.Honey.Grow.exact_symmetries12
Hex.Honey.Grow.two_classes12
Hex.Honey.World.Kind12.separates
Hex.Honey.World.Tree12.unique
Hex.Honey.World.second_of_pair
Hex.Honey.World.paired_cover
Hex.Honey.World.Rooted.sole_cover
Hex.Honey.World.Rooted.six_options
Hex.Honey.WitnessSocket.carry
Hex.Honey.wide_turn
Hex.Honey.OverlapAt.incoming
Hex.Honey.World.window_end
Hex.Honey.World.window_rest
Hex.Honey.World.window_area
Hex.Honey.World.near_in_clip
Hex.Honey.World.before_clip
Hex.Honey.World.window_clip
Hex.Honey.World.sub_optimum
Hex.Honey.World.clip_exit
Hex.Honey.World.one_side_exit
Hex.Honey.World.two_exits
Hex.Honey.World.large_clip
Hex.Honey.World.window_root""".split())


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
    tag = PART_NAMES[PAGES+4]
    # The tables stop at individual pairs of sockets. The coverage theorems
    # also import the global classification from the core, so join them later.
    groups[tag].extend(["Span3002x3", "Span3002x4", "Span3003x3", "Span3003x4", "Span4002x3", "Span4003x3", "Span4202x3", "Span4203x3", "Span4212x3"])
    owners[tag].update("""
Bench30p0k3 Bench30p0k3x0 Bench30p0k3x12 Bench30p0k3x16 Bench30p0k3x20 Bench30p0k3x24 Bench30p0k3x4
Bench30p0k3x8 Bench30p0k4 Bench30p0k4x0 Bench30p0k4x12 Bench30p0k4x16 Bench30p0k4x20 Bench30p0k4x24
Bench30p0k4x28 Bench30p0k4x32 Bench30p0k4x36 Bench30p0k4x4 Bench30p0k4x40 Bench30p0k4x44 Bench30p0k4x48
Bench30p0k4x52 Bench30p0k4x56 Bench30p0k4x60 Bench30p0k4x64 Bench30p0k4x68 Bench30p0k4x72 Bench30p0k4x76
Bench30p0k4x8 Bench30p2k3 Bench30p2k3x0 Bench30p2k3x10 Bench30p2k3x15 Bench30p2k3x20 Bench30p2k3x25
Bench30p2k3x5 Bench30p3k3 Bench30p3k3x0 Bench30p3k3x10 Bench30p3k3x15 Bench30p3k3x20 Bench30p3k3x25
Bench30p3k3x5 Bench40p0k3 Bench40p0k3x0 Bench40p0k3x12 Bench40p0k3x16 Bench40p0k3x20 Bench40p0k3x24
Bench40p0k3x4 Bench40p0k3x8 Bench40p2k3 Bench40p2k3x0 Bench40p2k3x10 Bench40p2k3x15 Bench40p2k3x20
Bench40p2k3x25 Bench40p2k3x5 Bench40p3k3 Bench40p3k3x0 Bench40p3k3x10 Bench40p3k3x15 Bench40p3k3x20
Bench40p3k3x25 Bench40p3k3x5 Bench42p0k3 Bench42p0k3x0 Bench42p0k3x12 Bench42p0k3x16 Bench42p0k3x20
Bench42p0k3x24 Bench42p0k3x4 Bench42p0k3x8 Bench42p1k3 Bench42p1k3x0 Bench42p1k3x12 Bench42p1k3x16
Bench42p1k3x20 Bench42p1k3x24 Bench42p1k3x4 Bench42p1k3x8 Bench42p2k3 Bench42p2k3x0 Bench42p2k3x10
Bench42p2k3x15 Bench42p2k3x20 Bench42p2k3x25 Bench42p2k3x5 Bench42p3k3 Bench42p3k3x0 Bench42p3k3x10
Bench42p3k3x15 Bench42p3k3x20 Bench42p3k3x5 Imprint3002x3x0 Imprint3002x3x1 Imprint3002x3x2 Imprint3002x3x3
Imprint3002x3x4 Imprint3002x3x5 Imprint3002x3x6 Imprint3002x4x0 Imprint3002x4x1 Imprint3002x4x10 Imprint3002x4x11
Imprint3002x4x12 Imprint3002x4x13 Imprint3002x4x14 Imprint3002x4x15 Imprint3002x4x16 Imprint3002x4x17 Imprint3002x4x18
Imprint3002x4x19 Imprint3002x4x2 Imprint3002x4x3 Imprint3002x4x4 Imprint3002x4x5 Imprint3002x4x6 Imprint3002x4x7
Imprint3002x4x8 Imprint3002x4x9 Imprint3003x3x0 Imprint3003x3x1 Imprint3003x3x2 Imprint3003x3x3 Imprint3003x3x4
Imprint3003x3x5 Imprint3003x3x6 Imprint3003x4x0 Imprint3003x4x1 Imprint3003x4x10 Imprint3003x4x11 Imprint3003x4x12
Imprint3003x4x13 Imprint3003x4x14 Imprint3003x4x15 Imprint3003x4x16 Imprint3003x4x17 Imprint3003x4x18 Imprint3003x4x19
Imprint3003x4x2 Imprint3003x4x3 Imprint3003x4x4 Imprint3003x4x5 Imprint3003x4x6 Imprint3003x4x7 Imprint3003x4x8
Imprint3003x4x9 Imprint4002x3x0 Imprint4002x3x1 Imprint4002x3x2 Imprint4002x3x3 Imprint4002x3x4 Imprint4002x3x5
Imprint4002x3x6 Imprint4003x3x0 Imprint4003x3x1 Imprint4003x3x2 Imprint4003x3x3 Imprint4003x3x4 Imprint4003x3x5
Imprint4003x3x6 Imprint4202x3x0 Imprint4202x3x1 Imprint4202x3x2 Imprint4202x3x3 Imprint4202x3x4 Imprint4202x3x5
Imprint4202x3x6 Imprint4203x3x0 Imprint4203x3x1 Imprint4203x3x2 Imprint4203x3x3 Imprint4203x3x4 Imprint4203x3x5
Imprint4203x3x6 Imprint4212x3x0 Imprint4212x3x1 Imprint4212x3x2 Imprint4212x3x3 Imprint4212x3x4 Imprint4212x3x5
Imprint4212x3x6 Reaches3x21 Reaches3x23 Reaches3x24 Reaches3x25 Reaches3x26 Reaches3x27
Reaches3x28 Reaches3x29 Reaches3x30 Reaches3x31 Reaches3x32 Reaches3x33 Reaches3x34
Reaches3x35 Reaches3x36 Reaches3x37 Reaches3x38 Reaches3x39 Reaches3x40 Reaches3x42
Reaches3x43 Reaches3x44 Reaches3x45 Reaches3x46 Reaches3x47 Reaches3x48 Reaches3x49
Reaches3x51 Reaches3x73 Reaches3x74 Reaches3x76 Reaches3x77 Reaches3x79 Reaches3x80
Reaches3x81 Reaches3x82 Reaches3x83 Reaches3x84 Reaches3x85 Reaches3x86 Reaches3x87
Reaches4x100 Reaches4x101 Reaches4x102 Reaches4x103 Reaches4x104 Reaches4x105 Reaches4x106
Reaches4x107 Reaches4x108 Reaches4x109 Reaches4x110 Reaches4x112 Reaches4x113 Reaches4x114
Reaches4x115 Reaches4x116 Reaches4x117 Reaches4x118 Reaches4x119 Reaches4x120 Reaches4x125
Reaches4x126 Reaches4x130 Reaches4x131 Reaches4x132 Reaches4x133 Reaches4x134 Reaches4x135
Reaches4x136 Reaches4x137 Reaches4x138 Reaches4x139 Reaches4x140 Reaches4x141 Reaches4x142
Reaches4x144 Reaches4x146 Reaches4x147 Reaches4x148 Reaches4x149 Reaches4x151 Reaches4x152
Reaches4x153 Reaches4x229 Reaches4x231 Reaches4x236 Reaches4x240 Reaches4x241 Reaches4x242
Reaches4x243 Reaches4x244 Reaches4x245 Reaches4x246 Reaches4x247 Reaches4x248 Reaches4x249
Reaches4x250 Reaches4x251 Reaches4x252 Reaches4x253 Reaches4x254 Reaches4x255 Reaches4x256
Reaches4x257 Reaches4x258 Reaches4x259 Reaches4x86 Reaches4x87 Reaches4x88 Reaches4x89
Reaches4x90 Reaches4x91 Reaches4x92 Reaches4x93 Reaches4x94 Reaches4x95 Reaches4x96
Reaches4x97 Reaches4x98 Reaches4x99 Span3002x3 Span3002x4 Span3003x3 Span3003x4
Span4002x3 Span4003x3 Span4202x3 Span4203x3 Span4212x3
""".split())
    tag = PART_NAMES[PAGES+5]
    groups[tag].append("FullKeys")
    owners[tag].update("""
FullGrid FullKeys Grid11c0p01 Grid11c0p02 Grid11c0p03 Grid11c1p01 Grid11c1p02
Grid11c1p03 Grid11c1p04 Grid11c1p05 Grid11c1p12 Grid11c1p13 Grid11c1p14 Grid11c1p24
Grid11c3p01 Grid11c3p03 Grid11c3p04 Grid11c3p05 Plate11c0p0 Plate11c0p0x0 Plate11c0p0x12
Plate11c0p0x15 Plate11c0p0x18 Plate11c0p0x21 Plate11c0p0x24 Plate11c0p0x27 Plate11c0p0x3 Plate11c0p0x30
Plate11c0p0x33 Plate11c0p0x36 Plate11c0p0x39 Plate11c0p0x42 Plate11c0p0x45 Plate11c0p0x48 Plate11c0p0x51
Plate11c0p0x54 Plate11c0p0x57 Plate11c0p0x6 Plate11c0p0x60 Plate11c0p0x63 Plate11c0p0x66 Plate11c0p0x69
Plate11c0p0x72 Plate11c0p0x75 Plate11c0p0x78 Plate11c0p0x81 Plate11c0p0x84 Plate11c0p0x87 Plate11c0p0x9
Plate11c0p1 Plate11c0p1x0 Plate11c0p1x12 Plate11c0p1x15 Plate11c0p1x18 Plate11c0p1x21 Plate11c0p1x24
Plate11c0p1x27 Plate11c0p1x3 Plate11c0p1x30 Plate11c0p1x33 Plate11c0p1x36 Plate11c0p1x39 Plate11c0p1x42
Plate11c0p1x45 Plate11c0p1x48 Plate11c0p1x51 Plate11c0p1x54 Plate11c0p1x57 Plate11c0p1x6 Plate11c0p1x60
Plate11c0p1x63 Plate11c0p1x66 Plate11c0p1x69 Plate11c0p1x72 Plate11c0p1x75 Plate11c0p1x78 Plate11c0p1x81
Plate11c0p1x84 Plate11c0p1x87 Plate11c0p1x9 Plate11c0p2 Plate11c0p2x0 Plate11c0p2x12 Plate11c0p2x15
Plate11c0p2x18 Plate11c0p2x21 Plate11c0p2x24 Plate11c0p2x27 Plate11c0p2x3 Plate11c0p2x30 Plate11c0p2x33
Plate11c0p2x36 Plate11c0p2x39 Plate11c0p2x42 Plate11c0p2x45 Plate11c0p2x48 Plate11c0p2x51 Plate11c0p2x54
Plate11c0p2x57 Plate11c0p2x6 Plate11c0p2x60 Plate11c0p2x63 Plate11c0p2x66 Plate11c0p2x69 Plate11c0p2x72
Plate11c0p2x75 Plate11c0p2x78 Plate11c0p2x81 Plate11c0p2x84 Plate11c0p2x87 Plate11c0p2x9 Plate11c0p3
Plate11c0p3x0 Plate11c0p3x12 Plate11c0p3x15 Plate11c0p3x18 Plate11c0p3x21 Plate11c0p3x24 Plate11c0p3x27
Plate11c0p3x3 Plate11c0p3x30 Plate11c0p3x33 Plate11c0p3x36 Plate11c0p3x39 Plate11c0p3x42 Plate11c0p3x45
Plate11c0p3x48 Plate11c0p3x51 Plate11c0p3x54 Plate11c0p3x57 Plate11c0p3x6 Plate11c0p3x60 Plate11c0p3x63
Plate11c0p3x66 Plate11c0p3x69 Plate11c0p3x72 Plate11c0p3x75 Plate11c0p3x78 Plate11c0p3x81 Plate11c0p3x84
Plate11c0p3x87 Plate11c0p3x9 Plate11c1p0 Plate11c1p0x0 Plate11c1p0x12 Plate11c1p0x15 Plate11c1p0x18
Plate11c1p0x21 Plate11c1p0x24 Plate11c1p0x27 Plate11c1p0x3 Plate11c1p0x30 Plate11c1p0x33 Plate11c1p0x36
Plate11c1p0x39 Plate11c1p0x42 Plate11c1p0x45 Plate11c1p0x48 Plate11c1p0x6 Plate11c1p0x9 Plate11c1p1
Plate11c1p1x0 Plate11c1p1x12 Plate11c1p1x15 Plate11c1p1x18 Plate11c1p1x21 Plate11c1p1x3 Plate11c1p1x6
Plate11c1p1x9 Plate11c1p2 Plate11c1p2x0 Plate11c1p2x12 Plate11c1p2x15 Plate11c1p2x18 Plate11c1p2x21
Plate11c1p2x24 Plate11c1p2x27 Plate11c1p2x3 Plate11c1p2x30 Plate11c1p2x33 Plate11c1p2x36 Plate11c1p2x39
Plate11c1p2x42 Plate11c1p2x45 Plate11c1p2x48 Plate11c1p2x51 Plate11c1p2x54 Plate11c1p2x57 Plate11c1p2x6
Plate11c1p2x60 Plate11c1p2x63 Plate11c1p2x66 Plate11c1p2x69 Plate11c1p2x72 Plate11c1p2x75 Plate11c1p2x78
Plate11c1p2x81 Plate11c1p2x84 Plate11c1p2x87 Plate11c1p2x9 Plate11c1p2x90 Plate11c1p2x93 Plate11c1p3
Plate11c1p3x0 Plate11c1p3x12 Plate11c1p3x15 Plate11c1p3x18 Plate11c1p3x21 Plate11c1p3x3 Plate11c1p3x6
Plate11c1p3x9 Plate11c1p4 Plate11c1p4x0 Plate11c1p4x12 Plate11c1p4x15 Plate11c1p4x18 Plate11c1p4x21
Plate11c1p4x24 Plate11c1p4x27 Plate11c1p4x3 Plate11c1p4x30 Plate11c1p4x33 Plate11c1p4x36 Plate11c1p4x39
Plate11c1p4x42 Plate11c1p4x45 Plate11c1p4x48 Plate11c1p4x51 Plate11c1p4x54 Plate11c1p4x57 Plate11c1p4x6
Plate11c1p4x60 Plate11c1p4x63 Plate11c1p4x66 Plate11c1p4x69 Plate11c1p4x72 Plate11c1p4x75 Plate11c1p4x78
Plate11c1p4x81 Plate11c1p4x84 Plate11c1p4x87 Plate11c1p4x9 Plate11c1p4x90 Plate11c1p4x93 Plate11c1p5
Plate11c1p5x0 Plate11c1p5x12 Plate11c1p5x15 Plate11c1p5x18 Plate11c1p5x21 Plate11c1p5x24 Plate11c1p5x27
Plate11c1p5x3 Plate11c1p5x30 Plate11c1p5x33 Plate11c1p5x36 Plate11c1p5x39 Plate11c1p5x42 Plate11c1p5x45
Plate11c1p5x48 Plate11c1p5x6 Plate11c1p5x9 Plate11c3p0 Plate11c3p0x0 Plate11c3p0x12 Plate11c3p0x15
Plate11c3p0x18 Plate11c3p0x21 Plate11c3p0x24 Plate11c3p0x27 Plate11c3p0x3 Plate11c3p0x30 Plate11c3p0x33
Plate11c3p0x36 Plate11c3p0x39 Plate11c3p0x42 Plate11c3p0x45 Plate11c3p0x48 Plate11c3p0x6 Plate11c3p0x9
Plate11c3p1 Plate11c3p1x0 Plate11c3p1x12 Plate11c3p1x15 Plate11c3p1x18 Plate11c3p1x21 Plate11c3p1x24
Plate11c3p1x27 Plate11c3p1x3 Plate11c3p1x30 Plate11c3p1x33 Plate11c3p1x36 Plate11c3p1x39 Plate11c3p1x42
Plate11c3p1x45 Plate11c3p1x48 Plate11c3p1x6 Plate11c3p1x9 Plate11c3p3 Plate11c3p3x0 Plate11c3p3x12
Plate11c3p3x15 Plate11c3p3x18 Plate11c3p3x21 Plate11c3p3x24 Plate11c3p3x27 Plate11c3p3x3 Plate11c3p3x30
Plate11c3p3x33 Plate11c3p3x36 Plate11c3p3x39 Plate11c3p3x42 Plate11c3p3x45 Plate11c3p3x48 Plate11c3p3x6
Plate11c3p3x9 Plate11c3p4 Plate11c3p4x0 Plate11c3p4x12 Plate11c3p4x15 Plate11c3p4x18 Plate11c3p4x21
Plate11c3p4x24 Plate11c3p4x27 Plate11c3p4x3 Plate11c3p4x30 Plate11c3p4x33 Plate11c3p4x36 Plate11c3p4x39
Plate11c3p4x42 Plate11c3p4x45 Plate11c3p4x48 Plate11c3p4x6 Plate11c3p4x9 Plate11c3p5 Plate11c3p5x0
Plate11c3p5x12 Plate11c3p5x15 Plate11c3p5x18 Plate11c3p5x21 Plate11c3p5x24 Plate11c3p5x27 Plate11c3p5x3
Plate11c3p5x30 Plate11c3p5x33 Plate11c3p5x36 Plate11c3p5x39 Plate11c3p5x42 Plate11c3p5x45 Plate11c3p5x48
Plate11c3p5x6 Plate11c3p5x9 Ray11x100 Ray11x101 Ray11x102 Ray11x103 Ray11x104
Ray11x105 Ray11x106 Ray11x107 Ray11x108 Ray11x109 Ray11x110 Ray11x111
Ray11x112 Ray11x113 Ray11x114 Ray11x115 Ray11x116 Ray11x117 Ray11x118
Ray11x119 Ray11x120 Ray11x121 Ray11x122 Ray11x123 Ray11x124 Ray11x125
Ray11x126 Ray11x127 Ray11x128 Ray11x129 Ray11x130 Ray11x131 Ray11x132
Ray11x133 Ray11x134 Ray11x135 Ray11x136 Ray11x138 Ray11x140 Ray11x142
Ray11x143 Ray11x144 Ray11x145 Ray11x146 Ray11x147 Ray11x148 Ray11x149
Ray11x150 Ray11x151 Ray11x152 Ray11x153 Ray11x154 Ray11x155 Ray11x156
Ray11x157 Ray11x158 Ray11x159 Ray11x160 Ray11x161 Ray11x162 Ray11x163
Ray11x164 Ray11x165 Ray11x166 Ray11x167 Ray11x169 Ray11x171 Ray11x172
Ray11x173 Ray11x246 Ray11x247 Ray11x248 Ray11x249 Ray11x251 Ray11x253
Ray11x254 Ray11x255 Ray11x256 Ray11x257 Ray11x258 Ray11x259 Ray11x266
Ray11x267 Ray11x268 Ray11x270 Ray11x271 Ray11x272 Ray11x273 Ray11x274
Ray11x275 Ray11x276 Ray11x277 Ray11x278 Ray11x279 Ray11x280 Ray11x281
Ray11x282 Ray11x283 Ray11x284 Ray11x285 Ray11x286 Ray11x287 Ray11x288
Ray11x289 Ray11x290 Ray11x291 Ray11x292 Ray11x293 Ray11x294 Ray11x295
Ray11x70 Ray11x72 Ray11x76 Ray11x77 Ray11x78 Ray11x79 Ray11x80
Ray11x81 Ray11x82 Ray11x83 Ray11x84 Ray11x85 Ray11x86 Ray11x87
Ray11x88 Ray11x89 Ray11x90 Ray11x91 Ray11x92 Ray11x93 Ray11x94
Ray11x95 Ray11x96 Ray11x97 Ray11x98 Ray11x99 Strip11c0p01x0 Strip11c0p01x1
Strip11c0p01x10 Strip11c0p01x11 Strip11c0p01x12 Strip11c0p01x13 Strip11c0p01x14 Strip11c0p01x15 Strip11c0p01x16
Strip11c0p01x17 Strip11c0p01x18 Strip11c0p01x19 Strip11c0p01x2 Strip11c0p01x20 Strip11c0p01x21 Strip11c0p01x22
Strip11c0p01x23 Strip11c0p01x24 Strip11c0p01x25 Strip11c0p01x26 Strip11c0p01x27 Strip11c0p01x28 Strip11c0p01x29
Strip11c0p01x3 Strip11c0p01x4 Strip11c0p01x5 Strip11c0p01x6 Strip11c0p01x7 Strip11c0p01x8 Strip11c0p01x9
Strip11c0p02x0 Strip11c0p02x1 Strip11c0p02x10 Strip11c0p02x11 Strip11c0p02x12 Strip11c0p02x13 Strip11c0p02x14
Strip11c0p02x15 Strip11c0p02x16 Strip11c0p02x17 Strip11c0p02x18 Strip11c0p02x19 Strip11c0p02x2 Strip11c0p02x20
Strip11c0p02x21 Strip11c0p02x22 Strip11c0p02x23 Strip11c0p02x24 Strip11c0p02x25 Strip11c0p02x26 Strip11c0p02x27
Strip11c0p02x28 Strip11c0p02x29 Strip11c0p02x3 Strip11c0p02x4 Strip11c0p02x5 Strip11c0p02x6 Strip11c0p02x7
Strip11c0p02x8 Strip11c0p02x9 Strip11c0p03x0 Strip11c0p03x1 Strip11c0p03x10 Strip11c0p03x11 Strip11c0p03x12
Strip11c0p03x13 Strip11c0p03x14 Strip11c0p03x15 Strip11c0p03x16 Strip11c0p03x17 Strip11c0p03x18 Strip11c0p03x19
Strip11c0p03x2 Strip11c0p03x20 Strip11c0p03x21 Strip11c0p03x22 Strip11c0p03x23 Strip11c0p03x24 Strip11c0p03x25
Strip11c0p03x26 Strip11c0p03x27 Strip11c0p03x28 Strip11c0p03x29 Strip11c0p03x3 Strip11c0p03x4 Strip11c0p03x5
Strip11c0p03x6 Strip11c0p03x7 Strip11c0p03x8 Strip11c0p03x9 Strip11c1p01x0 Strip11c1p01x1 Strip11c1p01x10
Strip11c1p01x11 Strip11c1p01x12 Strip11c1p01x13 Strip11c1p01x14 Strip11c1p01x15 Strip11c1p01x16 Strip11c1p01x2
Strip11c1p01x3 Strip11c1p01x4 Strip11c1p01x5 Strip11c1p01x6 Strip11c1p01x7 Strip11c1p01x8 Strip11c1p01x9
Strip11c1p02x0 Strip11c1p02x1 Strip11c1p02x10 Strip11c1p02x11 Strip11c1p02x12 Strip11c1p02x13 Strip11c1p02x14
Strip11c1p02x15 Strip11c1p02x16 Strip11c1p02x2 Strip11c1p02x3 Strip11c1p02x4 Strip11c1p02x5 Strip11c1p02x6
Strip11c1p02x7 Strip11c1p02x8 Strip11c1p02x9 Strip11c1p03x0 Strip11c1p03x1 Strip11c1p03x10 Strip11c1p03x11
Strip11c1p03x12 Strip11c1p03x13 Strip11c1p03x14 Strip11c1p03x15 Strip11c1p03x16 Strip11c1p03x2 Strip11c1p03x3
Strip11c1p03x4 Strip11c1p03x5 Strip11c1p03x6 Strip11c1p03x7 Strip11c1p03x8 Strip11c1p03x9 Strip11c1p04x0
Strip11c1p04x1 Strip11c1p04x10 Strip11c1p04x11 Strip11c1p04x12 Strip11c1p04x13 Strip11c1p04x14 Strip11c1p04x15
Strip11c1p04x16 Strip11c1p04x2 Strip11c1p04x3 Strip11c1p04x4 Strip11c1p04x5 Strip11c1p04x6 Strip11c1p04x7
Strip11c1p04x8 Strip11c1p04x9 Strip11c1p05x0 Strip11c1p05x1 Strip11c1p05x10 Strip11c1p05x11 Strip11c1p05x12
Strip11c1p05x13 Strip11c1p05x14 Strip11c1p05x15 Strip11c1p05x16 Strip11c1p05x2 Strip11c1p05x3 Strip11c1p05x4
Strip11c1p05x5 Strip11c1p05x6 Strip11c1p05x7 Strip11c1p05x8 Strip11c1p05x9 Strip11c1p12x0 Strip11c1p12x1
Strip11c1p12x2 Strip11c1p12x3 Strip11c1p12x4 Strip11c1p12x5 Strip11c1p12x6 Strip11c1p12x7 Strip11c1p13x0
Strip11c1p13x1 Strip11c1p13x2 Strip11c1p13x3 Strip11c1p13x4 Strip11c1p13x5 Strip11c1p13x6 Strip11c1p13x7
Strip11c1p14x0 Strip11c1p14x1 Strip11c1p14x2 Strip11c1p14x3 Strip11c1p14x4 Strip11c1p14x5 Strip11c1p14x6
Strip11c1p14x7 Strip11c1p24x0 Strip11c1p24x1 Strip11c1p24x10 Strip11c1p24x11 Strip11c1p24x12 Strip11c1p24x13
Strip11c1p24x14 Strip11c1p24x15 Strip11c1p24x16 Strip11c1p24x17 Strip11c1p24x18 Strip11c1p24x19 Strip11c1p24x2
Strip11c1p24x20 Strip11c1p24x21 Strip11c1p24x22 Strip11c1p24x23 Strip11c1p24x24 Strip11c1p24x25 Strip11c1p24x26
Strip11c1p24x27 Strip11c1p24x28 Strip11c1p24x29 Strip11c1p24x3 Strip11c1p24x30 Strip11c1p24x31 Strip11c1p24x4
Strip11c1p24x5 Strip11c1p24x6 Strip11c1p24x7 Strip11c1p24x8 Strip11c1p24x9 Strip11c3p01x0 Strip11c3p01x1
Strip11c3p01x10 Strip11c3p01x11 Strip11c3p01x12 Strip11c3p01x13 Strip11c3p01x14 Strip11c3p01x15 Strip11c3p01x16
Strip11c3p01x2 Strip11c3p01x3 Strip11c3p01x4 Strip11c3p01x5 Strip11c3p01x6 Strip11c3p01x7 Strip11c3p01x8
Strip11c3p01x9 Strip11c3p03x0 Strip11c3p03x1 Strip11c3p03x10 Strip11c3p03x11 Strip11c3p03x12 Strip11c3p03x13
Strip11c3p03x14 Strip11c3p03x15 Strip11c3p03x16 Strip11c3p03x2 Strip11c3p03x3 Strip11c3p03x4 Strip11c3p03x5
Strip11c3p03x6 Strip11c3p03x7 Strip11c3p03x8 Strip11c3p03x9 Strip11c3p04x0 Strip11c3p04x1 Strip11c3p04x10
Strip11c3p04x11 Strip11c3p04x12 Strip11c3p04x13 Strip11c3p04x14 Strip11c3p04x15 Strip11c3p04x16 Strip11c3p04x2
Strip11c3p04x3 Strip11c3p04x4 Strip11c3p04x5 Strip11c3p04x6 Strip11c3p04x7 Strip11c3p04x8 Strip11c3p04x9
Strip11c3p05x0 Strip11c3p05x1 Strip11c3p05x10 Strip11c3p05x11 Strip11c3p05x12 Strip11c3p05x13 Strip11c3p05x14
Strip11c3p05x15 Strip11c3p05x16 Strip11c3p05x2 Strip11c3p05x3 Strip11c3p05x4 Strip11c3p05x5 Strip11c3p05x6
Strip11c3p05x7 Strip11c3p05x8 Strip11c3p05x9
""".split())
    # The proofs on three-way terminals refer to GridRun4, 5 and 7,
    # all of which belong to the same part of the geometry certificates.
    tag = PART_NAMES[PAGES]
    groups[tag].extend(["TrineResult","TrineBalance"])
    owners[tag].update("""
NegativeOnce TernaryGate TrineAppend TrineArms TrineBalance TrineBooks
TrineBoundary TrineCatalogue TrineCells TrineCert TrineCode TrineColour
TrineCore TrineInspect TrineLayout TrineLimit TrineMinor TrineMinus
TrineOne TrineOutside TrinePair0 TrinePair1 TrinePair10 TrinePair11
TrinePair2 TrinePair3 TrinePair4 TrinePair5 TrinePair6 TrinePair7
TrinePair8 TrinePair9 TrinePanel TrinePattern TrinePlan TrineProjection
TrineRays TrineReach TrineRead TrineResult TrineRetract TrineRise
TrineRow4x0 TrineRow5x0 TrineRow7x0 TrineRow7x1 TrineRow7x2 TrineRow7x3
TrineRow7x4 TrineRow7x5 TrineRow7x6 TrineRow7x7 TrineRows TrineRules
TrineSeed TrineSigns TrineSites TrineSlices TrineSmall TrineStamp
TrineSteps TrineStock TrineThreshold TrineTwo TrineTypes TrineW10x2
TrineW10x2Fit TrineW10x2Law TrineW10x2Mode TrineW10x2Test TrineW10x2b TrineW10x2bFit
TrineW10x2bLaw TrineW10x2bMode TrineW10x2bTest TrineW10x4 TrineW10x4Fit TrineW10x4Law
TrineW10x4Mode TrineW10x4Test TrineW10x7 TrineW10x7Fit TrineW10x7Law TrineW10x7Mode
TrineW10x7Test TrineW13x5 TrineW13x5Fit TrineW13x5Law TrineW13x5Mode TrineW13x5Test
TrineW14x2 TrineW14x2Fit TrineW14x2Law TrineW14x2Mode TrineW14x2Test TrineW14x5
TrineW14x5Fit TrineW14x5Law TrineW14x5Mode TrineW14x5Test TrineW14x5b TrineW14x5bFit
TrineW14x5bLaw TrineW14x5bMode TrineW14x5bTest TrineW18x4 TrineW18x4Fit TrineW18x4Law
TrineW18x4Mode TrineW18x4Test TrineW5x2 TrineW5x2Fit TrineW5x2Law TrineW5x2Mode
TrineW5x2Test TrineW6x2 TrineW6x2Fit TrineW6x2Law TrineW6x2Mode TrineW6x2Test
TrineW9x2 TrineW9x2Fit TrineW9x2Law TrineW9x2Mode TrineW9x2Test TripodCount
""".split())
    # The k=9 classification uses the three-way terminal bounds
    # and the geometry certificates directly.
    tag = PART_NAMES[PAGES]
    groups[tag].extend(["LocksNine","NonaResult"])
    owners[tag].update("""
NonaBond NonaTransport NonaBlock NonaSplice NonaAnchor NonaBoard
NonaSymmetry NonaMap NonaCount NonaGate NonaBody NonaCrown
NonaCover Crown9c0 Crown9c1 Crown9c2 Crown9c3 Crown9c4
Crown9c5 Lock9x0 Lock9x1 Lock9x10 Lock9x11 Lock9x12
Lock9x13 Lock9x14 Lock9x15 Lock9x16 Lock9x17 Lock9x18
Lock9x19 Lock9x2 Lock9x20 Lock9x21 Lock9x22 Lock9x23
Lock9x24 Lock9x25 Lock9x26 Lock9x27 Lock9x28 Lock9x29
Lock9x3 Lock9x30 Lock9x31 Lock9x32 Lock9x33 Lock9x34
Lock9x35 Lock9x36 Lock9x37 Lock9x38 Lock9x39 Lock9x4
Lock9x40 Lock9x41 Lock9x42 Lock9x43 Lock9x44 Lock9x45
Lock9x46 Lock9x47 Lock9x48 Lock9x49 Lock9x5 Lock9x50
Lock9x51 Lock9x6 Lock9x7 Lock9x8 Lock9x9 Tray9c1p0
Tray9c1p0x0 Tray9c1p0x12 Tray9c1p0x15 Tray9c1p0x18 Tray9c1p0x21 Tray9c1p0x24
Tray9c1p0x27 Tray9c1p0x3 Tray9c1p0x30 Tray9c1p0x33 Tray9c1p0x36 Tray9c1p0x39
Tray9c1p0x42 Tray9c1p0x45 Tray9c1p0x6 Tray9c1p0x9 Tray9c1p1 Tray9c1p1x0
Tray9c1p1x12 Tray9c1p1x15 Tray9c1p1x18 Tray9c1p1x21 Tray9c1p1x24 Tray9c1p1x27
Tray9c1p1x3 Tray9c1p1x30 Tray9c1p1x33 Tray9c1p1x36 Tray9c1p1x39 Tray9c1p1x42
Tray9c1p1x45 Tray9c1p1x6 Tray9c1p1x9 Tray9c2p0 Tray9c2p0x0 Tray9c2p0x12
Tray9c2p0x15 Tray9c2p0x18 Tray9c2p0x21 Tray9c2p0x24 Tray9c2p0x27 Tray9c2p0x3
Tray9c2p0x30 Tray9c2p0x33 Tray9c2p0x36 Tray9c2p0x39 Tray9c2p0x42 Tray9c2p0x45
Tray9c2p0x6 Tray9c2p0x9 Tray9c2p1 Tray9c2p1x0 Tray9c2p1x12 Tray9c2p1x15
Tray9c2p1x18 Tray9c2p1x21 Tray9c2p1x24 Tray9c2p1x27 Tray9c2p1x3 Tray9c2p1x30
Tray9c2p1x33 Tray9c2p1x36 Tray9c2p1x39 Tray9c2p1x42 Tray9c2p1x45 Tray9c2p1x6
Tray9c2p1x9 Tray9c3p0 Tray9c3p0x0 Tray9c3p0x12 Tray9c3p0x15 Tray9c3p0x18
Tray9c3p0x21 Tray9c3p0x24 Tray9c3p0x27 Tray9c3p0x3 Tray9c3p0x30 Tray9c3p0x33
Tray9c3p0x36 Tray9c3p0x39 Tray9c3p0x42 Tray9c3p0x45 Tray9c3p0x6 Tray9c3p0x9
Tray9c3p1 Tray9c3p1x0 Tray9c3p1x12 Tray9c3p1x15 Tray9c3p1x18 Tray9c3p1x21
Tray9c3p1x24 Tray9c3p1x27 Tray9c3p1x3 Tray9c3p1x30 Tray9c3p1x33 Tray9c3p1x36
Tray9c3p1x39 Tray9c3p1x42 Tray9c3p1x45 Tray9c3p1x6 Tray9c3p1x9 Tray9c4p0
Tray9c4p0x0 Tray9c4p0x12 Tray9c4p0x15 Tray9c4p0x18 Tray9c4p0x21 Tray9c4p0x24
Tray9c4p0x27 Tray9c4p0x3 Tray9c4p0x30 Tray9c4p0x33 Tray9c4p0x36 Tray9c4p0x39
Tray9c4p0x42 Tray9c4p0x45 Tray9c4p0x48 Tray9c4p0x6 Tray9c4p0x9 Tray9c4p1
Tray9c4p1x0 Tray9c4p1x12 Tray9c4p1x15 Tray9c4p1x18 Tray9c4p1x21 Tray9c4p1x3
Tray9c4p1x6 Tray9c4p1x9 Block9c1p01x0 Block9c1p01x1 Block9c1p01x10 Block9c1p01x11
Block9c1p01x12 Block9c1p01x13 Block9c1p01x14 Block9c1p01x15 Block9c1p01x2 Block9c1p01x3
Block9c1p01x4 Block9c1p01x5 Block9c1p01x6 Block9c1p01x7 Block9c1p01x8 Block9c1p01x9
Block9c2p01x0 Block9c2p01x1 Block9c2p01x10 Block9c2p01x11 Block9c2p01x12 Block9c2p01x13
Block9c2p01x14 Block9c2p01x15 Block9c2p01x2 Block9c2p01x3 Block9c2p01x4 Block9c2p01x5
Block9c2p01x6 Block9c2p01x7 Block9c2p01x8 Block9c2p01x9 Block9c3p01x0 Block9c3p01x1
Block9c3p01x10 Block9c3p01x11 Block9c3p01x12 Block9c3p01x13 Block9c3p01x14 Block9c3p01x15
Block9c3p01x2 Block9c3p01x3 Block9c3p01x4 Block9c3p01x5 Block9c3p01x6 Block9c3p01x7
Block9c3p01x8 Block9c3p01x9 Block9c4p01x0 Block9c4p01x1 Block9c4p01x10 Block9c4p01x11
Block9c4p01x12 Block9c4p01x13 Block9c4p01x14 Block9c4p01x15 Block9c4p01x16 Block9c4p01x2
Block9c4p01x3 Block9c4p01x4 Block9c4p01x5 Block9c4p01x6 Block9c4p01x7 Block9c4p01x8
Block9c4p01x9 Cards9c1p01 Cards9c2p01 Cards9c3p01 Cards9c4p01 Collected9
Distinct9 Empty9c0 Empty9c5 NonaResult LocksNine
""".split())
    # Negative-incidence systems at k=10 share the geometry of
    # the k=9 three-way terminals in the same partition.
    tag = PART_NAMES[PAGES]
    groups[tag].extend(["AllCostsTen","SignedCount"])
    owners[tag].update("""
DuoFloor DuoArm DuoCheck DuoJoin DuoGeo DuoMark
DuoPlace DuoSignal DuoWitness DuoFinish DuoHub DuoSigns
DuoGate DuoTurn DuoLong DuoCover DuoBoard DuoImage
DuoRigid DuoFix DuoThird DuoLocate DuoTransfer DirectMotion
DirectCount DirectDouble DuoChiral SignedCount Fee10x0 Fee10x1
Fee10x2 Fee10x3 Fee10x4 Fee10x5 Fee10x6 Fee10x7
Fee10x8 Fee10x9 Fee10y0 Fee10y1 Fee10y10 Fee10y11
Fee10y12 Fee10y13 Fee10y14 Fee10y15 Fee10y16 Fee10y17
Fee10y18 Fee10y19 Fee10y2 Fee10y20 Fee10y21 Fee10y22
Fee10y23 Fee10y24 Fee10y25 Fee10y26 Fee10y27 Fee10y28
Fee10y29 Fee10y3 Fee10y30 Fee10y31 Fee10y32 Fee10y33
Fee10y34 Fee10y35 Fee10y36 Fee10y37 Fee10y38 Fee10y39
Fee10y4 Fee10y40 Fee10y41 Fee10y42 Fee10y43 Fee10y44
Fee10y45 Fee10y46 Fee10y47 Fee10y48 Fee10y49 Fee10y5
Fee10y50 Fee10y51 Fee10y52 Fee10y53 Fee10y54 Fee10y55
Fee10y56 Fee10y57 Fee10y58 Fee10y59 Fee10y6 Fee10y60
Fee10y61 Fee10y62 Fee10y63 Fee10y64 Fee10y65 Fee10y66
Fee10y67 Fee10y68 Fee10y69 Fee10y7 Fee10y70 Fee10y71
Fee10y72 Fee10y73 Fee10y74 Fee10y75 Fee10y76 Fee10y77
Fee10y78 Fee10y79 Fee10y8 Fee10y80 Fee10y81 Fee10y82
Fee10y83 Fee10y84 Fee10y85 Fee10y86 Fee10y87 Fee10y88
Fee10y89 Fee10y9 Fee10y90 Fee10y91 Fee10y92 Fee10y93
Fee10y94 Fee10y95 ForksY ScreensY ForkRowY0 ForkRowY1
ForkRowY10 ForkRowY11 ForkRowY12 ForkRowY2 ForkRowY3 ForkRowY4
ForkRowY5 ForkRowY6 ForkRowY7 ForkRowY8 ForkRowY9 DoubleMenu
Tray10c1p0x Tray10c1p0xx0 Tray10c1p0xx3 Tray10c1p0xx6 Tray10c1p0xx9 Tray10c1p1y
Tray10c1p1yx0 Tray10c1p1yx12 Tray10c1p1yx15 Tray10c1p1yx18 Tray10c1p1yx21 Tray10c1p1yx24
Tray10c1p1yx27 Tray10c1p1yx3 Tray10c1p1yx30 Tray10c1p1yx33 Tray10c1p1yx36 Tray10c1p1yx39
Tray10c1p1yx42 Tray10c1p1yx6 Tray10c1p1yx9 Tray10c2p0x Tray10c2p0xx0 Tray10c2p0xx3
Tray10c2p0xx6 Tray10c2p0y Tray10c2p0yx0 Tray10c2p0yx12 Tray10c2p0yx15 Tray10c2p0yx18
Tray10c2p0yx21 Tray10c2p0yx24 Tray10c2p0yx27 Tray10c2p0yx3 Tray10c2p0yx30 Tray10c2p0yx33
Tray10c2p0yx36 Tray10c2p0yx39 Tray10c2p0yx6 Tray10c2p0yx9 Tray10c2p1x Tray10c2p1xx0
Tray10c2p1xx3 Tray10c2p1xx6 Tray10c2p1xx9 Tray10c2p1y Tray10c2p1yx0 Tray10c2p1yx12
Tray10c2p1yx15 Tray10c2p1yx18 Tray10c2p1yx21 Tray10c2p1yx24 Tray10c2p1yx27 Tray10c2p1yx3
Tray10c2p1yx30 Tray10c2p1yx33 Tray10c2p1yx36 Tray10c2p1yx39 Tray10c2p1yx42 Tray10c2p1yx6
Tray10c2p1yx9 Tray10c3p0x Tray10c3p0xx0 Tray10c3p0xx3 Tray10c3p0xx6 Tray10c3p0xx9
Tray10c3p0y Tray10c3p0yx0 Tray10c3p0yx12 Tray10c3p0yx15 Tray10c3p0yx18 Tray10c3p0yx21
Tray10c3p0yx24 Tray10c3p0yx27 Tray10c3p0yx3 Tray10c3p0yx30 Tray10c3p0yx33 Tray10c3p0yx36
Tray10c3p0yx39 Tray10c3p0yx42 Tray10c3p0yx6 Tray10c3p0yx9 Tray10c3p1x Tray10c3p1xx0
Tray10c3p1xx3 Tray10c3p1xx6 Tray10c3p1y Tray10c3p1yx0 Tray10c3p1yx12 Tray10c3p1yx15
Tray10c3p1yx18 Tray10c3p1yx21 Tray10c3p1yx24 Tray10c3p1yx27 Tray10c3p1yx3 Tray10c3p1yx30
Tray10c3p1yx33 Tray10c3p1yx36 Tray10c3p1yx39 Tray10c3p1yx6 Tray10c3p1yx9 Tray10c4p0x
Tray10c4p0xx0 Tray10c4p0xx3 Tray10c4p0xx6 Tray10c4p0xx9 Tray10c4p0y Tray10c4p0yx0
Tray10c4p0yx12 Tray10c4p0yx15 Tray10c4p0yx18 Tray10c4p0yx21 Tray10c4p0yx24 Tray10c4p0yx27
Tray10c4p0yx3 Tray10c4p0yx30 Tray10c4p0yx33 Tray10c4p0yx36 Tray10c4p0yx39 Tray10c4p0yx42
Tray10c4p0yx45 Tray10c4p0yx48 Tray10c4p0yx51 Tray10c4p0yx54 Tray10c4p0yx57 Tray10c4p0yx6
Tray10c4p0yx60 Tray10c4p0yx63 Tray10c4p0yx66 Tray10c4p0yx69 Tray10c4p0yx9 Tray10c4p1x
Tray10c4p1xx0 Tray10c4p1y Tray10c4p1yx0 Tray10c4p1yx12 Tray10c4p1yx15 Tray10c4p1yx3
Tray10c4p1yx6 Tray10c4p1yx9 Block10c1p01x0 Block10c1p01x1 Block10c1p01x2 Block10c1p01x3
Block10c2p01x0 Block10c2p01x1 Block10c2p01x2 Block10c2p10x0 Block10c2p10x1 Block10c2p10x2
Block10c2p10x3 Block10c3p01x0 Block10c3p01x1 Block10c3p01x2 Block10c3p01x3 Block10c3p10x0
Block10c3p10x1 Block10c3p10x2 Block10c4p01x0 Block10c4p01x1 Block10c4p01x2 Block10c4p01x3
Block10c4p10x0 Cards10c1p01 Cards10c2p01 Cards10c2p10 Cards10c3p01 Cards10c3p10
Cards10c4p01 Cards10c4p10 Collected10 Distinct10 Empty10c0p0 Empty10c0p1
Empty10c5p0 Empty10c5p1 DuoResult AllCostsTen
""".split())
    # Check the same 64 leaves in smaller Lean environments.
    owners[PART_NAMES[PAGES+5]].update("""Keys11p1111 Keys11p1112 Keys11p1121 Keys11p1122 Keys11p1211 Keys11p1212 Keys11p1221 Keys11p1222 Keys11p2111 Keys11p2112 Keys11p2121 Keys11p2122 Keys11p2211 Keys11p2212 Keys11p2221 Keys11p2222""".split())
    owners[PART_NAMES[PAGES]].update("""Keys9p11 Keys9p12 Keys9p21 Keys9p22 Keys10p1 Keys10p2""".split())
    # Compile each new root together with all transitive imports.
    # Only one owner can export each module. Common dependencies are
    # recompiled and replayed in every part that needs them.
    tag = PART_NAMES[17]
    groups[tag].extend(["Band9HD", "Band9HE", "TenMarked", "ReviewP10"])
    owners[tag].update("""
Band9HD Band9HE Map9HD0p0x1 Map9HD0p0x2 Map9HE0p0x1 Map9HE0p0x2
NineArmP10g0 NineArmP10g1 NineArmP10g10 NineArmP10g100 NineArmP10g101 NineArmP10g102
NineArmP10g103 NineArmP10g104 NineArmP10g105 NineArmP10g106 NineArmP10g107 NineArmP10g108
NineArmP10g109 NineArmP10g11 NineArmP10g110 NineArmP10g111 NineArmP10g112 NineArmP10g113
NineArmP10g114 NineArmP10g115 NineArmP10g116 NineArmP10g117 NineArmP10g118 NineArmP10g119
NineArmP10g12 NineArmP10g120 NineArmP10g121 NineArmP10g122 NineArmP10g123 NineArmP10g124
NineArmP10g125 NineArmP10g126 NineArmP10g127 NineArmP10g128 NineArmP10g129 NineArmP10g13
NineArmP10g130 NineArmP10g14 NineArmP10g15 NineArmP10g16 NineArmP10g17 NineArmP10g18
NineArmP10g19 NineArmP10g2 NineArmP10g20 NineArmP10g21 NineArmP10g22 NineArmP10g23
NineArmP10g24 NineArmP10g25 NineArmP10g26 NineArmP10g27 NineArmP10g28 NineArmP10g29
NineArmP10g3 NineArmP10g30 NineArmP10g31 NineArmP10g32 NineArmP10g33 NineArmP10g34
NineArmP10g35 NineArmP10g36 NineArmP10g37 NineArmP10g38 NineArmP10g39 NineArmP10g4
NineArmP10g40 NineArmP10g41 NineArmP10g42 NineArmP10g43 NineArmP10g44 NineArmP10g45
NineArmP10g46 NineArmP10g47 NineArmP10g48 NineArmP10g49 NineArmP10g5 NineArmP10g50
NineArmP10g51 NineArmP10g52 NineArmP10g53 NineArmP10g54 NineArmP10g55 NineArmP10g56
NineArmP10g57 NineArmP10g58 NineArmP10g59 NineArmP10g6 NineArmP10g60 NineArmP10g61
NineArmP10g62 NineArmP10g63 NineArmP10g64 NineArmP10g65 NineArmP10g66 NineArmP10g67
NineArmP10g68 NineArmP10g69 NineArmP10g7 NineArmP10g70 NineArmP10g71 NineArmP10g72
NineArmP10g73 NineArmP10g74 NineArmP10g75 NineArmP10g76 NineArmP10g77 NineArmP10g78
NineArmP10g79 NineArmP10g8 NineArmP10g80 NineArmP10g81 NineArmP10g82 NineArmP10g83
NineArmP10g84 NineArmP10g85 NineArmP10g86 NineArmP10g87 NineArmP10g88 NineArmP10g89
NineArmP10g9 NineArmP10g90 NineArmP10g91 NineArmP10g92 NineArmP10g93 NineArmP10g94
NineArmP10g95 NineArmP10g96 NineArmP10g97 NineArmP10g98 NineArmP10g99 NinthDesk
NinthFloors NinthHalf NinthLeaves NinthSides NinthTariff NinthTen
Pane9HD0u0n0 Pane9HD0u0n0r0 Pane9HD0u0n0r108 Pane9HD0u0n0r12 Pane9HD0u0n0r120 Pane9HD0u0n0r132
Pane9HD0u0n0r144 Pane9HD0u0n0r156 Pane9HD0u0n0r168 Pane9HD0u0n0r180 Pane9HD0u0n0r192 Pane9HD0u0n0r204
Pane9HD0u0n0r216 Pane9HD0u0n0r228 Pane9HD0u0n0r24 Pane9HD0u0n0r240 Pane9HD0u0n0r252 Pane9HD0u0n0r36
Pane9HD0u0n0r48 Pane9HD0u0n0r60 Pane9HD0u0n0r72 Pane9HD0u0n0r84 Pane9HD0u0n0r96 Pane9HD0u1n1
Pane9HD0u1n1r0 Pane9HD0u1n1r12 Pane9HD0u2n2 Pane9HD0u2n2r0 Pane9HD0u2n2r12 Pane9HE0u0n3
Pane9HE0u0n3r0 Pane9HE0u0n3r12 Pane9HE0u0n3r24 Pane9HE0u0n3r36 Pane9HE0u0n3r48 Pane9HE0u1n4
Pane9HE0u1n4r0 Pane9HE0u1n4r12 Pane9HE0u1n4r24 Pane9HE0u1n4r36 Pane9HE0u1n4r48 Pane9HE0u2n5
Pane9HE0u2n5r0 Pane9HE0u2n5r12 Pane9HE0u2n5r24 Pane9HE0u2n5r36 Pane9HE0u2n5r48 Quartic
QuarticBook QuarticCubic QuarticProof QuarticRows ReviewAppend ReviewP10
Rows9HD0p0x1r0 Rows9HD0p0x1r11 Rows9HD0p0x1r110 Rows9HD0p0x1r121 Rows9HD0p0x1r132 Rows9HD0p0x1r144
Rows9HD0p0x1r155 Rows9HD0p0x1r166 Rows9HD0p0x1r177 Rows9HD0p0x1r188 Rows9HD0p0x1r199 Rows9HD0p0x1r210
Rows9HD0p0x1r22 Rows9HD0p0x1r222 Rows9HD0p0x1r233 Rows9HD0p0x1r244 Rows9HD0p0x1r255 Rows9HD0p0x1r33
Rows9HD0p0x1r44 Rows9HD0p0x1r55 Rows9HD0p0x1r66 Rows9HD0p0x1r77 Rows9HD0p0x1r88 Rows9HD0p0x1r99
Rows9HD0p0x2r0 Rows9HD0p0x2r109 Rows9HD0p0x2r12 Rows9HD0p0x2r122 Rows9HD0p0x2r134 Rows9HD0p0x2r146
Rows9HD0p0x2r158 Rows9HD0p0x2r171 Rows9HD0p0x2r184 Rows9HD0p0x2r197 Rows9HD0p0x2r218 Rows9HD0p0x2r239
Rows9HD0p0x2r24 Rows9HD0p0x2r260 Rows9HD0p0x2r36 Rows9HD0p0x2r48 Rows9HD0p0x2r61 Rows9HD0p0x2r72
Rows9HD0p0x2r85 Rows9HD0p0x2r97 Rows9HE0p0x1r0 Rows9HE0p0x1r11 Rows9HE0p0x1r14 Rows9HE0p0x1r18
Rows9HE0p0x1r2 Rows9HE0p0x1r22 Rows9HE0p0x1r27 Rows9HE0p0x1r32 Rows9HE0p0x1r37 Rows9HE0p0x1r42
Rows9HE0p0x1r47 Rows9HE0p0x1r5 Rows9HE0p0x1r8 Rows9HE0p0x2r0 Rows9HE0p0x2r10 Rows9HE0p0x2r14
Rows9HE0p0x2r19 Rows9HE0p0x2r24 Rows9HE0p0x2r29 Rows9HE0p0x2r3 Rows9HE0p0x2r34 Rows9HE0p0x2r39
Rows9HE0p0x2r44 Rows9HE0p0x2r49 Rows9HE0p0x2r6 TailsP10 TenBranches TenMark0
TenMark1 TenMark10 TenMark11 TenMark12 TenMark13 TenMark14
TenMark15 TenMark16 TenMark17 TenMark18 TenMark19 TenMark2
TenMark20 TenMark21 TenMark22 TenMark23 TenMark24 TenMark25
TenMark26 TenMark27 TenMark28 TenMark3 TenMark4 TenMark5
TenMark6 TenMark7 TenMark8 TenMark9 TenMarked TenReview0
TenReview1 TenReview2 TenReview3 TenReview4 TenReview4x0 TenReview4x1
TenReview4x2 TenReview4x3 TenReview4x4 TenReview4x5 TenReview5 TenReview5x0
TenReview5x1 TenReview5x2 TenReview5x3 TenReview5x4 TenReview5x5 TenReview6
TenReview6x0 TenReview6x1 TenReview6x2 TenReview6x3 TenReview6x4 TenReview6x5
TenReview7 TenReview8 TenReview8x0 TenReview8x1 TenReview8x2 TenReview8x3
TenReview8x4 TenReview8x5 TenReview9 TenRows0 TenRows1 TenRows2
TenRows3 TenRows4
""".split())
    tag = PART_NAMES[18]
    groups[tag].extend(["Band9ES", "Band9TR"])
    owners[tag].update("""
Band9ES Band9TR Map9ES0p0x4 Map9ES0p0x5 Map9ES0p0x6 Map9ES0p0x7
Map9ES0p2x5 Map9ES0p2x6 Map9ES10p0x4 Map9ES10p0x5 Map9ES10p0x6 Map9ES10p0x7
Map9ES10p1x4 Map9ES10p1x5 Map9ES10p1x6 Map9ES10p1x7 Map9ES10p2x4 Map9ES10p2x5
Map9ES10p2x6 Map9ES11p0x4 Map9ES11p0x5 Map9ES11p1x4 Map9ES11p1x5 Map9ES11p2x5
Map9ES11p3x5 Map9ES13p0x4 Map9ES13p0x5 Map9ES13p1x4 Map9ES13p1x5 Map9ES13p2x5
Map9ES13p3x5 Map9ES14p0x4 Map9ES14p0x5 Map9ES14p0x7 Map9ES14p1x4 Map9ES14p1x7
Map9ES14p2x4 Map9ES15p0x5 Map9ES15p0x6 Map9ES15p1x5 Map9ES15p1x6 Map9ES15p2x5
Map9ES15p2x6 Map9ES17p0x4 Map9ES17p0x5 Map9ES17p1x4 Map9ES17p1x5 Map9ES19p0x5
Map9ES19p0x6 Map9ES19p1x5 Map9ES1p0x4 Map9ES1p0x5 Map9ES1p0x6 Map9ES1p0x7
Map9ES1p1x4 Map9ES1p1x5 Map9ES1p1x6 Map9ES1p1x7 Map9ES1p2x4 Map9ES1p2x6
Map9ES1p2x7 Map9ES1p3x4 Map9ES1p3x6 Map9ES1p3x7 Map9ES2p0x4 Map9ES2p0x5
Map9ES2p0x6 Map9ES2p0x7 Map9ES2p1x4 Map9ES2p1x5 Map9ES2p1x6 Map9ES2p2x4
Map9ES2p2x6 Map9ES2p3x4 Map9ES3p0x4 Map9ES3p0x5 Map9ES3p0x6 Map9ES3p0x7
Map9ES3p1x4 Map9ES3p1x5 Map9ES3p1x7 Map9ES3p2x5 Map9ES4p0x4 Map9ES4p0x5
Map9ES4p0x6 Map9ES4p0x7 Map9ES4p1x4 Map9ES4p1x5 Map9ES4p1x6 Map9ES4p1x7
Map9ES4p2x4 Map9ES4p2x7 Map9ES4p3x5 Map9ES4p3x6 Map9ES5p0x4 Map9ES5p0x5
Map9ES5p0x6 Map9ES5p0x7 Map9ES5p1x4 Map9ES5p1x5 Map9ES5p1x7 Map9ES6p0x4
Map9ES6p0x5 Map9ES6p0x6 Map9ES6p0x7 Map9ES6p1x4 Map9ES6p1x5 Map9ES6p1x7
Map9ES6p2x4 Map9ES6p2x5 Map9ES6p3x4 Map9ES7p0x4 Map9ES7p0x5 Map9ES7p0x6
Map9ES7p0x7 Map9ES7p1x4 Map9ES7p1x5 Map9ES7p1x7 Map9ES7p2x5 Map9ES9p0x4
Map9ES9p0x5 Map9ES9p1x4 Map9ES9p1x5 Map9ES9p3x4 Map9ES9p3x5 Map9TR1p0x1
Map9TR2p0x1 Map9TR3p0x1 Map9TR4p0x1 NineBaseES0 NineBaseES0p0x4 NineBaseES0p0x5
NineBaseES0p0x6 NineBaseES0p0x7 NineBaseES0p2x5 NineBaseES0p2x6 NineBaseES1 NineBaseES10
NineBaseES10p0x4 NineBaseES10p0x5 NineBaseES10p0x6 NineBaseES10p0x7 NineBaseES10p1x4 NineBaseES10p1x5
NineBaseES10p1x6 NineBaseES10p1x7 NineBaseES10p2x4 NineBaseES10p2x5 NineBaseES10p2x6 NineBaseES11
NineBaseES11p0x4 NineBaseES11p0x5 NineBaseES11p1x4 NineBaseES11p1x5 NineBaseES11p2x5 NineBaseES11p3x5
NineBaseES12 NineBaseES13 NineBaseES13p0x4 NineBaseES13p0x5 NineBaseES13p1x4 NineBaseES13p1x5
NineBaseES13p2x5 NineBaseES13p3x5 NineBaseES14 NineBaseES14p0x4 NineBaseES14p0x5 NineBaseES14p0x7
NineBaseES14p1x4 NineBaseES14p1x7 NineBaseES14p2x4 NineBaseES15 NineBaseES15p0x5 NineBaseES15p0x6
NineBaseES15p1x5 NineBaseES15p1x6 NineBaseES15p2x5 NineBaseES15p2x6 NineBaseES16 NineBaseES17
NineBaseES17p0x4 NineBaseES17p0x5 NineBaseES17p1x4 NineBaseES17p1x5 NineBaseES18 NineBaseES19
NineBaseES19p0x5 NineBaseES19p0x6 NineBaseES19p1x5 NineBaseES1p0x4 NineBaseES1p0x5 NineBaseES1p0x6
NineBaseES1p0x7 NineBaseES1p1x4 NineBaseES1p1x5 NineBaseES1p1x6 NineBaseES1p1x7 NineBaseES1p2x4
NineBaseES1p2x6 NineBaseES1p2x7 NineBaseES1p3x4 NineBaseES1p3x6 NineBaseES1p3x7 NineBaseES2
NineBaseES2p0x4 NineBaseES2p0x5 NineBaseES2p0x6 NineBaseES2p0x7 NineBaseES2p1x4 NineBaseES2p1x5
NineBaseES2p1x6 NineBaseES2p2x4 NineBaseES2p2x6 NineBaseES2p3x4 NineBaseES3 NineBaseES3p0x4
NineBaseES3p0x5 NineBaseES3p0x6 NineBaseES3p0x7 NineBaseES3p1x4 NineBaseES3p1x5 NineBaseES3p1x7
NineBaseES3p2x5 NineBaseES4 NineBaseES4p0x4 NineBaseES4p0x5 NineBaseES4p0x6 NineBaseES4p0x7
NineBaseES4p1x4 NineBaseES4p1x5 NineBaseES4p1x6 NineBaseES4p1x7 NineBaseES4p2x4 NineBaseES4p2x7
NineBaseES4p3x5 NineBaseES4p3x6 NineBaseES5 NineBaseES5p0x4 NineBaseES5p0x5 NineBaseES5p0x6
NineBaseES5p0x7 NineBaseES5p1x4 NineBaseES5p1x5 NineBaseES5p1x7 NineBaseES6 NineBaseES6p0x4
NineBaseES6p0x5 NineBaseES6p0x6 NineBaseES6p0x7 NineBaseES6p1x4 NineBaseES6p1x5 NineBaseES6p1x7
NineBaseES6p2x4 NineBaseES6p2x5 NineBaseES6p3x4 NineBaseES7 NineBaseES7p0x4 NineBaseES7p0x5
NineBaseES7p0x6 NineBaseES7p0x7 NineBaseES7p1x4 NineBaseES7p1x5 NineBaseES7p1x7 NineBaseES7p2x5
NineBaseES8 NineBaseES9 NineBaseES9p0x4 NineBaseES9p0x5 NineBaseES9p1x4 NineBaseES9p1x5
NineBaseES9p3x4 NineBaseES9p3x5 NinthRoute Pane9ES0u0n31 Pane9ES0u0n31r0 Pane9ES0u0n31r12
Pane9ES0u4n32 Pane9ES0u4n32r0 Pane9ES0u4n32r12 Pane9ES0u7n33 Pane9ES0u7n33r0 Pane9ES0u7n33r12
Pane9ES10u0n88 Pane9ES10u0n88r0 Pane9ES10u0n88r12 Pane9ES10u1n93 Pane9ES10u4n89 Pane9ES10u5n90
Pane9ES10u6n91 Pane9ES10u6n91r0 Pane9ES10u6n91r12 Pane9ES10u7n92 Pane9ES11u0n94 Pane9ES11u0n94r0
Pane9ES11u0n94r12 Pane9ES11u1n97 Pane9ES11u2n98 Pane9ES11u3n99 Pane9ES11u4n95 Pane9ES11u5n96
Pane9ES13u0n100 Pane9ES13u0n100r0 Pane9ES13u0n100r12 Pane9ES13u1n103 Pane9ES13u2n104 Pane9ES13u2n104r0
Pane9ES13u2n104r12 Pane9ES13u4n101 Pane9ES13u5n102 Pane9ES14u0n105 Pane9ES14u1n109 Pane9ES14u1n109r0
Pane9ES14u1n109r12 Pane9ES14u2n111 Pane9ES14u4n106 Pane9ES14u4n112 Pane9ES14u5n107 Pane9ES14u7n108
Pane9ES14u7n108r0 Pane9ES14u7n108r12 Pane9ES14u7n110 Pane9ES14u7n110r0 Pane9ES14u7n110r12 Pane9ES15u0n113
Pane9ES15u1n115 Pane9ES15u1n115r0 Pane9ES15u1n115r12 Pane9ES15u5n114 Pane9ES15u5n114r0 Pane9ES15u5n114r12
Pane9ES17u1n116 Pane9ES17u1n116r0 Pane9ES17u1n116r12 Pane9ES17u4n117 Pane9ES17u5n118 Pane9ES19u0n119
Pane9ES19u0n119r0 Pane9ES19u0n119r12 Pane9ES19u1n122 Pane9ES19u5n120 Pane9ES19u6n121 Pane9ES19u6n121r0
Pane9ES19u6n121r12 Pane9ES1u0n34 Pane9ES1u0n34r0 Pane9ES1u0n34r12 Pane9ES1u1n38 Pane9ES1u2n39
Pane9ES1u2n39r0 Pane9ES1u2n39r12 Pane9ES1u4n35 Pane9ES1u5n36 Pane9ES1u6n37 Pane9ES1u6n37r0
Pane9ES1u6n37r12 Pane9ES2u0n40 Pane9ES2u0n40r0 Pane9ES2u0n40r12 Pane9ES2u1n45 Pane9ES2u1n45r0
Pane9ES2u1n45r12 Pane9ES2u2n46 Pane9ES2u3n47 Pane9ES2u4n41 Pane9ES2u5n42 Pane9ES2u5n42r0
Pane9ES2u5n42r12 Pane9ES2u6n43 Pane9ES2u7n44 Pane9ES2u7n44r0 Pane9ES2u7n44r12 Pane9ES3u0n48
Pane9ES3u0n48r0 Pane9ES3u0n48r12 Pane9ES3u1n53 Pane9ES3u2n54 Pane9ES3u4n49 Pane9ES3u5n50
Pane9ES3u6n51 Pane9ES3u6n51r0 Pane9ES3u6n51r12 Pane9ES3u7n52 Pane9ES4u0n55 Pane9ES4u1n60
Pane9ES4u2n61 Pane9ES4u2n61r0 Pane9ES4u2n61r12 Pane9ES4u3n62 Pane9ES4u4n56 Pane9ES4u5n57
Pane9ES4u5n57r0 Pane9ES4u5n57r12 Pane9ES4u6n58 Pane9ES4u7n59 Pane9ES5u0n63 Pane9ES5u1n67
Pane9ES5u4n64 Pane9ES5u5n65 Pane9ES5u5n65r0 Pane9ES5u5n65r12 Pane9ES5u6n66 Pane9ES6u0n68
Pane9ES6u0n68r0 Pane9ES6u0n68r12 Pane9ES6u1n72 Pane9ES6u2n74 Pane9ES6u5n69 Pane9ES6u5n75
Pane9ES6u6n70 Pane9ES6u6n70r0 Pane9ES6u6n70r12 Pane9ES6u7n71 Pane9ES6u7n73 Pane9ES7u0n76
Pane9ES7u1n81 Pane9ES7u1n81r0 Pane9ES7u1n81r12 Pane9ES7u2n83 Pane9ES7u2n83r0 Pane9ES7u2n83r12
Pane9ES7u4n77 Pane9ES7u4n77r0 Pane9ES7u4n77r12 Pane9ES7u4n82 Pane9ES7u4n82r0 Pane9ES7u4n82r12
Pane9ES7u5n78 Pane9ES7u5n78r0 Pane9ES7u5n78r12 Pane9ES7u5n84 Pane9ES7u5n84r0 Pane9ES7u5n84r12
Pane9ES7u6n79 Pane9ES7u7n80 Pane9ES9u0n85 Pane9ES9u1n87 Pane9ES9u4n86 QuarticClass
QuarticCode QuarticMove Ring9ES0 Ring9ES1 Ring9ES10 Ring9ES11
Ring9ES12 Ring9ES13 Ring9ES14 Ring9ES15 Ring9ES16 Ring9ES17
Ring9ES18 Ring9ES19 Ring9ES2 Ring9ES3 Ring9ES4 Ring9ES5
Ring9ES6 Ring9ES7 Ring9ES8 Ring9ES9 Rows9ES0p0x4r0 Rows9ES0p0x7r0
Rows9ES10p0x4r0 Rows9ES10p0x5r0 Rows9ES10p0x6r0 Rows9ES10p0x6r11 Rows9ES10p0x7r0 Rows9ES10p1x4r0
Rows9ES10p1x5r0 Rows9ES10p1x6r0 Rows9ES10p1x7r0 Rows9ES11p0x4r0 Rows9ES11p0x5r0 Rows9ES11p1x4r0
Rows9ES11p1x5r0 Rows9ES11p2x5r0 Rows9ES11p3x5r0 Rows9ES13p0x4r0 Rows9ES13p0x5r0 Rows9ES13p1x4r0
Rows9ES13p1x5r0 Rows9ES13p2x5r0 Rows9ES14p0x4r0 Rows9ES14p0x5r0 Rows9ES14p0x7r0 Rows9ES14p1x4r0
Rows9ES14p1x7r0 Rows9ES14p2x4r0 Rows9ES15p0x5r0 Rows9ES15p1x5r0 Rows9ES15p1x5r11 Rows9ES17p1x4r0
Rows9ES17p1x5r0 Rows9ES19p0x5r0 Rows9ES19p0x6r0 Rows9ES19p1x5r0 Rows9ES1p0x4r0 Rows9ES1p0x5r0
Rows9ES1p0x6r0 Rows9ES1p0x6r11 Rows9ES1p1x4r0 Rows9ES1p1x5r0 Rows9ES1p1x6r0 Rows9ES1p2x4r0
Rows9ES1p2x6r0 Rows9ES2p0x4r0 Rows9ES2p0x5r0 Rows9ES2p0x6r0 Rows9ES2p0x7r0 Rows9ES2p1x4r0
Rows9ES2p1x5r0 Rows9ES2p1x6r0 Rows9ES2p2x4r0 Rows9ES2p2x6r0 Rows9ES2p3x4r0 Rows9ES3p0x4r0
Rows9ES3p0x5r0 Rows9ES3p0x6r0 Rows9ES3p0x7r0 Rows9ES3p1x4r0 Rows9ES3p1x5r0 Rows9ES3p1x7r0
Rows9ES3p2x5r0 Rows9ES4p0x4r0 Rows9ES4p0x5r0 Rows9ES4p0x6r0 Rows9ES4p0x7r0 Rows9ES4p1x4r0
Rows9ES4p1x5r0 Rows9ES4p1x6r0 Rows9ES4p1x7r0 Rows9ES4p2x4r0 Rows9ES4p2x7r0 Rows9ES4p3x5r0
Rows9ES4p3x6r0 Rows9ES5p0x4r0 Rows9ES5p0x5r0 Rows9ES5p0x6r0 Rows9ES5p1x4r0 Rows9ES5p1x5r0
Rows9ES6p0x5r0 Rows9ES6p0x6r0 Rows9ES6p0x7r0 Rows9ES6p1x5r0 Rows9ES6p1x7r0 Rows9ES6p2x5r0
Rows9ES7p0x4r0 Rows9ES7p0x5r0 Rows9ES7p0x6r0 Rows9ES7p0x7r0 Rows9ES7p1x4r0 Rows9ES7p1x5r0
Rows9ES7p1x7r0 Rows9ES7p2x5r0 Rows9ES9p0x4r0 Rows9ES9p1x4r0 Rows9TR1p0x1r0 Rows9TR1p0x1r12
Rows9TR1p0x1r17 Rows9TR1p0x1r22 Rows9TR1p0x1r27 Rows9TR1p0x1r3 Rows9TR1p0x1r32 Rows9TR1p0x1r37
Rows9TR1p0x1r42 Rows9TR1p0x1r47 Rows9TR1p0x1r8 Rows9TR2p0x1r0 Rows9TR2p0x1r10 Rows9TR2p0x1r15
Rows9TR2p0x1r20 Rows9TR2p0x1r24 Rows9TR2p0x1r27 Rows9TR2p0x1r30 Rows9TR2p0x1r33 Rows9TR2p0x1r36
Rows9TR2p0x1r39 Rows9TR2p0x1r42 Rows9TR2p0x1r45 Rows9TR2p0x1r5 Rows9TR3p0x1r0 Rows9TR3p0x1r13
Rows9TR3p0x1r19 Rows9TR3p0x1r23 Rows9TR3p0x1r26 Rows9TR3p0x1r29 Rows9TR3p0x1r32 Rows9TR3p0x1r35
Rows9TR3p0x1r38 Rows9TR3p0x1r4 Rows9TR3p0x1r41 Rows9TR3p0x1r44 Rows9TR3p0x1r47 Rows9TR3p0x1r9
Rows9TR4p0x1r0 Rows9TR4p0x1r13 Rows9TR4p0x1r20 Rows9TR4p0x1r28 Rows9TR4p0x1r34 Rows9TR4p0x1r40
Rows9TR4p0x1r46 Rows9TR4p0x1r7
""".split())
    tag = PART_NAMES[19]
    groups[tag].extend(["Band9SB"])
    owners[tag].update("""
Band9SB Map9SB0p0x1 Map9SB0p0x2 Map9SB0p0x3 Map9SB1p0x1 Map9SB1p0x2
Map9SB1p0x3 Map9SB1p0x4 Map9SB1p0x5 Map9SB1p1x0 Map9SB1p1x2 Map9SB1p1x3
Map9SB1p1x4 Map9SB1p1x5 Map9SB1p2x0 Map9SB1p2x1 Map9SB1p2x3 Map9SB1p2x4
Map9SB1p2x5 Map9SB3p0x1 Map9SB3p0x2 Map9SB3p0x3 Map9SB3p0x4 Map9SB3p0x5
NineArmVg0 NineArmVg1 NineArmVg10 NineArmVg2 NineArmVg3 NineArmVg4
NineArmVg5 NineArmVg6 NineArmVg7 NineArmVg8 NineArmVg9 NineBaseSF0
NineBaseSF0p0x1 NineBaseSF0p0x2 NineBaseSF0p0x3 NineBaseSF1 NineBaseSF1p0x1 NineBaseSF1p0x2
NineBaseSF1p0x3 NineBaseSF1p0x4 NineBaseSF1p0x5 NineBaseSF1p1x0 NineBaseSF1p1x2 NineBaseSF1p1x3
NineBaseSF1p1x4 NineBaseSF1p1x5 NineBaseSF1p2x0 NineBaseSF1p2x1 NineBaseSF1p2x3 NineBaseSF1p2x4
NineBaseSF1p2x5 NineBaseSF2 NineBaseSF3 NineBaseSF3p0x1 NineBaseSF3p0x2 NineBaseSF3p0x3
NineBaseSF3p0x4 NineBaseSF3p0x5 NineBaseSF4 Pane9SB0u0n153 Pane9SB0u0n153r0 Pane9SB0u0n153r12
Pane9SB0u0n153r24 Pane9SB0u0n153r36 Pane9SB1u0n154 Pane9SB1u0n154r0 Pane9SB1u0n154r12 Pane9SB1u1n155
Pane9SB1u2n156 Pane9SB1u2n156r0 Pane9SB1u2n156r12 Pane9SB1u2n156r24 Pane9SB1u2n156r36 Pane9SB3u0n157
Pane9SB3u0n157r0 Pane9SB3u0n157r12 Pane9SF0u1n135 Pane9SF0u1n135r0 Pane9SF0u1n135r12 Pane9SF0u1n135r24
Pane9SF0u1n135r36 Pane9SF0u1n135r48 Pane9SF0u1n135r60 Pane9SF0u1n135r72 Pane9SF0u1n135r84 Pane9SF0u2n136
Pane9SF0u2n136r0 Pane9SF0u2n136r12 Pane9SF0u2n136r24 Pane9SF0u2n136r36 Pane9SF0u2n136r48 Pane9SF0u2n136r60
Pane9SF0u2n136r72 Pane9SF0u2n136r84 Pane9SF0u3n137 Pane9SF0u3n137r0 Pane9SF0u3n137r12 Pane9SF0u3n137r24
Pane9SF0u3n137r36 Pane9SF0u3n137r48 Pane9SF0u3n137r60 Pane9SF0u3n137r72 Pane9SF0u3n137r84 Pane9SF1u0n145
Pane9SF1u0n145r0 Pane9SF1u0n145r12 Pane9SF1u0n145r24 Pane9SF1u0n145r36 Pane9SF1u0n145r48 Pane9SF1u1n139
Pane9SF1u1n139r0 Pane9SF1u1n139r12 Pane9SF1u2n140 Pane9SF1u2n140r0 Pane9SF1u2n140r12 Pane9SF1u2n140r24
Pane9SF1u2n140r36 Pane9SF1u2n140r48 Pane9SF1u2n140r60 Pane9SF1u2n140r72 Pane9SF1u2n140r84 Pane9SF1u3n141
Pane9SF1u3n141r0 Pane9SF1u3n141r12 Pane9SF1u4n142 Pane9SF1u4n142r0 Pane9SF1u4n142r12 Pane9SF1u4n142r24
Pane9SF1u4n142r36 Pane9SF1u4n142r48 Pane9SF1u4n142r60 Pane9SF1u4n142r72 Pane9SF1u4n142r84 Pane9SF1u5n143
Pane9SF1u5n143r0 Pane9SF1u5n143r12 Pane9SF1u5n143r24 Pane9SF1u5n143r36 Pane9SF1u5n143r48 Pane9SF3u1n148
Pane9SF3u1n148r0 Pane9SF3u1n148r12 Pane9SF3u1n148r24 Pane9SF3u1n148r36 Pane9SF3u1n148r48 Pane9SF3u2n149
Pane9SF3u2n149r0 Pane9SF3u2n149r12 Pane9SF3u2n149r24 Pane9SF3u2n149r36 Pane9SF3u2n149r48 Pane9SF3u3n150
Pane9SF3u3n150r0 Pane9SF3u3n150r12 Pane9SF3u3n150r24 Pane9SF3u3n150r36 Pane9SF3u3n150r48 Pane9SF3u4n151
Pane9SF3u4n151r0 Pane9SF3u4n151r12 Pane9SF3u4n151r24 Pane9SF3u4n151r36 Pane9SF3u4n151r48 Pane9SF3u5n152
Pane9SF3u5n152r0 Pane9SF3u5n152r12 Pane9SF3u5n152r24 Pane9SF3u5n152r36 Pane9SF3u5n152r48 Ring9SB0
Ring9SB1 Ring9SB2 Ring9SB3 Ring9SB4 Rows9SB0p0x1r0 Rows9SB0p0x1r1
Rows9SB0p0x1r10 Rows9SB0p0x1r11 Rows9SB0p0x1r13 Rows9SB0p0x1r14 Rows9SB0p0x1r15 Rows9SB0p0x1r17
Rows9SB0p0x1r19 Rows9SB0p0x1r2 Rows9SB0p0x1r20 Rows9SB0p0x1r21 Rows9SB0p0x1r22 Rows9SB0p0x1r23
Rows9SB0p0x1r24 Rows9SB0p0x1r25 Rows9SB0p0x1r27 Rows9SB0p0x1r28 Rows9SB0p0x1r29 Rows9SB0p0x1r3
Rows9SB0p0x1r30 Rows9SB0p0x1r31 Rows9SB0p0x1r32 Rows9SB0p0x1r33 Rows9SB0p0x1r34 Rows9SB0p0x1r35
Rows9SB0p0x1r36 Rows9SB0p0x1r37 Rows9SB0p0x1r38 Rows9SB0p0x1r39 Rows9SB0p0x1r4 Rows9SB0p0x1r40
Rows9SB0p0x1r41 Rows9SB0p0x1r5 Rows9SB0p0x1r6 Rows9SB0p0x1r8 Rows9SB0p0x1r9 Rows9SB0p0x2r0
Rows9SB0p0x2r1 Rows9SB0p0x2r10 Rows9SB0p0x2r11 Rows9SB0p0x2r12 Rows9SB0p0x2r13 Rows9SB0p0x2r14
Rows9SB0p0x2r15 Rows9SB0p0x2r16 Rows9SB0p0x2r17 Rows9SB0p0x2r18 Rows9SB0p0x2r19 Rows9SB0p0x2r2
Rows9SB0p0x2r21 Rows9SB0p0x2r23 Rows9SB0p0x2r25 Rows9SB0p0x2r27 Rows9SB0p0x2r29 Rows9SB0p0x2r3
Rows9SB0p0x2r32 Rows9SB0p0x2r35 Rows9SB0p0x2r38 Rows9SB0p0x2r4 Rows9SB0p0x2r41 Rows9SB0p0x2r5
Rows9SB0p0x2r6 Rows9SB0p0x2r7 Rows9SB0p0x2r8 Rows9SB0p0x3r0 Rows9SB0p0x3r1 Rows9SB0p0x3r10
Rows9SB0p0x3r11 Rows9SB0p0x3r12 Rows9SB0p0x3r13 Rows9SB0p0x3r14 Rows9SB0p0x3r15 Rows9SB0p0x3r16
Rows9SB0p0x3r17 Rows9SB0p0x3r18 Rows9SB0p0x3r19 Rows9SB0p0x3r2 Rows9SB0p0x3r20 Rows9SB0p0x3r21
Rows9SB0p0x3r22 Rows9SB0p0x3r23 Rows9SB0p0x3r24 Rows9SB0p0x3r25 Rows9SB0p0x3r26 Rows9SB0p0x3r27
Rows9SB0p0x3r28 Rows9SB0p0x3r29 Rows9SB0p0x3r3 Rows9SB0p0x3r30 Rows9SB0p0x3r31 Rows9SB0p0x3r32
Rows9SB0p0x3r33 Rows9SB0p0x3r34 Rows9SB0p0x3r35 Rows9SB0p0x3r36 Rows9SB0p0x3r37 Rows9SB0p0x3r38
Rows9SB0p0x3r39 Rows9SB0p0x3r4 Rows9SB0p0x3r40 Rows9SB0p0x3r41 Rows9SB0p0x3r5 Rows9SB0p0x3r6
Rows9SB0p0x3r7 Rows9SB0p0x3r8 Rows9SB0p0x3r9 Rows9SB1p0x1r0 Rows9SB1p0x1r12 Rows9SB1p0x1r18
Rows9SB1p0x1r6 Rows9SB1p0x2r0 Rows9SB1p0x2r1 Rows9SB1p0x2r10 Rows9SB1p0x2r11 Rows9SB1p0x2r12
Rows9SB1p0x2r14 Rows9SB1p0x2r15 Rows9SB1p0x2r16 Rows9SB1p0x2r17 Rows9SB1p0x2r18 Rows9SB1p0x2r19
Rows9SB1p0x2r2 Rows9SB1p0x2r20 Rows9SB1p0x2r21 Rows9SB1p0x2r22 Rows9SB1p0x2r23 Rows9SB1p0x2r3
Rows9SB1p0x2r4 Rows9SB1p0x2r5 Rows9SB1p0x2r6 Rows9SB1p0x2r7 Rows9SB1p0x2r8 Rows9SB1p0x2r9
Rows9SB1p0x3r0 Rows9SB1p0x3r17 Rows9SB1p0x3r6 Rows9SB1p0x4r0 Rows9SB1p0x4r10 Rows9SB1p0x4r12
Rows9SB1p0x4r13 Rows9SB1p0x4r14 Rows9SB1p0x4r15 Rows9SB1p0x4r16 Rows9SB1p0x4r17 Rows9SB1p0x4r18
Rows9SB1p0x4r19 Rows9SB1p0x4r2 Rows9SB1p0x4r20 Rows9SB1p0x4r21 Rows9SB1p0x4r22 Rows9SB1p0x4r4
Rows9SB1p0x4r6 Rows9SB1p0x4r8 Rows9SB1p0x5r0 Rows9SB1p0x5r12 Rows9SB1p0x5r15 Rows9SB1p0x5r18
Rows9SB1p0x5r21 Rows9SB1p0x5r3 Rows9SB1p0x5r6 Rows9SB1p0x5r9 Rows9SB1p1x0r0 Rows9SB1p1x0r3
Rows9SB1p1x0r6 Rows9SB1p1x0r9 Rows9SB1p1x2r0 Rows9SB1p1x2r1 Rows9SB1p1x2r10 Rows9SB1p1x2r11
Rows9SB1p1x2r2 Rows9SB1p1x2r3 Rows9SB1p1x2r4 Rows9SB1p1x2r5 Rows9SB1p1x2r6 Rows9SB1p1x2r7
Rows9SB1p1x2r8 Rows9SB1p1x2r9 Rows9SB1p1x3r0 Rows9SB1p1x3r6 Rows9SB1p1x4r0 Rows9SB1p1x4r10
Rows9SB1p1x4r2 Rows9SB1p1x4r4 Rows9SB1p1x4r6 Rows9SB1p1x4r8 Rows9SB1p1x5r0 Rows9SB1p1x5r10
Rows9SB1p1x5r5 Rows9SB1p2x0r0 Rows9SB1p2x0r12 Rows9SB1p2x0r15 Rows9SB1p2x0r18 Rows9SB1p2x0r21
Rows9SB1p2x0r24 Rows9SB1p2x0r27 Rows9SB1p2x0r3 Rows9SB1p2x0r30 Rows9SB1p2x0r33 Rows9SB1p2x0r36
Rows9SB1p2x0r39 Rows9SB1p2x0r6 Rows9SB1p2x0r9 Rows9SB1p2x1r0 Rows9SB1p2x1r12 Rows9SB1p2x1r18
Rows9SB1p2x1r24 Rows9SB1p2x1r30 Rows9SB1p2x1r36 Rows9SB1p2x1r6 Rows9SB1p2x3r0 Rows9SB1p2x3r14
Rows9SB1p2x3r22 Rows9SB1p2x3r29 Rows9SB1p2x3r35 Rows9SB1p2x3r41 Rows9SB1p2x3r6 Rows9SB1p2x4r0
Rows9SB1p2x4r1 Rows9SB1p2x4r10 Rows9SB1p2x4r11 Rows9SB1p2x4r12 Rows9SB1p2x4r13 Rows9SB1p2x4r14
Rows9SB1p2x4r15 Rows9SB1p2x4r16 Rows9SB1p2x4r17 Rows9SB1p2x4r18 Rows9SB1p2x4r19 Rows9SB1p2x4r2
Rows9SB1p2x4r20 Rows9SB1p2x4r21 Rows9SB1p2x4r22 Rows9SB1p2x4r23 Rows9SB1p2x4r24 Rows9SB1p2x4r25
Rows9SB1p2x4r26 Rows9SB1p2x4r27 Rows9SB1p2x4r28 Rows9SB1p2x4r29 Rows9SB1p2x4r3 Rows9SB1p2x4r30
Rows9SB1p2x4r31 Rows9SB1p2x4r32 Rows9SB1p2x4r33 Rows9SB1p2x4r34 Rows9SB1p2x4r35 Rows9SB1p2x4r36
Rows9SB1p2x4r37 Rows9SB1p2x4r38 Rows9SB1p2x4r39 Rows9SB1p2x4r4 Rows9SB1p2x4r40 Rows9SB1p2x4r41
Rows9SB1p2x4r5 Rows9SB1p2x4r6 Rows9SB1p2x4r7 Rows9SB1p2x4r8 Rows9SB1p2x4r9 Rows9SB1p2x5r0
Rows9SB1p2x5r13 Rows9SB1p2x5r16 Rows9SB1p2x5r19 Rows9SB1p2x5r24 Rows9SB1p2x5r29 Rows9SB1p2x5r3
Rows9SB1p2x5r34 Rows9SB1p2x5r39 Rows9SB1p2x5r6 Rows9SB1p2x5r9 Rows9SB3p0x1r0 Rows9SB3p0x1r12
Rows9SB3p0x1r15 Rows9SB3p0x1r18 Rows9SB3p0x1r21 Rows9SB3p0x1r3 Rows9SB3p0x1r6 Rows9SB3p0x1r9
Rows9SB3p0x2r0 Rows9SB3p0x2r12 Rows9SB3p0x2r15 Rows9SB3p0x2r18 Rows9SB3p0x2r21 Rows9SB3p0x2r3
Rows9SB3p0x2r6 Rows9SB3p0x2r9 Rows9SB3p0x3r0 Rows9SB3p0x3r10 Rows9SB3p0x3r15 Rows9SB3p0x3r20
Rows9SB3p0x3r3 Rows9SB3p0x3r6 Rows9SB3p0x4r0 Rows9SB3p0x4r10 Rows9SB3p0x4r14 Rows9SB3p0x4r17
Rows9SB3p0x4r20 Rows9SB3p0x4r5 Rows9SB3p0x5r0 Rows9SB3p0x5r12 Rows9SB3p0x5r15 Rows9SB3p0x5r18
Rows9SB3p0x5r21 Rows9SB3p0x5r3 Rows9SB3p0x5r6 Rows9SB3p0x5r9 TailsV
""".split())
    tag = PART_NAMES[20]
    groups[tag].extend(["Band9SF", "Band9FS"])
    owners[tag].update("""
Band9FS Band9SF Map9FS0p2x0 Map9FS0p2x1 Map9FS1p2x0 Map9FS1p2x1
Map9FS1p2x4 Map9FS1p3x0 Map9FS1p3x1 Map9FS1p3x4 Map9FS2p0x3 Map9FS2p1x3
Map9SF0p0x1 Map9SF0p0x2 Map9SF0p0x3 Map9SF1p0x1 Map9SF1p0x2 Map9SF1p0x3
Map9SF1p0x4 Map9SF1p0x5 Map9SF1p1x0 Map9SF1p1x2 Map9SF1p1x3 Map9SF1p1x4
Map9SF1p1x5 Map9SF1p2x0 Map9SF1p2x1 Map9SF1p2x3 Map9SF1p2x4 Map9SF1p2x5
Map9SF3p0x1 Map9SF3p0x2 Map9SF3p0x3 Map9SF3p0x4 Map9SF3p0x5 NineArm5g0
NineArm5g1 NineArm5g2 NineArm5g3 NineArm5g4 NineArmWg0 NineArmWg1
NineArmWg10 NineArmWg11 NineArmWg12 NineArmWg13 NineArmWg14 NineArmWg15
NineArmWg16 NineArmWg17 NineArmWg18 NineArmWg19 NineArmWg2 NineArmWg3
NineArmWg4 NineArmWg5 NineArmWg6 NineArmWg7 NineArmWg8 NineArmWg9
NineBaseFS0 NineBaseFS0p2x0 NineBaseFS0p2x1 NineBaseFS1 NineBaseFS1p2x0 NineBaseFS1p2x1
NineBaseFS1p2x4 NineBaseFS1p3x0 NineBaseFS1p3x1 NineBaseFS1p3x4 NineBaseFS2 NineBaseFS2p0x3
NineBaseFS2p1x3 Pane9FS0u0n124 Pane9FS0u0n124r0 Pane9FS0u0n124r12 Pane9FS0u0n124r24 Pane9FS0u0n124r36
Pane9FS0u0n124r48 Pane9FS0u0n124r60 Pane9FS0u0n124r72 Pane9FS0u0n124r84 Pane9FS0u1n125 Pane9FS0u1n125r0
Pane9FS0u1n125r12 Pane9FS0u1n125r24 Pane9FS0u1n125r36 Pane9FS0u1n125r48 Pane9FS0u1n125r60 Pane9FS0u1n125r72
Pane9FS0u1n125r84 Pane9FS0u2n123 Pane9FS1u0n127 Pane9FS1u0n127r0 Pane9FS1u0n127r12 Pane9FS1u0n127r24
Pane9FS1u0n127r36 Pane9FS1u0n127r48 Pane9FS1u0n127r60 Pane9FS1u1n128 Pane9FS1u1n128r0 Pane9FS1u1n128r12
Pane9FS1u1n128r24 Pane9FS1u1n128r36 Pane9FS1u1n128r48 Pane9FS1u1n128r60 Pane9FS1u1n128r72 Pane9FS1u1n128r84
Pane9FS1u2n126 Pane9FS1u3n130 Pane9FS1u3n130r0 Pane9FS1u3n130r12 Pane9FS1u4n129 Pane9FS1u4n129r0
Pane9FS1u4n129r12 Pane9FS1u4n129r24 Pane9FS1u4n129r36 Pane9FS1u4n129r48 Pane9FS1u4n129r60 Pane9FS1u4n129r72
Pane9FS1u4n129r84 Pane9FS2u0n131 Pane9FS2u0n131r0 Pane9FS2u0n131r12 Pane9FS2u1n133 Pane9FS2u3n132
Pane9FS2u3n132r0 Pane9FS2u3n132r108 Pane9FS2u3n132r12 Pane9FS2u3n132r120 Pane9FS2u3n132r132 Pane9FS2u3n132r144
Pane9FS2u3n132r156 Pane9FS2u3n132r24 Pane9FS2u3n132r36 Pane9FS2u3n132r48 Pane9FS2u3n132r60 Pane9FS2u3n132r72
Pane9FS2u3n132r84 Pane9FS2u3n132r96 Pane9SF0u0n134 Pane9SF0u0n134r0 Pane9SF0u0n134r12 Pane9SF1u0n138
Pane9SF1u1n144 Pane9SF1u2n146 Pane9SF1u2n146r0 Pane9SF1u2n146r12 Pane9SF3u0n147 Ring9FS0
Ring9FS1 Ring9FS2 Ring9SF0 Ring9SF1 Ring9SF2 Ring9SF3
Ring9SF4 Rows9FS0p2x0r0 Rows9FS0p2x0r10 Rows9FS0p2x0r2 Rows9FS0p2x0r4 Rows9FS0p2x0r6
Rows9FS0p2x0r8 Rows9FS0p2x1r0 Rows9FS0p2x1r1 Rows9FS0p2x1r10 Rows9FS0p2x1r2 Rows9FS0p2x1r3
Rows9FS0p2x1r4 Rows9FS0p2x1r5 Rows9FS0p2x1r6 Rows9FS0p2x1r7 Rows9FS0p2x1r8 Rows9FS0p2x1r9
Rows9FS1p2x0r0 Rows9FS1p2x0r3 Rows9FS1p2x0r6 Rows9FS1p2x0r9 Rows9FS1p2x1r0 Rows9FS1p2x1r1
Rows9FS1p2x1r10 Rows9FS1p2x1r2 Rows9FS1p2x1r3 Rows9FS1p2x1r4 Rows9FS1p2x1r5 Rows9FS1p2x1r6
Rows9FS1p2x1r7 Rows9FS1p2x1r8 Rows9FS1p2x1r9 Rows9FS1p2x4r0 Rows9FS1p2x4r1 Rows9FS1p2x4r10
Rows9FS1p2x4r2 Rows9FS1p2x4r3 Rows9FS1p2x4r4 Rows9FS1p2x4r5 Rows9FS1p2x4r6 Rows9FS1p2x4r7
Rows9FS1p2x4r8 Rows9FS1p2x4r9 Rows9FS1p3x0r0 Rows9FS1p3x0r10 Rows9FS1p3x0r12 Rows9FS1p3x0r2
Rows9FS1p3x0r4 Rows9FS1p3x0r6 Rows9FS1p3x0r8 Rows9FS1p3x1r0 Rows9FS1p3x1r10 Rows9FS1p3x1r12
Rows9FS1p3x1r3 Rows9FS1p3x1r6 Rows9FS1p3x1r8 Rows9FS1p3x4r0 Rows9FS1p3x4r1 Rows9FS1p3x4r10
Rows9FS1p3x4r11 Rows9FS1p3x4r12 Rows9FS1p3x4r2 Rows9FS1p3x4r3 Rows9FS1p3x4r4 Rows9FS1p3x4r5
Rows9FS1p3x4r6 Rows9FS1p3x4r7 Rows9FS1p3x4r8 Rows9FS1p3x4r9 Rows9FS2p0x3r0 Rows9FS2p0x3r1
Rows9FS2p0x3r10 Rows9FS2p0x3r11 Rows9FS2p0x3r12 Rows9FS2p0x3r2 Rows9FS2p0x3r3 Rows9FS2p0x3r4
Rows9FS2p0x3r5 Rows9FS2p0x3r6 Rows9FS2p0x3r7 Rows9FS2p0x3r8 Rows9FS2p0x3r9 Rows9FS2p1x3r0
Rows9FS2p1x3r1 Rows9FS2p1x3r10 Rows9FS2p1x3r2 Rows9FS2p1x3r3 Rows9FS2p1x3r4 Rows9FS2p1x3r5
Rows9FS2p1x3r6 Rows9FS2p1x3r7 Rows9FS2p1x3r8 Rows9FS2p1x3r9 Rows9SF0p0x1r0 Rows9SF0p0x1r1
Rows9SF0p0x1r10 Rows9SF0p0x1r11 Rows9SF0p0x1r12 Rows9SF0p0x1r13 Rows9SF0p0x1r14 Rows9SF0p0x1r15
Rows9SF0p0x1r16 Rows9SF0p0x1r2 Rows9SF0p0x1r3 Rows9SF0p0x1r4 Rows9SF0p0x1r5 Rows9SF0p0x1r7
Rows9SF0p0x1r8 Rows9SF0p0x1r9 Rows9SF0p0x2r0 Rows9SF0p0x2r1 Rows9SF0p0x2r11 Rows9SF0p0x2r14
Rows9SF0p0x2r2 Rows9SF0p0x2r3 Rows9SF0p0x2r5 Rows9SF0p0x2r6 Rows9SF0p0x2r7 Rows9SF0p0x2r9
Rows9SF0p0x3r0 Rows9SF0p0x3r1 Rows9SF0p0x3r10 Rows9SF0p0x3r11 Rows9SF0p0x3r12 Rows9SF0p0x3r13
Rows9SF0p0x3r14 Rows9SF0p0x3r15 Rows9SF0p0x3r16 Rows9SF0p0x3r2 Rows9SF0p0x3r3 Rows9SF0p0x3r4
Rows9SF0p0x3r5 Rows9SF0p0x3r6 Rows9SF0p0x3r7 Rows9SF0p0x3r8 Rows9SF0p0x3r9 Rows9SF1p0x1r0
Rows9SF1p0x1r6 Rows9SF1p0x2r0 Rows9SF1p0x2r1 Rows9SF1p0x2r2 Rows9SF1p0x2r3 Rows9SF1p0x2r4
Rows9SF1p0x2r5 Rows9SF1p0x2r6 Rows9SF1p0x2r7 Rows9SF1p0x2r8 Rows9SF1p0x2r9 Rows9SF1p0x3r0
Rows9SF1p0x4r0 Rows9SF1p0x4r2 Rows9SF1p0x4r4 Rows9SF1p0x4r6 Rows9SF1p0x4r7 Rows9SF1p0x4r8
Rows9SF1p0x4r9 Rows9SF1p0x5r0 Rows9SF1p0x5r3 Rows9SF1p0x5r6 Rows9SF1p0x5r9 Rows9SF1p1x0r0
Rows9SF1p1x0r3 Rows9SF1p1x2r0 Rows9SF1p1x2r1 Rows9SF1p1x2r2 Rows9SF1p1x2r3 Rows9SF1p1x2r4
Rows9SF1p1x3r0 Rows9SF1p1x4r0 Rows9SF1p1x4r2 Rows9SF1p1x4r4 Rows9SF1p1x5r0 Rows9SF1p2x0r0
Rows9SF1p2x0r12 Rows9SF1p2x0r15 Rows9SF1p2x0r3 Rows9SF1p2x0r6 Rows9SF1p2x0r9 Rows9SF1p2x1r0
Rows9SF1p2x1r12 Rows9SF1p2x1r6 Rows9SF1p2x3r0 Rows9SF1p2x3r14 Rows9SF1p2x3r8 Rows9SF1p2x4r0
Rows9SF1p2x4r1 Rows9SF1p2x4r10 Rows9SF1p2x4r11 Rows9SF1p2x4r12 Rows9SF1p2x4r13 Rows9SF1p2x4r14
Rows9SF1p2x4r15 Rows9SF1p2x4r16 Rows9SF1p2x4r2 Rows9SF1p2x4r3 Rows9SF1p2x4r4 Rows9SF1p2x4r5
Rows9SF1p2x4r6 Rows9SF1p2x4r7 Rows9SF1p2x4r8 Rows9SF1p2x4r9 Rows9SF1p2x5r0 Rows9SF1p2x5r11
Rows9SF1p2x5r16 Rows9SF1p2x5r3 Rows9SF1p2x5r6 Rows9SF3p0x1r0 Rows9SF3p0x1r3 Rows9SF3p0x1r6
Rows9SF3p0x1r9 Rows9SF3p0x2r0 Rows9SF3p0x2r3 Rows9SF3p0x2r6 Rows9SF3p0x2r9 Rows9SF3p0x3r0
Rows9SF3p0x3r3 Rows9SF3p0x3r8 Rows9SF3p0x4r0 Rows9SF3p0x4r5 Rows9SF3p0x4r8 Rows9SF3p0x5r0
Rows9SF3p0x5r3 Rows9SF3p0x5r6 Rows9SF3p0x5r9 Tails5
""".split())
    tag = PART_NAMES[21]
    groups[tag].extend(["Band9SE", "NinthRecovery", "QuarticReport", "SpinSpectrum"])
    owners[tag].update("""
ArmGrow ArmJoin ArmSector Band9SE DirectTwin JoinRenewal
LeadFloor Map9SE0p0x3 Map9SE0p0x4 Map9SE0p0x5 Map9SE0p2x3 Map9SE0p2x4
Map9SE1p0x3 Map9SE1p0x4 Map9SE1p0x5 Map9SE1p1x3 Map9SE1p1x4 Map9SE1p1x5
Map9SE1p2x3 Map9SE1p2x5 Map9SE2p0x3 Map9SE2p0x4 Map9SE2p0x5 Map9SE2p1x3
Map9SE2p1x4 Map9SE2p1x5 Map9SE2p2x3 Map9SE2p2x5 Map9SE3p0x3 Map9SE3p0x4
Map9SE3p0x5 Map9SE4p0x3 Map9SE4p0x4 Map9SE4p0x5 Map9SE4p1x3 Map9SE4p1x4
Map9SE4p1x5 Map9SE4p2x4 Map9SE4p2x5 NineBaseSE0 NineBaseSE0p0x3 NineBaseSE0p0x4
NineBaseSE0p0x5 NineBaseSE0p2x3 NineBaseSE0p2x4 NineBaseSE1 NineBaseSE1p0x3 NineBaseSE1p0x4
NineBaseSE1p0x5 NineBaseSE1p1x3 NineBaseSE1p1x4 NineBaseSE1p1x5 NineBaseSE1p2x3 NineBaseSE1p2x5
NineBaseSE2 NineBaseSE2p0x3 NineBaseSE2p0x4 NineBaseSE2p0x5 NineBaseSE2p1x3 NineBaseSE2p1x4
NineBaseSE2p1x5 NineBaseSE2p2x3 NineBaseSE2p2x5 NineBaseSE3 NineBaseSE3p0x3 NineBaseSE3p0x4
NineBaseSE3p0x5 NineBaseSE4 NineBaseSE4p0x3 NineBaseSE4p0x4 NineBaseSE4p0x5 NineBaseSE4p1x3
NineBaseSE4p1x4 NineBaseSE4p1x5 NineBaseSE4p2x4 NineBaseSE4p2x5 NinthArm NinthBalance
NinthBendCover NinthCore NinthFive NinthFlat NinthFlatCover NinthPair
NinthPositive NinthReach NinthRecovery Pane9SE0u0n6 Pane9SE0u0n6r0 Pane9SE0u0n6r12
Pane9SE0u0n6r24 Pane9SE0u0n6r36 Pane9SE0u0n6r48 Pane9SE0u3n7 Pane9SE0u3n7r0 Pane9SE0u3n7r12
Pane9SE0u5n8 Pane9SE0u5n8r0 Pane9SE0u5n8r12 Pane9SE1u0n9 Pane9SE1u0n9r0 Pane9SE1u0n9r12
Pane9SE1u1n13 Pane9SE1u2n14 Pane9SE1u2n14r0 Pane9SE1u2n14r12 Pane9SE1u2n14r24 Pane9SE1u2n14r36
Pane9SE1u2n14r48 Pane9SE1u3n10 Pane9SE1u4n11 Pane9SE1u4n11r0 Pane9SE1u4n11r12 Pane9SE1u5n12
Pane9SE2u0n15 Pane9SE2u0n15r0 Pane9SE2u0n15r12 Pane9SE2u0n15r24 Pane9SE2u0n15r36 Pane9SE2u0n15r48
Pane9SE2u1n19 Pane9SE2u1n19r0 Pane9SE2u1n19r12 Pane9SE2u1n19r24 Pane9SE2u2n20 Pane9SE2u2n20r0
Pane9SE2u2n20r12 Pane9SE2u3n16 Pane9SE2u4n17 Pane9SE2u5n18 Pane9SE2u5n18r0 Pane9SE2u5n18r12
Pane9SE3u0n21 Pane9SE3u0n21r0 Pane9SE3u0n21r12 Pane9SE3u3n22 Pane9SE3u4n23 Pane9SE3u5n24
Pane9SE4u0n25 Pane9SE4u0n25r0 Pane9SE4u0n25r12 Pane9SE4u0n25r24 Pane9SE4u0n25r36 Pane9SE4u0n25r48
Pane9SE4u1n29 Pane9SE4u1n29r0 Pane9SE4u1n29r12 Pane9SE4u1n29r24 Pane9SE4u1n29r36 Pane9SE4u2n30
Pane9SE4u3n26 Pane9SE4u4n27 Pane9SE4u5n28 Pane9SE4u5n28r0 Pane9SE4u5n28r12 QuarticReport
QuarticRigid RenewArm Review5 ReviewV Ring9SE0 Ring9SE1
Ring9SE2 Ring9SE3 Ring9SE4 Rows9SE0p0x3r0 Rows9SE0p0x3r12 Rows9SE0p0x3r24
Rows9SE0p0x3r37 Rows9SE0p0x5r0 Rows9SE0p0x5r11 Rows9SE0p0x5r22 Rows9SE0p0x5r33 Rows9SE0p0x5r44
Rows9SE1p0x3r0 Rows9SE1p0x4r0 Rows9SE1p0x4r21 Rows9SE1p0x5r0 Rows9SE1p1x3r0 Rows9SE1p1x4r0
Rows9SE1p1x5r0 Rows9SE1p2x3r0 Rows9SE1p2x5r0 Rows9SE2p0x3r0 Rows9SE2p0x3r16 Rows9SE2p0x3r32
Rows9SE2p0x3r48 Rows9SE2p0x4r0 Rows9SE2p0x5r0 Rows9SE2p0x5r11 Rows9SE2p0x5r22 Rows9SE2p0x5r33
Rows9SE2p0x5r44 Rows9SE2p1x3r0 Rows9SE2p1x3r16 Rows9SE2p1x4r0 Rows9SE2p1x5r0 Rows9SE2p1x5r11
Rows9SE2p1x5r22 Rows9SE2p2x3r0 Rows9SE2p2x3r16 Rows9SE2p2x5r0 Rows9SE3p0x3r0 Rows9SE3p0x4r0
Rows9SE3p0x5r0 Rows9SE4p0x3r0 Rows9SE4p0x4r0 Rows9SE4p0x4r13 Rows9SE4p0x4r26 Rows9SE4p0x4r39
Rows9SE4p0x5r0 Rows9SE4p0x5r11 Rows9SE4p0x5r22 Rows9SE4p0x5r33 Rows9SE4p0x5r44 Rows9SE4p1x3r0
Rows9SE4p1x4r0 Rows9SE4p1x4r13 Rows9SE4p1x4r26 Rows9SE4p1x4r39 Rows9SE4p1x5r0 Rows9SE4p1x5r11
Rows9SE4p1x5r22 Rows9SE4p1x5r33 Rows9SE4p2x4r0 Rows9SE4p2x5r0 SixthExclude SixthTurn
SpinEnd86 SpinHub SpinSix SpinSpectrum SpinStep98 SpursV
ThirdAreas ThirdCore ThirdCycle ThirdOrder ThirdPlace ThreeSocket
TollFloor TollWhole TripleFloor
""".split())
    tag = PART_NAMES[22]
    groups[tag].extend(["RotatingOnly"])
    owners[tag].update("""
CentralZero ClearSeats DihedralSpectrum GridAxis MirrorAxis MirrorBase
MirrorBills MirrorBudget MirrorFixed MirrorMesh MirrorMove MirrorRays
MirrorStop MirrorTint MirrorWorld PairParity PairedFloor PortQueue
RayBodies RayCheck RayNeighbour RaySeats0 RaySeats1 RaySeats2
RaySeats3 RaySeats4 RaySeats5 RayStop0 RayStop1 RayStop2
RayStop3 RayStop4 RayStop5 RayStops RayWings RotatingOnly
SixArms SixGeometry SixJoin SocketList SpinAlone TreeFixed
""".split())
    tag = PART_NAMES[23]
    groups[tag].extend(["GridSeason", "TrivialType"])
    owners[tag].update("""
AngleForm AxisExclude AxisHit AxisMotion AxisProduct AxisSwap
BandCheck BandCosts BandLedger BandMaps BothTrue BoxBase2
BoxBase3 BoxBase4 BoxBase5 BoxBase6 BoxExtra BoxJoin
BoxOrbit BoxSide3 BoxSide4 BoxTail CentreFrame ClassFrequencies
CommonMove ConnectTail ConnectorFloor DeepPair DockFixed Endpoints
EvenFour EvenLines FixedMiddle FixedToe FourOrbit GridEquivalence
GridSeason GridType HalfEdges HalfForks HalfMiddle HubAxis
HubCheck HubMarks InitialTypes KeepSource LongBare MeteredTail
MidpointFrame MiniBare4 MiniBare5 MiniBare6 MiniHalf3 MiniHalf4
MiniHalf5 MiniHalf6 MiniMirror4 MiniMirror5 MiniMirror6 MirrorFence
MirrorOrigin MirrorRemainder MotionCount NoFixedPair OneMirror PairFrame
PairLedger PairNext PairOptions PairRanks PairSpectrum PairStop
ParentAxis PointOrders PointType PreserveSeries RangeClasses RangeMoves
ReleaseOnce SameExtent SameOrbit SamePrice SameSeed10 SameSeed5
SameSeed6 SameSeed9 SameStep10 SameStep3 SameStep4 SameStep5
SameStep6 SameStep9 SignCarrier SignTypes SignatureList SignedCounts
SignedPeriod SignedSpectrum SignedTypes SmallTurns StandardMotion SteadyBill
SteadyPack TenModels ThinPair ThreeTypes TintAxis TreeHeight
TreeStairs TrivialType TurnCarrier TurnCount TwinBase2 TwinBase3
TwinBase4 TwinBase5 TwinBase6 TwinExtra2 TwinExtra3 TwinExtra4
TwinExtra5 TwinHub TwinOther TwinSide2 TwinSide5 TwinSpectrum
TypePeriod TypeSpectrum UnequalArms WheelLaw WheelWorld WidthLaw
""".split())
    tag = PART_NAMES[24]
    groups[tag].extend(["CentreCode", "CutRim", "NoNest", "SideBuffer", "CenterMenu12", "End12"])
    owners[tag].update("""
AnchorEight AreaFlow AvoidSlot Badge BookParts BookTwins
Calculate12 CenterMenu12 CentralCover CentralLeg CentreCode ChartedCover
CheckSym CompareSides CutBundle CutCore CutOrder CutProjection
CutRecover CutRim CutSpread End12 Fit3s0v0 Fit3s0v2
Fit3s0v4 Fit3s0v6 Fit3s1v0 Fit3s1v2 Fit3s1v4 Fit3s1v6
Fit3s2v0 Fit3s2v2 Fit3s2v4 Fit3s2v6 Fit3s3v0 Fit3s3v2
Fit3s3v4 Fit3s3v6 FitWindow FiveClasses FourMoves FourPosts
FourReady FourStart FullTerminal JoinFour Ledger12 MedianPatch
MedianUnique NoNest OpenCenter OrdinaryFlow Page12 Pendant
Pieces12A Pieces12B Pieces12C Pieces12D PortDegrees Post6D
Ranks12 Rates12 RawAnalysis RootFlow RootTest Roster12
RowStats SaddleFlip SeatsReady Seed12 Sheet SideBuffer
Sleeve12g0 Sleeve12g1 Sleeve12g2 Sleeve12g3 SplitSeats SpokeTable
Star12 StarAssembly StarBranch StarCatalogue StarCriterion StarFinish
StarGrid StarIsometries StarKeys StarLeaves StarMinimum StarMoments
StarMoves StarPairs StarSigns StarSound StarTrace StateWindow
SymPorts SymRoot SymTwelve Tally12 TileTurns TraceAttach
TreeIntrinsic TreeTwelve TwelveEight TwelveRows TwelveSix WideSocket
WindowArea WindowClip WindowExit WindowRoot
""".split())
    tag = PART_NAMES[25]
    groups[tag].extend(["Page12c0", "Page12c1", "Page12c2", "Page12c3", "Page12c4", "Page12c5", "Page12c6", "Page12c7"])
    owners[tag].update("""
Central12c0 Central12c0p01 Central12c0p02 Central12c0p03 Central12c1 Central12c1p01
Central12c1p02 Central12c1p12 Central12c2 Central12c2p01 Central12c2p02 Central12c2p03
Central12c2p12 Central12c4 Central12c4p01 Central12c4p02 Central12c4p03 Central12c4p04
Central12c4p12 Central12c4p13 Central12c4p14 Central12c4p23 Central12c4p24 Central12c4p34
Central12c5 Central12c5p01 Central12c5p02 Central12c5p03 Central12c5p04 Central12c5p05
Central12c5p12 Central12c5p13 Central12c5p14 Central12c5p24 Central12c6 Central12c6p01
Central12c6p02 Central12c6p03 Central12c6p04 Central12c6p05 Central12c6p12 Central12c6p13
Central12c6p15 Central12c6p23 Central12c7 Central12c7p01 CentreMoves12 Check12c0p01
Check12c0p01x0 Check12c0p01x3 Check12c0p01x6 Check12c0p02 Check12c0p02x0 Check12c0p02x3
Check12c0p02x6 Check12c0p03 Check12c0p03x0 Check12c0p03x3 Check12c0p03x6 Check12c1p01
Check12c1p01x0 Check12c1p01x3 Check12c1p01x6 Check12c1p02 Check12c1p02x0 Check12c1p02x3
Check12c1p02x6 Check12c1p12 Check12c1p12x0 Check12c1p12x3 Check12c2p01 Check12c2p01x0
Check12c2p01x3 Check12c2p01x6 Check12c2p02 Check12c2p02x0 Check12c2p02x3 Check12c2p02x6
Check12c2p03 Check12c2p03x0 Check12c2p03x3 Check12c2p03x6 Check12c2p12 Check12c2p12x0
Check12c2p12x3 Check12c2p12x6 Check12c4p01 Check12c4p01x0 Check12c4p02 Check12c4p02x0
Check12c4p03 Check12c4p03x0 Check12c4p04 Check12c4p04x0 Check12c4p12 Check12c4p12x0
Check12c4p13 Check12c4p13x0 Check12c4p14 Check12c4p14x0 Check12c4p23 Check12c4p23x0
Check12c4p23x3 Check12c4p23x6 Check12c4p24 Check12c4p24x0 Check12c4p24x3 Check12c4p24x6
Check12c4p34 Check12c4p34x0 Check12c5p01 Check12c5p01x0 Check12c5p01x3 Check12c5p02
Check12c5p02x0 Check12c5p02x3 Check12c5p03 Check12c5p03x0 Check12c5p03x3 Check12c5p04
Check12c5p04x0 Check12c5p04x3 Check12c5p05 Check12c5p05x0 Check12c5p05x3 Check12c5p12
Check12c5p12x0 Check12c5p12x3 Check12c5p13 Check12c5p13x0 Check12c5p13x3 Check12c5p14
Check12c5p14x0 Check12c5p14x3 Check12c5p24 Check12c5p24x0 Check12c5p24x3 Check12c5p24x6
Check12c6p01 Check12c6p01x0 Check12c6p01x3 Check12c6p01x6 Check12c6p02 Check12c6p02x0
Check12c6p02x3 Check12c6p02x6 Check12c6p03 Check12c6p03x0 Check12c6p03x3 Check12c6p03x6
Check12c6p04 Check12c6p04x0 Check12c6p04x3 Check12c6p04x6 Check12c6p05 Check12c6p05x0
Check12c6p05x3 Check12c6p05x6 Check12c6p12 Check12c6p12x0 Check12c6p12x3 Check12c6p13
Check12c6p13x0 Check12c6p13x3 Check12c6p15 Check12c6p15x0 Check12c6p15x3 Check12c6p23
Check12c6p23x0 Check12c6p23x3 Check12c7p01 Check12c7p01x0 Check12c7p01x3 Check12c7p01x6
Page12c0 Page12c1 Page12c2 Page12c3 Page12c4 Page12c5
Page12c6 Page12c7 Pair12c0p01 Pair12c0p02 Pair12c0p03 Pair12c1p01
Pair12c1p02 Pair12c1p12 Pair12c2p01 Pair12c2p02 Pair12c2p03 Pair12c2p12
Pair12c4p01 Pair12c4p02 Pair12c4p03 Pair12c4p04 Pair12c4p12 Pair12c4p13
Pair12c4p14 Pair12c4p23 Pair12c4p24 Pair12c4p34 Pair12c5p01 Pair12c5p02
Pair12c5p03 Pair12c5p04 Pair12c5p05 Pair12c5p12 Pair12c5p13 Pair12c5p14
Pair12c5p24 Pair12c6p01 Pair12c6p02 Pair12c6p03 Pair12c6p04 Pair12c6p05
Pair12c6p12 Pair12c6p13 Pair12c6p15 Pair12c6p23 Pair12c7p01 Rack12c0p0
Rack12c0p0x0 Rack12c0p0x12 Rack12c0p0x24 Rack12c0p0x36 Rack12c0p0x48 Rack12c0p0x60
Rack12c0p0x72 Rack12c0p0x84 Rack12c0p1 Rack12c0p1x0 Rack12c0p1x12 Rack12c0p1x24
Rack12c0p1x36 Rack12c0p1x48 Rack12c0p1x60 Rack12c0p1x72 Rack12c0p1x84 Rack12c0p2
Rack12c0p2x0 Rack12c0p2x12 Rack12c0p2x24 Rack12c0p2x36 Rack12c0p2x48 Rack12c0p2x60
Rack12c0p2x72 Rack12c0p2x84 Rack12c0p3 Rack12c0p3x0 Rack12c0p3x12 Rack12c0p3x24
Rack12c0p3x36 Rack12c0p3x48 Rack12c0p3x60 Rack12c0p3x72 Rack12c0p3x84 Rack12c1p0
Rack12c1p0x0 Rack12c1p0x12 Rack12c1p0x24 Rack12c1p0x36 Rack12c1p0x48 Rack12c1p0x60
Rack12c1p0x72 Rack12c1p0x84 Rack12c1p1 Rack12c1p1x0 Rack12c1p1x12 Rack12c1p1x24
Rack12c1p1x36 Rack12c1p2 Rack12c1p2x0 Rack12c1p2x12 Rack12c1p2x24 Rack12c1p2x36
Rack12c1p2x48 Rack12c1p2x60 Rack12c1p2x72 Rack12c1p2x84 Rack12c2p0 Rack12c2p0x0
Rack12c2p0x12 Rack12c2p0x24 Rack12c2p0x36 Rack12c2p0x48 Rack12c2p0x60 Rack12c2p0x72
Rack12c2p0x84 Rack12c2p1 Rack12c2p1x0 Rack12c2p1x12 Rack12c2p1x24 Rack12c2p1x36
Rack12c2p1x48 Rack12c2p1x60 Rack12c2p1x72 Rack12c2p1x84 Rack12c2p2 Rack12c2p2x0
Rack12c2p2x12 Rack12c2p2x24 Rack12c2p2x36 Rack12c2p2x48 Rack12c2p2x60 Rack12c2p2x72
Rack12c2p2x84 Rack12c2p3 Rack12c2p3x0 Rack12c2p3x12 Rack12c2p3x24 Rack12c2p3x36
Rack12c2p3x48 Rack12c2p3x60 Rack12c2p3x72 Rack12c2p3x84 Rack12c4p0 Rack12c4p0x0
Rack12c4p0x12 Rack12c4p1 Rack12c4p1x0 Rack12c4p1x12 Rack12c4p2 Rack12c4p2x0
Rack12c4p2x12 Rack12c4p2x24 Rack12c4p2x36 Rack12c4p2x48 Rack12c4p2x60 Rack12c4p2x72
Rack12c4p2x84 Rack12c4p3 Rack12c4p3x0 Rack12c4p3x12 Rack12c4p4 Rack12c4p4x0
Rack12c4p4x12 Rack12c4p4x24 Rack12c4p4x36 Rack12c4p4x48 Rack12c5p0 Rack12c5p0x0
Rack12c5p0x12 Rack12c5p0x24 Rack12c5p0x36 Rack12c5p0x48 Rack12c5p1 Rack12c5p1x0
Rack12c5p1x12 Rack12c5p1x24 Rack12c5p1x36 Rack12c5p1x48 Rack12c5p1x60 Rack12c5p2
Rack12c5p2x0 Rack12c5p2x12 Rack12c5p2x24 Rack12c5p2x36 Rack12c5p2x48 Rack12c5p2x60
Rack12c5p2x72 Rack12c5p2x84 Rack12c5p3 Rack12c5p3x0 Rack12c5p3x12 Rack12c5p3x24
Rack12c5p3x36 Rack12c5p3x48 Rack12c5p3x60 Rack12c5p4 Rack12c5p4x0 Rack12c5p4x12
Rack12c5p4x24 Rack12c5p4x36 Rack12c5p4x48 Rack12c5p4x60 Rack12c5p4x72 Rack12c5p4x84
Rack12c5p5 Rack12c5p5x0 Rack12c5p5x12 Rack12c5p5x24 Rack12c5p5x36 Rack12c5p5x48
Rack12c6p0 Rack12c6p0x0 Rack12c6p0x12 Rack12c6p0x24 Rack12c6p0x36 Rack12c6p0x48
Rack12c6p0x60 Rack12c6p0x72 Rack12c6p0x84 Rack12c6p1 Rack12c6p1x0 Rack12c6p1x12
Rack12c6p1x24 Rack12c6p1x36 Rack12c6p1x48 Rack12c6p2 Rack12c6p2x0 Rack12c6p2x12
Rack12c6p2x24 Rack12c6p2x36 Rack12c6p2x48 Rack12c6p3 Rack12c6p3x0 Rack12c6p3x12
Rack12c6p3x24 Rack12c6p3x36 Rack12c6p3x48 Rack12c6p4 Rack12c6p4x0 Rack12c6p4x12
Rack12c6p4x24 Rack12c6p4x36 Rack12c6p4x48 Rack12c6p4x60 Rack12c6p4x72 Rack12c6p4x84
Rack12c6p5 Rack12c6p5x0 Rack12c6p5x12 Rack12c6p5x24 Rack12c6p5x36 Rack12c6p5x48
Rack12c7p0 Rack12c7p0x0 Rack12c7p0x12 Rack12c7p0x24 Rack12c7p0x36 Rack12c7p0x48
Rack12c7p0x60 Rack12c7p0x72 Rack12c7p0x84 Rack12c7p1 Rack12c7p1x0 Rack12c7p1x12
Rack12c7p1x24 Rack12c7p1x36 Rack12c7p1x48 Rack12c7p1x60 Rack12c7p1x72 Rack12c7p1x84
Scan12c0 Scan12c1 Scan12c2 Scan12c3 Scan12c4 Scan12c5
Scan12c6 Scan12c7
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
        if tag in PART_NAMES[:17]:
            require(reached == OWN[tag], f"Wrong imports in {tag}: {reached ^ OWN[tag]}")
        else:
            require(OWN[tag] <= reached <= PAYLOAD,
                    f"Missing or circular imports in {tag}: {(OWN[tag]-reached) | (reached-PAYLOAD)}")
            prior = set.union(*(OWN[t] for t in PART_NAMES[:PART_NAMES.index(tag)]))
            require(reached - prior == OWN[tag], f"Wrong source ownership: {tag}")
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
    p.add_argument("--bundles",type=Path,help="Parent of core, part0, ..., part25")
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
            if n.startswith(("TenReview","TenRows","TenMark","NineBase","ReviewP10",
                             "Ring9","Band9","Pane9","Rows9","Map9","NineArm","Spin",
                             "SameSeed","SameStep","BoxBase","TwinBase","Mini","SignedCounts","ClassFrequencies",
                             "Rack12","Check12","Pair12","Central12","Page12c","Fit3s","StarKeys",
                             "StarMoments","Pieces12","Sleeve12","Post6D","StarMinimum")):
                return 5350
            if n.startswith("Case13x"):
                return 5600
            if n.startswith("Extend"):
                return 4000
            if n.startswith(("RimCase","LooseRim","ColdChart","PeakChart","GridRun")):
                return 3950
            if n.startswith(("Bench", "Span", "Imprint", "Reaches")):
                return 5100
            if n=="FullKeys" or n.startswith(("Keys11p","Keys9p","Keys10p")):
                return 6400
            if n.startswith(("Fee10x","Fee10y","Tray10c","Block10c","Empty10c","Cards10c","Distinct10","ForkRowY",
                             "Crown9c","Lock9x","Tray9c","Block9c","Empty9c","Cards9c","Distinct9",
                             "TrineW","TrinePair","TrineRow","Ray11x","Grid11c","Strip11c","Plate11c","FullGrid")):
                return 5000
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
