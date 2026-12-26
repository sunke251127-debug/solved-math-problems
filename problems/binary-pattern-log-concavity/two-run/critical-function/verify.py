"""Run local certificates in fresh interpreters. Python 3.11+, g++ for interval grids; python-flint for the full continued-fraction scan and the large slope fields."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from os import environ, replace as atomic_replace
from subprocess import run, STDOUT
from sys import executable
from time import monotonic

ROOT = Path(__file__).resolve().parent
SUITES = {
    "endpoint": "range95 smooth95 direct4 boxes95 regular finite large large95 tails tails95 words",
    "third": "range131 charts131 smooth131 direct131 boxes131 large131 tails131",
    "fourth": "range354 charts354 gap354 large354 order354 direct354 p4order p4pack p4direct tails354 literal354",
    "flat": "flat flat_cutoff flat_limit flat_switch roots67",
    "axis": "all_pair all_short all_six check_axis",
    "last": "last_space last_unique last_compare last_three",
    "sixth": "params435 range435 charts435 large435 order435 direct435",
    "seventh": "params841 range841 charts841 large841 seed841 order841 direct841",
    "leading": "critical100 lattice100 certify_high continuum",
    "envelope": "density_limit corner corner_samples edge_contacts edge_switch edge_box edge_band edge_modular envelope_tails",
    "middle": "spline_shift discrete_low check_discrete_grid",
    "lattice": "discrete_small discrete_tails check_discrete_high",
    "switch": "edge_exact edge_right edge_early central_rem",
    "column": "column_contact column_round column_value column_bounds column_small column_tails",
    "column-grid": "check_column_grid check_column_high",
    "medium": "medium_small medium_low medium_tails check_medium_high medium_local medium_right edge_early",
    "window": "window_upper check_window_tail",
    "window-analytic": "window_gauss window_bounds window_grid_bounds window_low window_short window_coverage",
    "window-high": "check_window_high check_window_bridge",
    "window-grid": "check_window_grid",
    "window-direct": "check_window_direct check_window_wide check_window_shoulder check_window_short check_window_peak",
    "window-large": "check_window_middle check_window_top",
    "frontier": "frontier_bounds frontier_tails check_frontier_far check_frontier_grid check_frontier_local frontier_exact frontier_analytic check_frontier_saddle",
    "effective": "discrete_small effective_bounds effective_tails check_effective_far check_effective_grid effective_analytic check_effective_saddle effective_probes check_effective_local check_cutoff_value",
    "two-window": "two_audit two_audit_prior two_bounds two_witness check_two_local check_two_band "
                  "check_two_entry_local check_two_entry_band check_two_value two_limit two_modular",
    "two-finite": "two_structure two_derivative two_derivative_middle two_short "
                  "two_structure_integral two_structure_negative",
    "two-axis": "mid_finite mid_finite_low mid_finite_tail long_lattice short_finite "
                "two_structure_lattice two_structure_lattice_negative two_structure_tail",
    "two-bridge": "mid_finite_small mid_finite_pair_low mid_finite_tail_low short_scale "
                  "long_scale axis_bridge two_structure_09_bounds two_structure_09",
    "two-scale": "axis_scale uniform_ceiling two_structure_10_bounds two_structure_10",
    "two-ceiling": "uniform_ceiling compact_bound uniform_high high_small",
    "two-small": "two_search_check two_search_flat two_search_ulc two_search_score "
                 "two_search_transport two_search_growth two_search_third two_search_inner two_search_band two_search_tip_check two_inventory",
    "two-small-edge": "two_search_five two_search_six two_search_tip",
    "two-tip": "axis_tip two_tip_poly two_tip_body two_tip_edge",
    "two-middle": "mid_finite_low_t mid_finite_moment mid_finite_34 two_structure_11_bounds "
                  "two_structure_11 two_structure_11_low two_fixed_87 two_fixed_high axis_low",
    "two-curve": "two_saddle_round two_saddle_limits two_saddle two_focus",
    "two-four": "two_four_check two_four_edge two_four_limits two_four",
    "two-cone": "two_cone_limits two_support two_cone",
    "two-belt": "two_belt_weight two_belt two_wide",
    "two-outer": "two_outer_limits two_outer",
    "two-inner": "two_inner_limits two_inner",
    "two-double": "two_double",
    "two-tilt": "two_tilt",
    "two-shallow": "two_shallow",
    "two-rows": "two_rows",
    "two-orthant": "two_orthant",
    "two-small-grid": "two_search two_search_more two_search_seven two_search_bridge "
                      "two_search_mid two_search_low two_search_fill",
    "two-cross": "two_derivative_cross mid_finite_cross mid_finite_tail_cross",
    "two-grid": "check_two_grid check_two_tail check_two_entry_grid",
    "single": "single_low check_single_high check_single_local single_witness single_order check_single_value",
    "single-grid": "check_single_grid",
    "recovery": "recovery_bounds recovery_low check_recovery_far check_recovery_band check_recovery_high",
    "recovery-grid": "check_recovery_grid check_recovery_finite",
    "return": "return_series return_model return_audit return_split",
    "phase": "phase_rows phase_steps",
    "layers": "check_layers layer_law irrational116",
    "slope": "slope_rank slope_ddf slope_degree",
    "departure": "onset_local next_plateau next_right plateau_order motion_constants motion_box motion_wide",
    "rounding": "edge_extension tie_jets tie_examples rounding_medium rounding_charts floor_cover floor100 rounding116",
    "unique": "tie_runge tie_convergents",
    "degree": "zeta_degree zeta_branch zeta_recurrence",
    "function": "check_zeta_value zeta_shape curvature_jets",
    "medium-grid": "check_medium_grid",
    "sharp": "check_grid check_envelope_high",
    "critical": "critical scales switch2 smallsecond monotone second switch34 eliminate nontie separation onset",
}
ACCEL = {"range131", "direct131", "range354", "gap354", "direct354", "p4direct", "range435", "direct435", "range841", "direct841"}
PARALLEL = ACCEL | {"window_upper", "check_window_tail", "check_column_grid", "check_column_high", "check_medium_grid", "check_medium_high", "check_discrete_grid", "check_discrete_high", "smooth131", "order354", "p4order", "nontie", "order435", "order841"}

FORKED = set(SUITES["two-small-grid"].split()) | {"two_orthant"}
EDGE = set(SUITES["two-small-edge"].split()) | {"two_tip_poly", "two_support"}
REQUIRE_FLINT = FORKED | EDGE | set(SUITES["slope"].split()) | {"tie_convergents", *SUITES["two-cross"].split()}
PARALLEL |= {"two_structure_integral", "two_structure_negative",
             "two_structure_lattice", "two_structure_lattice_negative"}
PARALLEL |= {"recovery_low","check_recovery_band","check_recovery_high","check_recovery_grid","check_recovery_finite"}
PARALLEL |= {"check_two_local", "check_two_band", "check_two_entry_band", "check_two_value",
             *SUITES["two-grid"].split()}
PARALLEL |= {"check_single_grid","check_single_high","check_single_local","check_single_value"}
PARALLEL |= {"check_cutoff_value","check_effective_far","check_effective_grid","check_effective_local","check_effective_saddle"}
PARALLEL |= {"slope_degree","check_frontier_far","check_frontier_grid","check_frontier_local","frontier_exact","check_frontier_saddle"}
PARALLEL |= {name for suite in ("window-high", "window-grid", "window-direct", "window-large")
             for name in SUITES[suite].split()}

def check(name):
    script = ROOT / (name + ".py")
    dest = ROOT / "verification" / (name + ".txt")
    now = monotonic()
    print("RUN", name, flush=True)
    flags = ["-E", "-S"]
    env = None
    if name in (ACCEL | REQUIRE_FLINT) and args.flint_dir is not None:
        env = dict(environ, PYTHONPATH=str(args.flint_dir.resolve()))
        env.pop("PYTHONOPTIMIZE", None)
        flags = ["-S"]
    elif name in REQUIRE_FLINT or (name in ACCEL and args.flint):
        flags = ["-E"]
    command = [executable, "-B", *flags, "-X", "utf8", str(script)]
    if name in PARALLEL:
        command.append(str(args.processes))
    if name in FORKED:
        command.extend(["--jobs",str(min(3,args.processes))])
    if name in (FORKED | EDGE) and args.flint_dir is not None:
        command.extend(["--flint-dir", str(args.flint_dir.resolve())])
    if name in {"two_structure_09", "two_structure_10", "two_tip_body", "two_tip_edge",
                "two_structure_11", "two_structure_11_low", "two_fixed_87", "two_fixed_high", "two_saddle", "two_focus", "two_rows", "two_shallow", "two_inner", "two_outer", "two_belt", "two_wide", "two_cone", "two_four"}:
        command.append(str(min(4, args.processes)))
    if name == "mid_finite_tail_cross":
        command.append("--arb")
    temp = dest.with_suffix(".running")
    with temp.open("w", encoding="utf-8") as log:
        res = run(command, cwd=ROOT, env=env, stdout=log, stderr=STDOUT)
    atomic_replace(temp, dest.with_suffix(".failed") if res.returncode else dest)
    print("PASS" if not res.returncode else "FAIL", name, round(monotonic()-now, 1), "s", flush=True)
    return res.returncode

if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--processes", type=int, default=1, help="per-script worker count for large certificates")
    accel = p.add_mutually_exclusive_group()
    accel.add_argument("--flint", action="store_true", help="enable site packages for the long integer-polynomial scripts")
    accel.add_argument("--flint-dir", type=Path, help="enable a specific directory containing python-flint")
    p.add_argument("suites", nargs="*", help=", ".join(SUITES))
    args = p.parse_args()
    if min(args.jobs, args.processes)<1:
        p.error("worker counts must be positive")
    if args.flint_dir is not None and not (args.flint_dir / "flint").is_dir():
        p.error("Expected a flint package inside --flint-dir")
    (ROOT / "verification").mkdir(exist_ok=True)
    names = []
    for suite in args.suites or list(SUITES):
        if suite not in SUITES:
            p.error("Unknown suite "+suite)
        names.extend(SUITES[suite].split())
    names = list(dict.fromkeys(names))
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        failed = [name for name, code in zip(names, workers.map(check, names)) if code]
    if failed:
        raise SystemExit("Failed: " + ", ".join(failed))
    print("ALL PASS", len(names))
