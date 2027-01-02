"""Rebuild the integer certificates and test the multi-pattern extensions."""

from pathlib import Path
import subprocess
import sys


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        raise SystemExit("Use Python 3.10 or newer.")
    folder = Path(__file__).resolve().parent
    for script in ("check_index.py", "critical-function/check_quick.py",
                   "critical-function/check_alternation.py", "critical-function/check_third_score.py",
                   "../verify_matchings.py",
                   "verify_transition.py", "exact_transition.py", "verify_kernel.py",
                   "verify_weighted_transition.py", "verify_families.py", "verify_weighted_three.py",
                   "verify_switches.py", "verify_switch_finite.py",
                   "verify_row_profile.py", "verify_row_degree.py",
                   "verify_fibonacci_rows.py", "verify_fibonacci_rounding.py",
                   "verify_fibonacci_edge.py", "verify_fibonacci_bulk.py",
                   "verify_length_shape.py", "verify_length_examples.py",
                   "verify_length_cumulants.py", "verify_length_center.py",
                   "verify_long_walk.py",
                   "verify_first.py", "verify_window.py", "verify_open_length.py",
                   "verify_compositions.py", "verify_avoidance.py", "verify_tilts.py",
                   "verify_bessel.py", "verify_parity.py", "verify_four.py", "verify_dimer.py",
                   "verify_strip.py", "verify_wide.py", "verify_density.py", "verify_hermite.py",
                   "verify_activity.py", "verify_envelope_shape.py", "verify_envelope_series.py",
                   "verify_envelope.py", "verify_envelope_minimum.py", "check_score_band.py", "verify_envelope_steps.py",
                   "verify_envelope_low.py", "verify_envelope_endpoint.py",
                   "verify_envelope_endpoint_words.py", "verify_eventual.py",
                   "verify_global_activity.py", "verify_small_sign.py", "verify_fixed_rate.py",
                   "verify_many_roots.py",
                   "verify_run_equivalence.py", "verify_fixed_column.py", "verify_edge.py",
                   "verify_bulk.py", "verify_convolution.py", "verify_local_convolution.py",
                   "verify_prior_art.py", "verify_review.py",
                   "verify_sums.py", "verify_sum_expansion.py",
                   "verify_sum_budget.py", "verify_budget_series.py", "verify_budget_iv.py",
                   "verify_sum_even.py", "verify_sum_fixed.py",
                   "triple/edges.py", "triple/bulk.py", "triple/refined.py",
                   "triple/columns.py", "triple/check_counts.py", "triple/phase.py",
                   "triple/weighted_cap.py", "triple/cap_degree.py", "triple/cap_checks.py",
                   "triple/chains.py", "triple/chain_low.py", "triple/chain_edges.py",
                   "triple/chain_bulk.py", "triple/chain_checks.py",
                   "triple/chain_wide_edges.py", "triple/chain_wide_bulk.py",
                   "triple/chain_wide_checks.py"):
        print(f"\n== {script} ==", flush=True)
        subprocess.run([sys.executable, "-B", "-E", "-S", str(folder / script)],
                       cwd=folder, check=True)
    print("\nAll transition, weighted-kernel and multi-pattern checks passed.")
