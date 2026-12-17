import Patterns.PathCassini

/-! Total mass determinants and their exact sign, for arbitrary path length. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable {relaxed : Bool} (w : Law relaxed)

theorem total_det (r : ℕ) :
    w.total (r+2)^2 - w.total (r+1)*w.total (r+3) = (-w.z)^r*w.seed := by
  induction r with
  | zero => rw [w.total_step 0, total_two, total_one, seed]; ring
  | succ r ih =>
    rw [pow_succ (-w.z) r, mul_right_comm ((-w.z)^r), ← ih,
      w.total_step (r+1), w.total_step r]
    ring

theorem total_even (h : ℕ) :
    w.total (2*h+2)^2 - w.total (2*h+1)*w.total (2*h+3) = w.z^(2*h)*w.seed := by
  rw [total_det, pow_mul, neg_sq, pow_mul]

theorem total_odd (h : ℕ) :
    w.total (2*h+3)^2 - w.total (2*h+2)*w.total (2*h+4) =
      -(w.z^(2*h+1)*w.seed) := by
  rw [w.total_det (2*h+1), pow_succ (-w.z) (2*h), pow_succ w.z (2*h), pow_mul, neg_sq, pow_mul]
  ring

theorem tile_min_even (h : ℕ) :
    w.tile (2*h+2) (h+1) = w.c*w.z^h := by
  rw [tile, w.plain_zero (2*h+1) h (by omega)]
  simp [plain,T, show h ≤ 2*h by omega, show 2*h-h=h by omega]

theorem first_mass_le_half (w : Law) (h : ℕ) :
    2*w.tile (2*h+2) (h+1) ≤ w.total (2*h+2) := by
  rw [tile_min_even]
  have hu := w.total_mono (show 2 ≤ 2*h+2 by omega)
  rw [total_two] at hu
  have hv := mul_le_of_le_one_right w.c_nn (pow_le_one₀ w.hz w.z_le (n:=h))
  linarith only [hv, hu, w.hc]

end Law
end Patterns.EdgePath
