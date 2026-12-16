import Patterns.RunZone
import Patterns.RunDrift

/-! The signed error of a ratio consists of a nonnegative remainder
and two centered expectations. Sign control of the first covariance
saves a factor in the length condition. -/

noncomputable section
namespace Patterns.Weighted.RunProcess

variable (w : RunProcess)

def err (b : ℝ) (j s : ℕ) :=
  w.E j (fun x d => rem b s x d)

def cov (b : ℝ) (j s : ℕ) :=
  w.E j (fun x _ => ((x:ℝ)-w.total j)*W b s x) +
  (s+1) * w.E j (fun x d => ((d:ℝ)-w.inc j)*W b s x)

theorem ratio_identity (b : ℝ) (j s : ℕ) :
    w.Y b (j+1) (s+1) = w.Y b j s * (1-w.drift j s*b) - b*w.cov b j s +
      w.err b j s := by
  unfold Y err cov
  rw [w.before_next, mul_comm _ (1-_), ← w.E_mul, ← w.E_mul,
    ← w.E_add, ← w.E_mul, ← w.E_sub, ← w.E_add]
  apply w.E_congr
  intro x d _ _
  unfold rem drift
  push_cast
  ring

variable {w : RunProcess} {b : ℝ} {j s : ℕ}

theorem Zone.err_bounds (c : w.Zone b j s) :
    0 ≤ w.err b j s ∧
    w.err b j s ≤ w.Y b j s * (s*(s+1)*w.p*(w.p+1)*b^2) := by
  have hr (x d : ℕ) (hx : x ≤ j*w.p) (hd : d ≤ w.p) :=
    rem_bounds s c.pos.le (Nat.cast_nonneg (α:=ℝ) x) (Nat.cast_nonneg (α:=ℝ) d)
      (c.half (by exact_mod_cast hx)) (c.full (by exact_mod_cast hx) (by exact_mod_cast hd))
  constructor
  · conv_lhs => rw [← w.E_const j 0]
    exact w.E_mono j fun _ _ hx hd => (hr _ _ hx hd).1
  · unfold Y
    rw [mul_comm, ← w.E_mul]
    apply w.E_mono
    intro x d hx hd
    have hh := (W_bounds s c.pos.le (Nat.cast_nonneg (α:=ℝ) x)
      (c.cap (by exact_mod_cast hx))).1.1
    have hu : (d:ℝ)*(d+1) ≤ (w.p:ℝ)*(w.p+1) := by
      have ht : (d:ℝ) ≤ w.p := by exact_mod_cast hd
      gcongr
    refine (hr x d hx hd).2.trans ?_
    have h := mul_le_mul_of_nonneg_left hu
      (show 0 ≤ W b s x*s*(s+1)*b^2 by positivity)
    linarith only [h]

theorem Zone.cov_bounds (c : w.Zone b j s) :
    -(7/16*s*(s+1)*w.p^2*b) ≤ w.cov b j s ∧
    w.cov b j s ≤ 1/16*s*(s+1)*w.p^2*b := by
  have hl := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s) c.pos.le
  have hx := w.cov_total j hl _ c.order
  have hd := abs_le.mp (w.cov_before j hl _ c.lip)
  have hp : 0 ≤ (s:ℝ)+1 := by positivity
  have hj : (j:ℝ) ≤ (s:ℝ)+1 := by exact_mod_cast c.index
  have hu := mul_le_mul_of_nonneg_right hj (mul_nonneg hl (sq_nonneg (w.p:ℝ)))
  unfold cov
  constructor
  · linarith only [hx.1, mul_le_mul_of_nonneg_left hd.1 hp,hu]
  · linarith only [hx.2, mul_le_mul_of_nonneg_left hd.2 hp]

theorem Zone.ratios (c : w.Zone b j s) :
    1-w.drift j s*b - s*(s+1)*(w.p:ℝ)^2*b^2/8 ≤ w.Y b (j+1) (s+1) / w.Y b j s ∧
    w.Y b (j+1) (s+1) / w.Y b j s ≤
      1-w.drift j s*b + s*(s+1)*(7*(w.p:ℝ)^2/8+w.p*(w.p+1))*b^2 := by
  have h := c.lower
  have hp : 0 < w.Y b j s := by linarith
  have hh := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (s:ℝ)*(s+1)*(w.p:ℝ)^2*b^2 by positivity)
  rw [le_div_iff₀ hp, div_le_iff₀ hp, w.ratio_identity]
  constructor
  · linarith only [hh,c.err_bounds.1,mul_le_mul_of_nonneg_left c.cov_bounds.2 c.pos.le]
  · linarith only [hh,c.err_bounds.2,mul_le_mul_of_nonneg_left c.cov_bounds.1 c.pos.le]

theorem Zone.strict (c : w.Zone b (j+1) (s+1)) (hs : s ≤ j+1) :
    w.Y b j s * w.Y b (j+2) (s+2) < w.Y b (j+1) (s+1)^2 := by
  have h := c.size
  push_cast at h
  have hb := c.pos
  have hp := w.p_pos
  have ha := mul_le_mul_of_nonneg_right h
    (show 0 ≤ b*((w.p:ℝ)+1/2) by positivity)
  have hu := mul_le_mul_of_nonneg_right
    (show (s:ℝ)*(s+1) ≤ (s+1:ℝ)*(s+1+1) by nlinarith [Nat.cast_nonneg (α:=ℝ) s])
    (show 0 ≤ (w.p:ℝ)^2*b^2 by positivity)
  have lo := c.prev.ratios.1
  have hi := c.ratios.2
  push_cast at hi
  have lt : w.Y b (j+2) (s+2) / w.Y b (j+1) (s+1) <
      w.Y b (j+1) (s+1) / w.Y b j s := by
    linarith only [ha,hu,lo,hi,hb,mul_le_mul_of_nonneg_right (w.drift_gain j s hs) hb.le]
  rw [div_lt_div_iff₀ (by linarith [c.lower]) (by linarith [c.prev.lower])] at lt
  rwa [mul_comm, sq]

end Patterns.Weighted.RunProcess
