import Patterns.RunMean

/-! Control of the first-order separation, uniform in the weight
and in the length of the extra pattern. -/

noncomputable section
namespace Patterns.Weighted.RunProcess
variable (w : RunProcess)

private theorem q_rec (j : ℕ) :
    (w.p : ℝ)^2*w.q (j+1) = w.m.z * (1-w.q j) * (1-w.q (j+1)) := by
  apply mul_right_cancel₀ (mass_pos w.m (j+3)).ne'
  rw [mul_assoc, w.q_mass (j+1), mul_assoc, w.refresh_mass (j+1)]
  have h := w.refresh_mass j
  linear_combination -w.m.z * (w.p:ℝ) * h

private theorem q_contract (j : ℕ) :
    4*|w.q (j+2)-w.q (j+1)| ≤ |w.q (j+1)-w.q j| := by
  let z := w.m.z * (1-w.q (j+1))
  have hz : 0 ≤ z := mul_nonneg w.m.hz (by linarith [w.q_le (j+1)])
  have hz1 : z ≤ 1 :=
    (mul_le_of_le_one_right w.m.hz (by linarith [w.q_nonneg (j+1)])).trans w.m.hz'
  have h4 : 4 ≤ (w.p : ℝ)^2 + z := by nlinarith [w.p_bound]
  have h : ((w.p : ℝ)^2+z)*(w.q (j+2)-w.q (j+1)) = z*(w.q j-w.q (j+1)) := by
    unfold z
    linear_combination w.q_rec (j+1) - w.q_rec j
  have he := congrArg abs h
  rw [abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg (by linarith : 0 ≤ (w.p:ℝ)^2+z),
    abs_sub_comm (w.q j)] at he
  exact (mul_le_mul_of_nonneg_right h4 (abs_nonneg _)).trans
    (he.le.trans (mul_le_of_le_one_left (abs_nonneg _) hz1))

private theorem q_diff (j : ℕ) :
    ((j:ℝ)+3) * |w.q (j+2) - w.q (j+1)| ≤ 1/4 := by
  induction j with
  | zero =>
    have ha : |w.q 1 - w.q 0| ≤ 1/5 := by
      rw [abs_le]
      constructor <;> linarith [w.q_nonneg 0, w.q_nonneg 1, w.q_le 0, w.q_le 1]
    push_cast
    linarith only [ha,w.q_contract 0]
  | succ j ih =>
    push_cast
    have h := w.q_contract (j+1)
    have hh := mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ (j:ℝ)+3)
    have hz := mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
      (abs_nonneg (w.q (j+3)-w.q (j+2)))
    linarith only [hh, ih, hz, abs_nonneg (w.q (j+3)-w.q (j+2))]

private theorem loss_small (j : ℕ) :
    |w.loss (j+2) - w.loss (j+1)| ≤
    |w.q (j+1)-w.q j| + (1/5)*|w.loss (j+1)-w.loss j| := by
  have h : w.loss (j+2) - w.loss (j+1) =
      (w.q (j+1)-w.q j)*(1-w.loss (j+1)) + w.q j*(w.loss j-w.loss (j+1)) := by
    linear_combination w.loss_next (j+1) - w.loss_next j
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by linarith [(w.loss_range (j+1)).2.1] :
        0 ≤ 1-w.loss (j+1))]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [(w.loss_range (j+1)).1])
  · rw [abs_mul, abs_of_nonneg (w.q_nonneg j), abs_sub_comm (w.loss j)]
    exact mul_le_mul_of_nonneg_right (w.q_le j) (abs_nonneg _)

theorem loss_diff (j : ℕ) :
    ((j:ℝ)+1) * |w.loss (j+1)-w.loss j| ≤ 1/2 := by
  induction j with
  | zero =>
    norm_num
    rw [abs_le]
    obtain ⟨h0,h1,_⟩ := w.loss_range 0
    obtain ⟨h2,h3,_⟩ := w.loss_range 1
    constructor <;> linarith
  | succ j ih =>
    cases j with
    | zero =>
      have h : |w.loss 2-w.loss 1| ≤ 1/5 := by
        rw [abs_le]
        constructor <;> linarith [(w.loss_range 2).1, (w.loss_range 1).1,
          (w.loss_range 2).2.2 (by decide), (w.loss_range 1).2.2 (by decide)]
      push_cast
      linarith only [h]
    | succ i =>
      push_cast at ih ⊢
      have hm := mul_le_mul_of_nonneg_left (w.loss_small (i+1))
        (by positivity : (0:ℝ) ≤ (i:ℝ)+3)
      have hn := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i)
        (abs_nonneg (w.loss (i+2)-w.loss (i+1)))
      linarith only [hm, w.q_diff i, ih, hn, abs_nonneg (w.loss (i+2)-w.loss (i+1))]

def drift (j s : ℕ) : ℝ := w.total j + (s+1)*w.inc j + s

theorem drift_gain (j s : ℕ) (hs : s ≤ j+1) :
    (w.p:ℝ)+1 ≤ w.drift (j+1) (s+1) - w.drift j s := by
  have h : (s:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hs
  have h1 := (mul_le_mul_of_nonneg_right h (abs_nonneg _)).trans (w.loss_diff j)
  have h2 := mul_le_mul_of_nonneg_left (le_abs_self (w.loss (j+1)-w.loss j))
    (Nat.cast_nonneg (α:=ℝ) s)
  have h3 := (w.loss_range (j+1)).2.2 (by omega)
  unfold drift
  rw [total_next, Nat.cast_succ]
  have h4 := h2.trans h1
  unfold loss at h3 h4
  linarith only [h3,h4]

end Patterns.Weighted.RunProcess
