import Patterns.RunMean

/-! A centered one-step estimate replaces the martingale expansion.
A fresh draw has zero conditional covariance with the old total. The
remaining contribution is multiplied by a reflection probability ≤ 1/5. -/

noncomputable section
namespace Patterns.Weighted.RunProcess
variable (w : RunProcess)

theorem E_abs_le (j : ℕ) {f g : ℕ → ℕ → ℝ}
    (h : ∀ x d, x ≤ j*w.p → d ≤ w.p → |f x d| ≤ g x d) :
    |w.E j f| ≤ w.E j g := by
  rw [abs_le]
  constructor
  · have hh := w.E_mono j (f := fun x d => (-1)*g x d) (g := f)
      (fun x d a b => by simpa using (abs_le.mp (h x d a b)).1)
    rw [w.E_mul, neg_one_mul] at hh
    exact hh
  · exact w.E_mono j fun x d a b => (abs_le.mp (h x d a b)).2

theorem inc_range (j : ℕ) : 0 ≤ w.inc j ∧ w.inc j ≤ w.p := by
  have h := w.loss_range j
  unfold loss at h
  constructor <;> linarith [h.1, h.2.1, w.p_bound]

theorem total_range (j : ℕ) : 0 ≤ w.total j ∧ w.total j ≤ j*(w.p : ℝ) := by
  unfold total
  constructor
  · rw [← w.E_const j 0]
    exact w.E_mono j fun x _ _ _ => Nat.cast_nonneg x
  · rw [← w.E_const j (↑j*↑w.p)]
    exact w.E_mono j fun _ _ h _ => by exact_mod_cast h

def varD (j : ℕ) : ℝ := w.E j fun _ d => ((d:ℝ)-w.inc j)^2

def varX (j : ℕ) : ℝ := w.E j fun x _ => ((x:ℝ)-w.total j)^2

theorem varD_bound (j : ℕ) : w.varD j ≤ (w.p:ℝ)^2/4 := by
  have h := w.E_mono j (f := fun _ d => ((d:ℝ)-w.inc j)^2)
    (g := fun _ d => (w.p-2*w.inc j)*(d:ℝ) + w.inc j^2) (by
      intro x d _ hd
      have hd' : (d:ℝ) ≤ w.p := by exact_mod_cast hd
      nlinarith only [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α:=ℝ) d)])
  rw [w.E_add, w.E_mul, w.E_const] at h
  change w.varD j ≤ (w.p-2*w.inc j)*w.inc j + w.inc j^2 at h
  linarith only [h, sq_nonneg ((w.p:ℝ)/2-w.inc j)]

/-- A two-sided Lipschitz bound on the range of a partial sum. -/
def slope (j : ℕ) (L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ x → x ≤ j*(w.p:ℝ) → 0 ≤ y → y ≤ j*(w.p:ℝ) →
    |f x - f y| ≤ L * |x-y|

theorem center_zero (f : ℕ → ℝ) :
    w.E 0 (fun x d => ((d:ℝ)-w.inc 0)*f x) = 0 := by
  have h := w.E_congr 0 (f := fun x d => ((d:ℝ)-w.inc 0)*f x)
    (g := fun _ d => f 0 * ((d:ℝ)-w.inc 0)) (by
      intro x d hx _
      rw [show x=0 by omega]
      exact mul_comm _ _)
  rw [h, w.E_mul, w.E_sub, w.E_const]
  change f 0 * (w.inc 0 - w.inc 0) = 0
  ring

private theorem diff_est (j : ℕ) {L : ℝ} {f : ℝ → ℝ}
    (hf : w.slope (j+1) L f) :
    |w.E j (fun x d => ((d:ℝ)-w.inc j) * (f ((x:ℝ)+d)-f ((x:ℝ)+w.inc j)))| ≤
    L * w.varD j := by
  unfold varD
  rw [← w.E_mul]
  apply w.E_abs_le
  intro x d hx hd
  have hx' : (x:ℝ) ≤ j*(w.p:ℝ) := by exact_mod_cast hx
  have hd' : (d:ℝ) ≤ w.p := by exact_mod_cast hd
  have h1 := w.inc_range j
  have h := hf ((x:ℝ)+d) (x+w.inc j) (by positivity)
    (by rw [Nat.cast_succ]; linarith) (by linarith [h1.1, Nat.cast_nonneg (α:=ℝ) x])
    (by rw [Nat.cast_succ]; linarith [h1.2])
  rw [add_sub_add_left_eq_sub] at h
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (by
    rw [← mul_assoc, mul_comm _ L, mul_assoc, ← sq, sq_abs])

theorem cov_after (j : ℕ) {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hf : w.slope (j+1) L f) :
    |w.E j (fun x d => ((d:ℝ)-w.inc j) * f ((x:ℝ)+d))| ≤ 5*L*w.p^2/16 := by
  induction j generalizing f with
  | zero =>
    have ht := w.diff_est 0 hf
    simp_rw [mul_sub] at ht
    rw [w.E_sub, w.center_zero (fun x => f ((x:ℝ)+w.inc 0)), sub_zero] at ht
    linarith only [ht, mul_le_mul_of_nonneg_left (w.varD_bound 0) hL,
      mul_nonneg hL (sq_nonneg (w.p:ℝ))]
  | succ j ih =>
    have ht := w.diff_est (j+1) hf
    simp_rw [mul_sub] at ht
    rw [w.E_sub, w.center_cond j (fun x => f ((x:ℝ)+w.inc (j+1)))] at ht
    simp only [Nat.cast_add] at ht
    have hf' : w.slope (j+1) L (fun x => f (x+w.inc (j+1))) := by
      intro x y hx hx' hy hy'
      have h := w.inc_range (j+1)
      have hh := hf (x+w.inc (j+1)) (y+w.inc (j+1)) (by linarith [h.1])
        (by rw [Nat.cast_succ]; linarith [h.2]) (by linarith [h.1])
        (by rw [Nat.cast_succ]; linarith [h.2])
      rwa [add_sub_add_right_eq_sub] at hh
    have hq := mul_le_mul (w.q_le j) (ih _ hf') (abs_nonneg _) (by norm_num)
    have hab (a b : ℝ) : |a| ≤ |a - -w.q j * b| + w.q j * |b| := by
      have hu := abs_add_le (a - -w.q j * b) (-w.q j * b)
      rwa [sub_add_cancel, abs_mul, abs_neg, abs_of_nonneg (w.q_nonneg j)] at hu
    refine (hab _ (w.E j (fun x d => ((d:ℝ)-w.inc j)*f ((x:ℝ)+d+w.inc (j+1))))).trans ?_
    linarith only [ht, hq, mul_le_mul_of_nonneg_left (w.varD_bound (j+1)) hL]

theorem cov_before (j : ℕ) {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hf : w.slope j L f) :
    |w.E j (fun x d => ((d:ℝ)-w.inc j)*f x)| ≤ L*w.p^2/16 := by
  cases j with
  | zero =>
    rw [w.center_zero (fun x => f x), abs_zero]
    positivity
  | succ j =>
    rw [w.center_cond j (fun x => f x), abs_mul, abs_neg, abs_of_nonneg (w.q_nonneg j)]
    simp only [Nat.cast_add]
    exact (mul_le_mul (w.q_le j) (w.cov_after j hL f hf) (abs_nonneg _) (by norm_num)).trans
      (by apply le_of_eq; ring)

theorem varX_bound (j : ℕ) : w.varX j ≤ 3*j*(w.p:ℝ)^2/8 := by
  induction j with
  | zero =>
    simp [varX,w.total_zero,E]
  | succ j ih =>
    have h : w.slope j 1 (fun x => x-w.total j) := by
      intro x y _ _ _ _
      simp only [one_mul, sub_sub_sub_cancel_right, le_refl]
    have ht := w.cov_before j zero_le_one _ h
    have eq : w.varX (j+1) = w.varX j + w.varD j +
        2*w.E j (fun x d => ((d:ℝ)-w.inc j)*((x:ℝ)-w.total j)) := by
      unfold varX varD
      rw [w.before_next, w.total_next, ← w.E_mul, ← w.E_add, ← w.E_add]
      apply w.E_congr
      intro x d _ _
      push_cast
      ring
    rw [eq, Nat.cast_succ]
    linarith only [ih, w.varD_bound j, (abs_le.mp ht).2]

theorem cov_total (j : ℕ) {L : ℝ} (hL : 0 ≤ L) (f : ℝ → ℝ)
    (hf : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ j*(w.p:ℝ) →
      0 ≤ f x - f y ∧ f x - f y ≤ L*(y-x)) :
    -(3*j*(w.p:ℝ)^2*L/8) ≤ w.E j (fun x _ => ((x:ℝ)-w.total j)*f x) ∧
    w.E j (fun x _ => ((x:ℝ)-w.total j)*f x) ≤ 0 := by
  have h := w.total_range j
  have point (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ j*(w.p:ℝ)) :
      -L*(x-w.total j)^2 ≤ (x-w.total j)*(f x-f (w.total j)) ∧
      (x-w.total j)*(f x-f (w.total j)) ≤ 0 := by
    rcases le_total (w.total j) x with he|he
    · obtain ⟨ha,hb⟩ := hf _ _ h.1 he hx'
      constructor <;> linarith only [mul_nonneg (sub_nonneg.mpr he) ha,
        mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he)]
    · obtain ⟨ha,hb⟩ := hf _ _ hx he h.2
      constructor <;> linarith only [mul_nonneg (sub_nonneg.mpr he) ha,
        mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr he)]
  have eq : w.E j (fun x _ => ((x:ℝ)-w.total j)*f x) =
      w.E j (fun x _ => ((x:ℝ)-w.total j)*(f x-f (w.total j))) := by
    have hh : w.E j (fun x _ => ((x:ℝ)-w.total j)*f (w.total j)) = 0 := by
      simp_rw [mul_comm _ (f (w.total j))]
      rw [w.E_mul, w.E_sub, w.E_const]
      change f (w.total j) * (w.total j - w.total j) = 0
      ring
    simp_rw [mul_sub]
    rw [w.E_sub, hh, sub_zero]
  rw [eq]
  constructor
  · have hv := mul_le_mul_of_nonneg_left (w.varX_bound j) hL
    refine le_trans (b := -L*w.varX j) (by linarith only [hv]) ?_
    unfold varX
    rw [← w.E_mul]
    exact w.E_mono j fun x _ hx _ => (point x (Nat.cast_nonneg _) (by exact_mod_cast hx)).1
  · conv_rhs => rw [← w.E_const j 0]
    exact w.E_mono j fun x _ hx _ => (point x (Nat.cast_nonneg _) (by exact_mod_cast hx)).2

end Patterns.Weighted.RunProcess
