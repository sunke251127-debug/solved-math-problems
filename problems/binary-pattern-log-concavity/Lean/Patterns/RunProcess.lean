import Patterns.WeightedLimit

/-! One probability law for every consecutive pair of weighted columns.
The state is (total before the draw, last increment). A reflected draw
completes a pair of increments of deterministic total p. -/

noncomputable section

namespace Patterns.Weighted

structure RunProcess where
  m : Model
  p : ℕ
  eqp : m.p = p
  hp : 2 ≤ p
  hb : m.boundary ≤ 1

namespace RunProcess
variable (w : RunProcess)

theorem p_bound : (2 : ℝ) ≤ w.p := by exact_mod_cast w.hp

theorem p_pos : (0 : ℝ) < w.p := by linarith [w.p_bound]

def q (j : ℕ) : ℝ := w.m.z * mass w.m j / mass w.m (j+2)

theorem q_nonneg (j : ℕ) : 0 ≤ w.q j :=
  div_nonneg (mul_nonneg w.m.hz (mass_pos w.m j).le) (mass_pos w.m _).le

theorem q_mass (j : ℕ) :
    w.q j * mass w.m (j+2) = w.m.z * mass w.m j :=
  div_mul_cancel₀ _ (mass_pos _ _).ne'

theorem refresh_mass (j : ℕ) :
    (1-w.q j) * mass w.m (j+2) = w.p * mass w.m (j+1) := by
  rw [sub_mul, w.q_mass, one_mul, mass, w.eqp]
  ring

private theorem mass_growth (j : ℕ) : w.p * mass w.m j ≤ mass w.m (j+1) := by
  cases j with
  | zero => simp only [mass, w.eqp, mul_one]; exact le_add_of_nonneg_right w.m.hb
  | succ j =>
    rw [mass, w.eqp]
    exact le_add_of_nonneg_right (mul_nonneg w.m.hz (mass_pos _ _).le)

theorem q_le (j : ℕ) : w.q j ≤ 1/5 := by
  refine (div_le_iff₀ (mass_pos _ _)).mpr ?_
  have h1 : (4 : ℝ) ≤ (w.p : ℝ)^2 := by nlinarith [w.p_bound]
  have h2 := mul_le_mul_of_nonneg_right h1 (mass_pos w.m j).le
  have h3 := mul_le_mul_of_nonneg_left (w.mass_growth j) w.p_pos.le
  have h4 := mul_le_of_le_one_left (mass_pos w.m j).le w.m.hz'
  rw [show mass w.m (j+2) = w.m.p * mass w.m (j+1) + w.m.z * mass w.m j by rw [mass], w.eqp]
  linarith only [h2, h3, h4]

def avg (f : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.range w.p, f (i+1)) / w.p

def E : ℕ → (ℕ → ℕ → ℝ) → ℝ
  | 0, f => ((∑ i ∈ Finset.range w.p, f 0 (i+1)) +
      w.m.boundary * f 0 0) / (w.p + w.m.boundary)
  | j+1, f => E j (fun x d =>
      (1-w.q j) * w.avg (f (x+d)) + w.q j * f (x+d) (w.p-d))

theorem E_const (j : ℕ) (a : ℝ) : w.E j (fun _ _ => a) = a := by
  induction j with
  | zero =>
    rw [E, div_eq_iff (add_pos_of_pos_of_nonneg w.p_pos w.m.hb).ne']
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  | succ j ih =>
    rw [E]
    have eq : (1-w.q j)*w.avg (fun _ => a) + w.q j*a = a := by
      simp only [avg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_div_cancel_left₀ _ w.p_pos.ne']
      ring
    simpa only [eq] using ih

theorem E_add (j : ℕ) (f g : ℕ → ℕ → ℝ) :
    w.E j (fun x d => f x d + g x d) = w.E j f + w.E j g := by
  induction j generalizing f g with
  | zero =>
    simp only [E, Finset.sum_add_distrib, mul_add]
    ring
  | succ j ih =>
    rw [E, E, E, ← ih]
    apply congrArg (w.E j)
    funext x d
    simp only [avg, Finset.sum_add_distrib, add_div, mul_add]
    ring

theorem E_mul (j : ℕ) (a : ℝ) (f : ℕ → ℕ → ℝ) :
    w.E j (fun x d => a*f x d) = a*w.E j f := by
  induction j generalizing f with
  | zero =>
    simp only [E, ← Finset.mul_sum]
    ring
  | succ j ih =>
    rw [E, E, ← ih]
    apply congrArg (w.E j)
    funext x d
    simp only [avg, ← Finset.mul_sum]
    ring

theorem E_sub (j : ℕ) (f g : ℕ → ℕ → ℝ) :
    w.E j (fun x d => f x d - g x d) = w.E j f - w.E j g := by
  have h := w.E_add j f (fun x d => (-1)*g x d)
  rw [w.E_mul] at h
  simpa only [neg_mul, one_mul, sub_eq_add_neg] using h

theorem E_mono (j : ℕ) {f g : ℕ → ℕ → ℝ}
    (h : ∀ x d, x ≤ j*w.p → d ≤ w.p → f x d ≤ g x d) :
    w.E j f ≤ w.E j g := by
  induction j generalizing f g with
  | zero =>
    rw [E, E]
    apply div_le_div_of_nonneg_right _ (add_pos_of_pos_of_nonneg w.p_pos w.m.hb).le
    refine add_le_add (Finset.sum_le_sum ?_) (mul_le_mul_of_nonneg_left
      (h _ _ (by omega) (by omega)) w.m.hb)
    intro i hi
    exact h _ _ (by omega) (Finset.mem_range.mp hi)
  | succ j ih =>
    rw [E, E]
    apply ih
    intro x d hx hd
    have hx' : x+d ≤ (j+1)*w.p := by rw [Nat.succ_mul]; omega
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith [w.q_le j]))
      (mul_le_mul_of_nonneg_left (h _ _ hx' (by omega)) (w.q_nonneg j))
    apply div_le_div_of_nonneg_right _ w.p_pos.le
    exact Finset.sum_le_sum fun i hi => h _ _ hx' (Finset.mem_range.mp hi)

theorem E_congr (j : ℕ) {f g : ℕ → ℕ → ℝ}
    (h : ∀ x d, x ≤ j*w.p → d ≤ w.p → f x d = g x d) :
    w.E j f = w.E j g :=
  le_antisymm (w.E_mono j fun x d a b => (h x d a b).le)
    (w.E_mono j fun x d a b => (h x d a b).ge)

theorem before_next (j : ℕ) (f : ℕ → ℝ) :
    w.E (j+1) (fun x _ => f x) = w.E j (fun x d => f (x+d)) := by
  rw [E]
  apply w.E_congr
  intro x d _ _
  simp only [avg, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ w.p_pos.ne']
  ring

end RunProcess
end Patterns.Weighted
