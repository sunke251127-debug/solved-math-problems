import Patterns.RunZone

/-! The walk has exactly the weighted tiling marginals. This identifies
the normalized falling products with the original binomial kernel. -/

noncomputable section
namespace Patterns.Weighted.RunProcess
variable (w : RunProcess)

private theorem E_sum (j p : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    w.E j (fun x d => ∑ i ∈ Finset.range p, f x d i) =
      ∑ i ∈ Finset.range p, w.E j (fun x d => f x d i) := by
  induction p with
  | zero => simp [w.E_const]
  | succ p ih =>
    simp only [Finset.sum_range_succ, w.E_add, ih]

def J (j : ℕ) (f : ℕ → ℝ) := w.E j fun x _ => f x

theorem J_zero (f : ℕ → ℝ) : w.J 0 f = f 0 := by
  unfold J
  rw [← w.E_const 0 (f 0)]
  exact w.E_congr 0 fun x _ hx _ => congrArg f (show x=0 by omega)

theorem J_one (f : ℕ → ℝ) :
    mass w.m 1 * w.J 1 f =
      (∑ i ∈ Finset.range w.p, f (i+1)) + w.m.boundary * f 0 := by
  have h : (w.p:ℝ)+w.m.boundary ≠ 0 :=
    (add_pos_of_pos_of_nonneg w.p_pos w.m.hb).ne'
  unfold J
  rw [mass, w.eqp, w.before_next 0, E]
  simp only [Nat.zero_add, mul_div_cancel₀ _ h]

theorem J_next (j : ℕ) (f : ℕ → ℝ) :
    mass w.m (j+2) * w.J (j+2) f =
      (∑ i ∈ Finset.range w.p, mass w.m (j+1) *
        w.J (j+1) (fun x => f (x+i+1))) + w.m.z * (mass w.m j * w.J j (fun x => f (x+w.p))) := by
  unfold J
  rw [w.before_next (j+1), E, w.E_add, w.E_mul, w.E_mul]
  have left : w.E j (fun x d => w.avg (fun i => f (x+d+i))) =
      (∑ i ∈ Finset.range w.p, w.E j (fun x d => f (x+d+i+1))) / w.p := by
    simp only [avg, Nat.add_assoc, div_eq_inv_mul, w.E_mul, w.E_sum]
  have right : w.E j (fun x d => f (x+d+(w.p-d))) = w.E j (fun x _ => f (x+w.p)) :=
    w.E_congr _ fun x d _ hd => congrArg f (by omega)
  rw [left, right, mul_add, ← mul_assoc, mul_comm _ (1-_), w.refresh_mass,
    ← mul_assoc _ (w.q j), mul_comm _ (w.q j), w.q_mass]
  simp_rw [w.before_next j]
  rw [← Finset.mul_sum]
  have hp := w.p_pos.ne'
  field_simp

theorem marginal (n s j a : ℕ) :
    row w.m w.p s n j a = mass w.m j * w.J j (fun x => shifted n s (a+x)) := by
  induction j using Nat.strong_induction_on generalizing a with
  | h j ih =>
    match j with
    | 0 => simp only [w.J_zero, row, mass, Nat.add_zero, one_mul]
    | 1 =>
      rw [row, w.J_one]
      simp only [Nat.add_assoc, Nat.add_zero]
    | j+2 =>
      rw [row, w.J_next]
      simp only [ih (j+1) (by omega), ih j (by omega)]
      have h (i x : ℕ) : a+i+1+x = a+(x+i+1) := by omega
      have h' (x : ℕ) : a+w.p+x = a+(x+w.p) := by omega
      simp only [h, h']

private theorem product_desc (n s x : ℕ) (hn : 0 < n) (h : x+s ≤ n) :
    W (n:ℝ)⁻¹ s x = ((n-x).descFactorial s : ℝ) * (n:ℝ)⁻¹^s := by
  induction s with
  | zero => simp [W]
  | succ s ih =>
    rw [W, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
      Nat.cast_sub (show s ≤ n-x by omega), Nat.cast_sub (show x ≤ n by omega), pow_succ]
    have hp : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
    ring

theorem normalized (n j s : ℕ) (hn : 0 < n) (hs : j*w.p+s ≤ n) :
    w.Y (n:ℝ)⁻¹ j s = (s.factorial:ℝ) * (n:ℝ)⁻¹^s *
      (row w.m w.p s n j 0 / mass w.m j) := by
  rw [w.marginal, mul_div_cancel_left₀ _ (mass_pos w.m _).ne']
  unfold Y J
  rw [← w.E_mul]
  apply w.E_congr
  intro x d hx _
  dsimp only
  rw [product_desc n s x hn (by omega), Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, Nat.zero_add, shifted, if_pos (by omega)]
  ring

end Patterns.Weighted.RunProcess
