import Patterns.TwoRunWeights
import Patterns.CutoffLimit

open Filter Topology

namespace Patterns.TwoRun

/-- Every exponent contributes one reciprocal factorial in the limit.
The guard in the coefficient formula becomes true at a fixed shift. -/
private theorem list_leading (w : List ℕ) (k : ℕ) :
    Tendsto (fun n : ℕ =>
      (((w.map (fun i => if i < n then (n-1-i).choose k else 0)).sum : ℕ) : ℝ) /
        (n : ℝ)^k)
      atTop (𝓝 ((w.length : ℝ) / (k.factorial : ℝ))) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hlen : ((i :: w).length : ℝ) / (k.factorial : ℝ) =
        1 / (k.factorial : ℝ) + (w.length : ℝ) / (k.factorial : ℝ) := by
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_div, add_comm]
    rw [hlen]
    apply ((shifted_choose_leading (1+i) k).add ih).congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    simp only [List.map_cons, List.sum_cons, if_pos hn, Nat.cast_add, add_div, Nat.sub_sub]

/-- Leading coefficient of a fixed column in the two-run model. -/
theorem coeff_leading (p k : ℕ) :
    Tendsto (fun n : ℕ => (coeff p n k : ℝ) / (n : ℝ)^k)
      atTop (𝓝 ((C p k : ℝ) / (k.factorial : ℝ))) := by
  rw [← weights_length p k]
  exact list_leading (weights p k) k

/-- The scaled log-concavity gap of the two-run coefficients. -/
noncomputable def gap (p n k : ℕ) : ℝ :=
  ((k : ℝ)+1) * (1 - (coeff p n (k-1) : ℝ) * (coeff p n (k+1) : ℝ) /
    (coeff p n k : ℝ)^2)

private theorem gap_value (a b c t u v : ℝ) (hb : b ≠ 0)
    (ht : 0 < t) (hu : 0 < u) (hCassini : b^2-a*c=v) :
    (t+1)*(1 - (a/u)*(c/((t+1)*(t*u))) / (b/(t*u))^2) = 1+v*t/b^2 := by
  rw [← hCassini]
  field_simp [hb, ht.ne', hu.ne', show t+1 ≠ 0 by positivity]
  ring

/-- For every positive column, the limit of the gap has the sign and
magnitude prescribed by the generalized Cassini identity. -/
theorem gap_tendsto (p k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => gap p n k) atTop (𝓝 (column p k)) := by
  obtain ⟨q, rfl⟩ : ∃ q, k=q+1 := ⟨k-1, by omega⟩
  let a : ℝ := C p q
  let b : ℝ := C p (q+1)
  let c : ℝ := C p (q+2)
  let t : ℝ := (q : ℝ)+1
  let u : ℝ := q.factorial
  have hb : b ≠ 0 := by
    dsimp [b]
    exact_mod_cast (C_pos p (q+1)).ne'
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : 0 < u := by dsimp [u]; exact_mod_cast Nat.factorial_pos q
  have h₀ := coeff_leading p q
  have h₁ := coeff_leading p (q+1)
  have h₂ := coeff_leading p (q+2)
  have hfac₁ : ((q+1).factorial : ℝ) = t*u := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hfac₂ : ((q+2).factorial : ℝ) = (t+1)*(t*u) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hfac₁]; push_cast; rfl
  rw [hfac₁] at h₁
  rw [hfac₂] at h₂
  change Tendsto _ _ (𝓝 (a/u)) at h₀
  change Tendsto _ _ (𝓝 (b/(t*u))) at h₁
  change Tendsto _ _ (𝓝 (c/((t+1)*(t*u)))) at h₂
  have hdiv := (h₀.mul h₂).div (h₁.pow 2) (pow_ne_zero 2 (div_ne_zero hb (mul_ne_zero ht.ne' hu.ne')))
  have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul (t+1)
  rw [gap_value a b c t u _ hb ht hu (C_cassini p q)] at hlim
  simp only [gap, column, Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one]
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  change (t+1)*(1-(((coeff p n q : ℝ)/(n : ℝ)^q) *
      ((coeff p n (q+2) : ℝ)/(n : ℝ)^(q+2)) /
      ((coeff p n (q+1) : ℝ)/(n : ℝ)^(q+1))^2)) = _
  rw [normalized_ratio _ _ _ _ _ hx]

end Patterns.TwoRun
