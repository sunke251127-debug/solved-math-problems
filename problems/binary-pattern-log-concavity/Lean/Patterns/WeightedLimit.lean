import Patterns.WeightedCutoff
import Patterns.CutoffLimit

/-! Asymptotic sharpness for the weighted binomial kernel, independently
of the finite inequalities in the computer-assisted argument. -/

open Filter Topology
noncomputable section
namespace Patterns.Weighted

variable {Z : ℝ} (m : Model Z)

/-- Binomial coefficient with the upper index guarded before natural subtraction. -/
def shifted (n s a : ℕ) : ℝ :=
  if a ≤ n then ((n-a).choose s : ℝ) else 0

/-- Apply the polynomial W_r to the shifted binomial coefficient.
The parameter a includes the possible one-unit boundary shift. -/
def row (p s n : ℕ) : ℕ → ℕ → ℝ
  | 0, a => shifted n s a
  | 1, a => (∑ i ∈ Finset.range p, shifted n s (a+i+1)) +
      m.boundary * shifted n s a
  | j+2, a => (∑ i ∈ Finset.range p, row p s n (j+1) (a+i+1)) +
      m.z * row p s n j (a+p)

private theorem shift_lim (s a : ℕ) :
    Tendsto (fun n : ℕ => shifted n s a / (n : ℝ)^s)
      atTop (𝓝 (1 / (s.factorial : ℝ))) := by
  apply (shifted_choose_leading a s).congr'
  filter_upwards [eventually_ge_atTop a] with n h
  rw [shifted, if_pos h]

private theorem combine (p s a : ℕ) (b x y : ℝ)
    (f g : ℕ → ℕ → ℝ)
    (hf : ∀ l, Tendsto (fun n => f n l / (n : ℝ)^s) atTop (𝓝 (x / (s.factorial : ℝ))))
    (hg : Tendsto (fun n => g n a / (n : ℝ)^s) atTop (𝓝 (y / (s.factorial : ℝ)))) :
    Tendsto (fun n => ((∑ i ∈ Finset.range p, f n (a+i+1)) + b * g n a) / (n : ℝ)^s)
      atTop (𝓝 (((p : ℝ)*x+b*y) / (s.factorial : ℝ))) := by
  have ht := (tendsto_finset_sum (Finset.range p) fun i _ => hf (a+i+1)).add
    (hg.const_mul b)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at ht
  rw [show ((p : ℝ)*x+b*y) / (s.factorial : ℝ) =
        p*(x/(s.factorial : ℝ)) + b*(y/(s.factorial : ℝ)) by ring]
  apply ht.congr'
  filter_upwards with n
  simp only [div_eq_mul_inv, add_mul, Finset.sum_mul, mul_assoc]

/-- At fixed degree, even the boundary-shifted kernel has leading term C_r/s!. -/
theorem row_leading (p : ℕ) (hp : m.p = p) (s r a : ℕ) :
    Tendsto (fun n => row m p s n r a / (n : ℝ)^s)
      atTop (𝓝 (mass m r / (s.factorial : ℝ))) := by
  induction r using Nat.strong_induction_on generalizing a with
  | h r ih =>
    match r with
    | 0 => simpa only [row, mass] using shift_lim s a
    | 1 =>
      have ht := combine p s a m.boundary 1 1 (fun n => shifted n s)
        (fun n => shifted n s) (shift_lim s) (shift_lim s a)
      simpa only [row, mass, hp, mul_one] using ht
    | j+2 =>
      have ht := combine p s a m.z (mass m (j+1)) (mass m j)
        (fun n => row m p s n (j+1)) (fun n _ => row m p s n j (a+p))
        (ih (j+1) (by omega)) (ih j (by omega) (a+p))
      simpa only [row, mass, hp] using ht

/-- The shifted diagonal of the weighted kernel used in each orientation. -/
def entry (p a n k : ℕ) : ℝ := row m p (k+m.degreeShift) n (k+m.rowShift) a

theorem entry_leading (p : ℕ) (hp : m.p = p) (a k : ℕ) :
    Tendsto (fun n => entry m p a n k / (n : ℝ)^(k+m.degreeShift))
      atTop (𝓝 (mass m (k+m.rowShift) / ((k+m.degreeShift).factorial : ℝ))) :=
  row_leading m p hp _ _ _

/-- c=0 gives the degree scaling. With c=degreeShift, the multiplier is k+1. -/
def gap (p a : ℕ) (c : ℝ) (n k : ℕ) : ℝ :=
  scale c k * ((((k+m.degreeShift : ℕ) : ℝ)+1) *
    (1 - entry m p a n (k-1) * entry m p a n (k+1) / entry m p a n k^2))

theorem gap_value (a b c t u : ℝ) (hb : b ≠ 0)
    (ht : 0 < t) (hu : 0 < u) :
    (t+1)*(1 - (a/u)*(c/((t+1)*(t*u))) / (b/(t*u))^2) =
      1+t*(b^2-a*c)/b^2 := by
  field_simp [hb, ht.ne', hu.ne', show t+1 ≠ 0 by positivity]
  ring

/-- The column formula is the limit of actual weighted binomial sums. -/
theorem gap_tendsto (p : ℕ) (hp : m.p = p) (a : ℕ) (c : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n => gap m p a c n k) atTop (𝓝 (column m c k)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
  let q := j+m.degreeShift
  let t := ((q+1 : ℕ) : ℝ)
  let u := (q.factorial : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : 0 < u := by dsimp [u]; exact_mod_cast Nat.factorial_pos q
  have hb := (mass_pos m (j+1+m.rowShift)).ne'
  have h₀ := entry_leading m p hp a j
  have h₁ := entry_leading m p hp a (j+1)
  have h₂ := entry_leading m p hp a (j+2)
  have hq : j+1+m.degreeShift = q+1 := by dsimp [q]; omega
  have hq' : j+2+m.degreeShift = q+2 := by dsimp [q]; omega
  have hf₁ : ((q+1).factorial : ℝ) = t*u := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hf₂ : ((q+2).factorial : ℝ) = (t+1)*(t*u) := by
    rw [Nat.factorial_succ, Nat.cast_mul, hf₁, Nat.cast_add (q+1), Nat.cast_one]
  rw [hq, hf₁] at h₁
  rw [hq', hf₂] at h₂
  have hdiv := (h₀.mul h₂).div (h₁.pow 2)
    (pow_ne_zero 2 (div_ne_zero hb (mul_ne_zero ht.ne' hu.ne')))
  have hlim := (((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).const_mul (t+1)).const_mul
    (scale c (j+1))
  rw [gap_value _ _ _ _ _ hb ht hu] at hlim
  have hc : ((j+1 : ℕ) : ℝ) + m.degreeShift = t := by
    rw [← Nat.cast_add, hq]
  rw [column, gamma, hc, det_eq m _ hk, Nat.add_one_sub_one]
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hx : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [gap, Nat.add_one_sub_one, hq]
  change scale c (j+1) * ((t+1) * (1 - ((entry m p a n j / (n : ℝ)^q) *
      (entry m p a n (j+2) / (n : ℝ)^(q+2)) / (entry m p a n (j+1) / (n : ℝ)^(q+1))^2))) = _
  rw [normalized_ratio _ _ _ _ q hx]

/-- At least one of the first two columns approaches the cutoff. -/
theorem cutoff_tendsto (p : ℕ) (hp : m.p = p) (a : ℕ) (c : ℝ) (K : ℕ) (hK : 1 ≤ K) :
    ∃ k, (k = K ∨ k = K+1) ∧
      Tendsto (fun n => gap m p a c n k) atTop (𝓝 (cutoff m c K)) := by
  unfold cutoff
  rcases le_total (column m c K) (column m c (K+1)) with h | h
  · rw [min_eq_left h]
    exact ⟨K, Or.inl rfl, gap_tendsto m p hp a c K hK⟩
  · rw [min_eq_right h]
    exact ⟨K+1, Or.inr rfl, gap_tendsto m p hp a c (K+1) (by omega)⟩

/-- Any larger bound fails at arbitrarily large lengths on positive support. -/
theorem larger_fails (p : ℕ) (hp : m.p = p) (a : ℕ) (c : ℝ) (K : ℕ) (hK : 1 ≤ K)
    (x : ℝ) (hx : cutoff m c K < x) (N : ℕ) :
    ∃ n k, N ≤ n ∧ K ≤ k ∧ 0 < entry m p a n k ∧ gap m p a c n k < x := by
  obtain ⟨k, hk, h⟩ := cutoff_tendsto m p hp a c K hK
  have hv : 0 < mass m (k+m.rowShift) / ((k+m.degreeShift).factorial : ℝ) := by
    apply div_pos (mass_pos m _)
    exact_mod_cast Nat.factorial_pos _
  have he := (entry_leading m p hp a k).eventually_const_lt hv
  obtain ⟨n, hn, hn', hgap⟩ :=
    ((eventually_ge_atTop (max N 1)).and (he.and (h.eventually_lt_const hx))).exists
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact ⟨n, k, by omega, by omega, (div_pos_iff_of_pos_right (pow_pos hpos _)).mp hn', hgap⟩

end Patterns.Weighted
