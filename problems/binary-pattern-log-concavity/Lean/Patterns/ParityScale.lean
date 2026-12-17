import Patterns.ParityCutoff

/-! One-sided compactification. Dividing out the leading factor of n
keeps the limit positive even if the first length stays bounded. -/

noncomputable section
namespace Patterns.Parity
open Finset Conv Length Relative Filter Topology

variable {l : Filter ℕ} {n m : ℕ → ℕ} {x : ℝ}

private theorem coarse {N M : ℕ} (hn : 1 ≤ N) (hm : 1 ≤ M) (u : Bool) (k : ℕ) :
    oneWord u N k/((N:ℝ)^u.toNat*(M:ℝ)^(2*k)) ≤ ((N:ℝ)/M)^(2*k) := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hq : 0 < (M:ℝ) := by exact_mod_cast hm
  have hc := Nat.descFactorial_le_pow N (deg u k)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hc
  have hd : N.choose (deg u k) ≤ N^(deg u k) :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)).trans hc
  rw [oneWord,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : (N.choose (deg u k):ℝ) ≤ (N:ℝ)^(2*k)*N^u.toNat := by
    rw [← pow_add]; exact_mod_cast hd
  linarith only [mul_le_mul_of_nonneg_right he (pow_nonneg hq.le (2*k))]

theorem one_compact (u : Bool) (k : ℕ) (hn : ∀ᶠ i in l, 1 ≤ n i)
    (hm : Tendsto m l atTop) (hx : 0 ≤ x)
    (hr : Tendsto (fun i => (n i:ℝ)/m i) l (𝓝 x)) :
    Tendsto (fun i => oneWord u (n i) k/((n i:ℝ)^u.toNat*(m i:ℝ)^(2*k)))
      l (𝓝 (mass u k*x^(2*k))) := by
  rcases hx.eq_or_lt with rfl|hp
  · cases k with
    | zero =>
      apply tendsto_const_nhds.congr'
      filter_upwards [hn] with i hi
      have hv : 0 < (n i:ℝ) := by exact_mod_cast hi
      cases u <;> simp [oneWord,mass,deg,hv.ne']
    | succ k =>
      rw [zero_pow (by omega),mul_zero]
      have hu := hr.pow (2*(k+1))
      rw [zero_pow (by omega)] at hu
      refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ hu
      · unfold oneWord; positivity
      filter_upwards [hn,hm.eventually_ge_atTop 1] with i hi hj using coarse hi hj u _
  have ht : Tendsto n l atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    apply (hr.pos_mul_atTop hp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hm)).congr'
    filter_upwards [hm.eventually_ge_atTop 1] with i hi
    exact div_mul_cancel₀ _ (by exact_mod_cast (by omega : m i ≠ 0))
  apply (((one_limit u k).comp ht).mul (hr.pow (2*k))).congr'
  filter_upwards [hn,hm.eventually_ge_atTop 1] with i hi hj
  have ha : 0 < (n i:ℝ) := by exact_mod_cast hi
  have hb : 0 < (m i:ℝ) := by exact_mod_cast hj
  simp only [Function.comp_apply,div_pow,deg,pow_add]
  field_simp

theorem two_compact (u v : Bool) (k : ℕ) (hn : ∀ᶠ i in l, 1 ≤ n i)
    (hm : Tendsto m l atTop) (hx : 0 ≤ x)
    (hr : Tendsto (fun i => (n i:ℝ)/m i) l (𝓝 x)) :
    Tendsto (fun i => twoWords u v (n i) (m i) k/((n i:ℝ)^u.toNat*(m i:ℝ)^(deg v k)))
      l (𝓝 (poly (mass u) (mass v) (x^2) k)) := by
  have he (f : ℕ → ℝ) (z : ℝ) :
      (∑ i ∈ range (k+1), f i) / z = ∑ i ∈ range (k+1), f i / z := by
    simp only [div_eq_mul_inv,sum_mul]
  simp only [twoWords,poly,convolve,he]
  refine tendsto_finset_sum _ fun j hj => ?_
  have ha := mem_range.mp hj
  have he : deg v k=2*j+deg v (k-j) := by unfold deg; omega
  have hh := (one_compact u j hn hm hx hr).mul ((one_limit v (k-j)).comp hm)
  simpa only [Function.comp_apply,he,pow_add,pow_mul,div_mul_div_comm,mul_assoc] using hh

end Patterns.Parity
