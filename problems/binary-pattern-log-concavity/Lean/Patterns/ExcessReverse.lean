import Patterns.ExcessProfile

/-!
# Reversing the profile when x tends to infinity

Reversing a row of excess m moves its highest term to zero.
In the boundary case the maximal degree is one larger. The
reversal of the front term therefore carries a square of 1/x.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology Hermite Finset

variable {k r s : ℕ → ℕ} {x : ℕ → ℝ}

def reverse (q y : ℝ) (r s m : ℕ) :=
  ∑ j ∈ singles m, atom q r s m j * y^(m-j)

theorem reverse_eq {z : ℝ} (hz : 0 < z) (q : ℝ) (r s m : ℕ) :
    normal q z r s m / z^m = reverse q z⁻¹ r s m := by
  rw [normal,div_eq_mul_inv,sum_mul,reverse]
  apply sum_congr rfl
  intro j hj
  have hj' := (singles_iff.mp hj).1
  rw [mul_assoc,inv_pow]
  congr 1
  have hw : z^m = z^j*z^(m-j) := by rw [← pow_add,Nat.add_sub_of_le hj']
  rw [hw]
  field_simp

theorem reverse_at_zero (m : ℕ) :
    (∑ j ∈ singles m, unitMass j * unitMass ((m-j)/2) * (0:ℝ)^(m-j)) = unitMass m := by
  rw [sum_eq_single_of_mem m (singles_iff.mpr ⟨le_rfl,by omega⟩)]
  · simp [unitMass]
  intro j hj hn
  have he := (singles_iff.mp hj).1
  rw [zero_pow (by omega : m-j ≠ 0),mul_zero]

theorem high_normal (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop atTop) (m : ℕ) :
    Tendsto (fun i => normal (k i:ℝ)⁻¹ (x i) (r i) (s i) m / x i^m)
      atTop (𝓝 (unitMass m)) := by
  have hz : Tendsto (fun i => (x i)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hx
  rw [← reverse_at_zero m]
  apply (tendsto_finset_sum (singles m) fun j _ =>
    (atom_limit hk hr hs m j).mul (hz.pow (m-j))).congr'
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hi
  exact (reverse_eq hi _ _ _ _).symm

theorem high_front (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop atTop) (m : ℕ) :
    Tendsto (fun i => front (k i:ℝ)⁻¹ (x i) (r i) (s i) m / x i^(m+1)) atTop (𝓝 0) := by
  cases m with
  | zero =>
    have h : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    apply h.congr'
    filter_upwards with i
    simp [front]
  | succ m =>
    have hl := high_normal hk hr hs hx m
    have hz : Tendsto (fun i => (x i)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using (tendsto_const_nhds (x:=(1:ℝ))).div_atTop hx
    have hu := hl.mul (hz.pow 2)
    rw [zero_pow (by decide),mul_zero] at hu
    apply hu.congr'
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with i hi
    simp only [front,if_neg (Nat.succ_ne_zero m),Nat.succ_sub_one,
      show m.succ+1=m+2 by omega,pow_add]
    field_simp

end Patterns.Weighted.Excess
