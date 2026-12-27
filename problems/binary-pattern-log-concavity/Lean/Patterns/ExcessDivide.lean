import Patterns.ExcessProfile

/-!
# Dividing out a forced zero

For odd excess every surviving monomial is divisible by x.
After division only the term with one single step contributes
in the limit x → 0. This permits x to vanish arbitrarily fast
relative to the reciprocal score.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Filter Topology Hermite Finset

variable {k r s : ℕ → ℕ} {x : ℕ → ℝ}

def stripped (q x : ℝ) (r s m : ℕ) :=
  ∑ j ∈ singles m, atom q r s m j * x^(j-1)

theorem strip (q : ℝ) {y : ℝ} (hy : y ≠ 0) (R S d : ℕ) :
    normal q y R S (2*d+1) / y = stripped q y R S (2*d+1) := by
  rw [normal,div_eq_mul_inv,sum_mul,stripped]
  refine sum_congr rfl ?_
  intro j hj
  obtain ⟨_,he⟩ := singles_iff.mp hj
  have hj' : 1 ≤ j := by omega
  rw [mul_assoc,← div_eq_mul_inv]
  congr 1
  rw [div_eq_iff hy,← pow_succ,show j-1+1=j by omega]

theorem unique_term (d : ℕ) :
    (∑ j ∈ singles (2*d+1), unitMass j * unitMass ((2*d+1-j)/2) * (0:ℝ)^(j-1)) =
      unitMass d := by
  rw [sum_eq_single_of_mem 1 (singles_iff.mpr ⟨by omega,by omega⟩)]
  · rw [show (2*d+1-1)/2=d by omega]
    simp [unitMass]
  intro j hj ht
  have he := (singles_iff.mp hj).2
  rw [zero_pow (by omega : j-1 ≠ 0),mul_zero]

theorem strip_limit (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop (𝓝 0)) (hp : ∀ i, 0 < x i) (d : ℕ) :
    Tendsto (fun i => normal (k i:ℝ)⁻¹ (x i) (r i) (s i) (2*d+1) / x i)
      atTop (𝓝 (unitMass d)) := by
  rw [← unique_term d]
  apply (tendsto_finset_sum (singles (2*d+1)) fun j _ =>
    (atom_limit hk hr hs (2*d+1) j).mul (hx.pow (j-1))).congr'
  filter_upwards with i
  exact (strip _ (hp i).ne' _ _ _).symm

theorem even_origin (d : ℕ) : value false 0 (2*d) = unitMass d := by
  change (E (2*d)).eval 0 = 1/(d.factorial:ℝ)
  rw [HermiteRate.origin,Hermite.coeff_zero,half_even]

theorem middle_limit (hk : Tendsto k atTop atTop) (hr : Near k r) (hs : Near k s)
    (hx : Tendsto x atTop (𝓝 0)) (hp : ∀ i, 0 < x i) (e : Bool) (d : ℕ) :
    Tendsto (fun i => profile e (k i:ℝ)⁻¹ (x i) (r i) (s i) (HermiteRate.index e d) / x i)
      atTop (𝓝 (HermiteRate.linear e d)) := by
  have hh := strip_limit hk hr hs hx hp (d+1)
  rw [show 2*(d+1)+1=2*d+3 by omega] at hh
  cases e
  · exact hh
  have ht := normal_limit hk (hr.sub 1) hs hx (2*(d+2))
  rw [even_origin,show 2*(d+2)=2*d+4 by omega] at ht
  apply (hh.add ((tendsto_const_nhds (x:=(2:ℝ))).mul ht)).congr'
  filter_upwards with i
  simp only [profile,HermiteRate.index,if_true,front,if_neg (by omega : 2*d+4 ≠ 0),
    show 2*d+4-1=2*d+3 by omega]
  have hi := hp i
  field_simp

end Patterns.Weighted.Excess
