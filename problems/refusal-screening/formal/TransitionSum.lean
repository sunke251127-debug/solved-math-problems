import TransitionShare

/-! The sum over ordered pairs is twice the sum over unordered pairs. -/
namespace Screening.Transition

open Finset

variable {ι α : Type} (I : Finset ι)

theorem sum_dispersion (y : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (y i-y j)^2) =
      2*I.card*(∑ i ∈ I, (y i)^2)-2*(∑ i ∈ I, y i)^2 := by
  have row (i : ι) : (∑ j ∈ I, (y i-y j)^2) =
      I.card*(y i)^2-2*y i*(∑ j ∈ I, y j)+(∑ j ∈ I, (y j)^2) := by
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_sum]
  simp_rw [row]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul]
  ring

theorem dispersion (y : ι → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, (y i-y j)^2) ≤ 2*I.card*(∑ i ∈ I, (y i)^2) := by
  rw [sum_dispersion]
  linarith only [sq_nonneg (∑ i ∈ I, y i)]

theorem differences (J : Finset α) (E : ι → α → ℝ) :
    (∑ i ∈ I, ∑ j ∈ I, ∑ a ∈ J, E i a*(1-E j a)) =
      ∑ a ∈ J, (∑ i ∈ I, E i a)*(I.card-∑ j ∈ I, E j a) := by
  calc
    _ = ∑ i ∈ I, ∑ a ∈ J, ∑ j ∈ I, E i a*(1-E j a) :=
      sum_congr rfl fun i _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      simp only [← mul_sum,← sum_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]

theorem shared_product (k : ι → ℝ) (a : ι → ι → ℝ)
    (ha : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ a i j ∧ a i j ≤ k j) :
    (∑ i ∈ I, ∑ j ∈ I, a i j*a j i) ≤ I.card*∑ i ∈ I, k i^2 := by
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((k i)^2+(k j)^2)/2 := by
      refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      have e := ha i hi j hj
      have f := ha j hj i hi
      have u := mul_le_mul e.2 f.2 f.1 (e.1.trans e.2)
      linarith only [u,sq_nonneg (k i-k j)]
    _ = _ := by
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
      ring

end Screening.Transition
