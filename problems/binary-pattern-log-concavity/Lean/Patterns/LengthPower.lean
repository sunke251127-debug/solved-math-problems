import Patterns.LengthMass

/-! Finite lower bound in the number of parts. The undivided form
also applies at zero coefficients and outside the support. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

namespace Factors
variable {m f : Coeffs} {s : ℕ}

theorem surplus (hf : Factors m f s) (hm : Kernel m) {n : ℕ}
    (hn : 0 < (m ⊛ f) n) : s < n := by
  obtain ⟨i,j,he,hi,hj⟩ := (convolve_pos_iff hm.nn hf.reg.nn).mp hn
  have := hm.start hi
  have := hf.start j hj
  omega

theorem average (hf : Factors m f s) (hm : Kernel m) (n : ℕ) :
    (m ⊛ m ⊛ f) n * reserve s f n ≤
      (m ⊛ f) n * (m ⊛ reserve s f) n := by
  change (∑ i ∈ range (n+1), m i * (m ⊛ f) (n-i)) * _ ≤
    _ * (∑ i ∈ range (n+1), m i * reserve s f (n-i))
  rw [sum_mul,mul_sum]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_left (hf.order (n-i) n (by omega)) (hm.nn i)]

private theorem remaining (m f : Coeffs) (n s : ℕ) :
    (m ⊛ reserve s f) n = ((n:ℝ)-s)*(m ⊛ f) n - (moment m ⊛ f) n := by
  simp only [convolve,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro i hi
  unfold reserve moment
  rw [Nat.cast_sub (by have := mem_range.mp hi; omega : i ≤ n)]
  ring

theorem cross_bound (hf : Factors m f s) (hm : Kernel m) (n : ℕ) :
    ((s:ℝ)+1)*(n-s)*f n*(m ⊛ m ⊛ f) n ≤ (s:ℝ)*(n-s-1)*(m ⊛ f) n^2 := by
  have h₁ := hf.average hm n
  rw [remaining,reserve] at h₁
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (s:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left (hf.inserted_mean n) ((hm.product hf.reg).nn n)]

theorem power_bound (hf : Factors m f s) (hm : Kernel m)
    (n : ℕ) (hn : 0 < (m ⊛ f) n) :
    (n:ℝ)/((n:ℝ)-s) ≤ ((s:ℝ)+1)*
      (1-f n*(m ⊛ m ⊛ f) n/(m ⊛ f) n^2) := by
  have hd : 0 < (n:ℝ)-s := sub_pos.mpr (by exact_mod_cast hf.surplus hm hn)
  field_simp
  linarith only [hf.cross_bound hm n]

theorem strict (hf : Factors m f s) (hm : Kernel m)
    (n : ℕ) (hn : 0 < (m ⊛ f) n) :
    1 < ((s:ℝ)+1)*(1-f n*(m ⊛ m ⊛ f) n/(m ⊛ f) n^2) := by
  have hd : 0 < (n:ℝ)-s := sub_pos.mpr (by exact_mod_cast hf.surplus hm hn)
  exact ((one_lt_div hd).mpr (sub_lt_self _ (by exact_mod_cast hf.pos))).trans_le
    (hf.power_bound hm n hn)

end Factors

end Patterns.Length
