import Patterns.AxisFlowTipBudget

/-!
# The fixed-degree error allowed by the diagonal factor

After clearing the diagonal factor t+1 the constant term of
the affine bound leaves 9(k+1)−4(t+1). The bound has strict
slack as soon as the weight is greater than one.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

namespace Third

def price (k t : ℕ) : ℝ := 9*t*((k:ℝ)+1)/(9*((k:ℝ)+1)-4*((t:ℝ)+1))

theorem spare (ht : t ≤ 2*k+1) : 0 < 9*((k:ℝ)+1)-4*((t:ℝ)+1) := by
  have hu : (t:ℝ) ≤ 2*k+1 := by exact_mod_cast ht
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem price_nn (ht : t ≤ 2*k+1) : 0 ≤ price k t :=
  div_nonneg (by positivity) (spare ht).le

theorem strict_line (hz : 1 < z) : target z < 7/9-z/3 := by
  obtain ⟨x,hx,rfl⟩ : ∃ x : ℝ, 0 < x ∧ z=1+x := ⟨z-1,by linarith,by ring⟩
  unfold target
  field_simp
  rw [← sub_pos]
  ring_nf
  positivity

theorem priced_gain (hz : 1 < z) (ht : t ≤ 2*k+1)
    (hl : 9*((k:ℝ)+1) ≤ 7*((t:ℝ)+1)) (hb : 0 < B)
    (hc : ((t:ℝ)+1)*A ≤ (t:ℝ)*C) (hf : -z*B^2 ≤ price k t*(B^2-C)) :
    target z < ((k:ℝ)+1)*(1-A/B^2) := by
  have hs := spare ht
  rw [price,div_mul_eq_mul_div,le_div_iff₀ hs] at hf
  apply (strict_line hz).trans_le
  rw [show 1-A/B^2=(B^2-A)/B^2 by rw [sub_div,div_self (sq_pos_of_pos hb).ne'],
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (t:ℝ)+1 by positivity)
  linarith only [hf,mul_le_mul_of_nonneg_left hc (show 0 ≤ 9*((k:ℝ)+1) by positivity),
    mul_nonneg (sub_nonneg.mpr hz.le) (mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg B))]

end Third

end Patterns.Weighted.AxisFlow
