import Patterns.AxisFlowUlcCredit

/-!
# Summing the ratio bounds against the correction

Use a common weight for the part saved at the starting length.
The prefix of length d+1 is fully present at every evaluation index d+t.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem wedge_sum_floor (d t : ℕ) :
    28/75*((d:ℝ)+2)^2*(d:ℝ)^2 ≤
      ∑ i ∈ range (d+t+1), hitWedge d i*wedgeCredit d i := by
  apply (wedge_floor d).trans
  have he : {i ∈ range (d+t+1) | i ≤ d} = range (d+1) := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [wedgeCredit,mul_ite,mul_zero,← sum_filter,he]
  exact le_of_eq (sum_congr rfl fun _ _ => mul_comm _ _)

theorem prior_right (f g : Coeffs) : f ⊛ prior g = prior (f ⊛ g) := by
  rw [Length.comm,prior_left,Length.comm g]

theorem HitBase.wedge_sum (h : HitBase f) (d s t : ℕ) :
    let u := pileRatio f (s+4) t
    let v := 1-u
    let Y := hitPile f (s+2)
    let T := hitWedge d
    ((s:ℝ)+2)*(prior (T ⊛ Y) (d+t)-u*(T ⊛ Y) (d+t)) +
      (∑ i ∈ range (d+t+1), T i*wedgeCredit d i)*(v^2*Y t) ≤
      (2*u*v+(d:ℝ)*v^2)*(T ⊛ Y) (d+t) := by
  intro u v Y T
  have hi (i : ℕ) :
      ((s:ℝ)+2)*(T i*prior Y (d+t-i)-u*(T i*Y (d+t-i))) +
        T i*wedgeCredit d i*(v^2*Y t) ≤
        (2*u*v+(d:ℝ)*v^2)*(T i*Y (d+t-i)) := by
    have he := mul_le_mul_of_nonneg_left (h.wedge_single d s t i) (wedge_nn d i)
    unfold T Y v u
    linarith only [he]
  have he := sum_le_sum (s:=range (d+t+1)) fun i _ => hi i
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,← sum_mul] at he
  rw [← prior_right]
  exact he

end Patterns.Weighted.AxisFlow
