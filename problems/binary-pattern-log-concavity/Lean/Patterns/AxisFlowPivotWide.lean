import Patterns.AxisFlowPivotCertificates

/-!
# Wide patterns at every weight

On replacing the lower row by the scaled row, both previously
proved sets of width conditions now yield an affine lower bound
with a positive constant term.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem lift_wide (hp : 24 ≤ c.p) (hk : 4 ≤ c.k)
    (ha : 0 ≤ A) (he : 512 ≤ A*((c.p:ℝ)-1)^2) : LiftPairs c A 0 := by
  have hs := (slot_range c).2.1
  exact lift_of_certificates (by omega) hk ha le_rfl (Or.inr (by linarith only [he]))
    (small_forward hp hs hk ha he)
    (small_reverse (by omega) (by omega) ha (by linarith only [he]) _)

theorem lift_tall (hp : 15 ≤ c.p) (hk : 16 ≤ c.k)
    (ha : 0 ≤ A) (he : 200 ≤ A*((c.p:ℝ)-1)^2) : LiftPairs c A 0 := by
  have hp' : (15:ℝ) ≤ c.p := by exact_mod_cast hp
  have hu : ReverseRate c.p A 0 := by
    left
    apply he.trans
    exact mul_le_mul_of_nonneg_left (by linarith only [hp']) ha
  have ht := four_forward hp (slot_range c).2.1 hk ha le_rfl he
  exact lift_of_certificates (by omega) (by omega) ha le_rfl (Or.inr (by linarith only [he])) ht
    (reverse_certificate (by omega) (hk.trans (slot_range c).2.1) ha le_rfl hu _)

end Patterns.Weighted.AxisFlow
