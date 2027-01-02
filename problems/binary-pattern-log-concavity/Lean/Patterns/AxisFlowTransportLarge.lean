import Patterns.AxisFlowTransportSufficient

/-!
# The pair bound for every width at least fifteen

Combine the two directions and the edges before applying ultra log-concavity.
The gap estimate holds at all nonnegative weights and all supported word lengths.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem large_off_hits (hp : 15 ≤ c.p) (hk : 16 ≤ c.k)
    (ha : 0 ≤ A) (he : 200 ≤ A*((c.p:ℝ)-1)^2) : OffHits c A 0 := by
  have hp' : (15:ℝ) ≤ c.p := by exact_mod_cast hp
  have hu : ReverseRate c.p A 0 := by
    left
    apply he.trans
    exact mul_le_mul_of_nonneg_left (by linarith only [hp']) ha
  have ht := four_forward hp (slot_range c).2.1 hk ha le_rfl he
  exact off_of_forward (by omega) hk ha le_rfl (Or.inr (by linarith only [he])) hu ht

theorem large_pair_gap (hp : 15 ≤ c.p) (hk : 16 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(200/((c.p:ℝ)-1)^2*z) ≤ c.gap z := by
  have hp' : (15:ℝ) ≤ c.p := by exact_mod_cast hp
  have hh : 0 < (c.p:ℝ)-1 := by linarith only [hp']
  have ha : 0 ≤ 200/((c.p:ℝ)-1)^2 := by positivity
  have he : (200:ℝ) ≤ 200/((c.p:ℝ)-1)^2*((c.p:ℝ)-1)^2 := by
    rw [div_mul_cancel₀ _ (sq_pos_of_pos hh).ne']
  simpa only [zero_div,add_zero] using (large_off_hits hp hk ha he).gap ha le_rfl hz hi

end Patterns.Weighted.AxisFlow
