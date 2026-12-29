import Patterns.AxisFlowTransportHeadCost

/-!
# A linear lower bound from width eleven

The same slope covers all four boundary choices at every
score from four and at every nonnegative weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem eleven_direct (hp : 11 ≤ p) (hk : 4 ≤ k) (hs : k ≤ s) :
    DirectCertificate p k s (15/16) 0 := by
  intro q i t d hq hr _ hd hi
  have hi' : 1 ≤ i := hd.trans hi
  have hr' : q+1 ≤ k := by omega
  rcases le_or_gt 14 t with ht|ht
  · exact ⟨_,cost_by_length (by omega : 5 ≤ p) hd s q t,
      budget_by_length (by omega) (by norm_num) hi' (moment_large hp hk hs hq hr' ht)⟩
  exact ⟨_,head_cost (by omega) (by omega) hd (moment_small hp hk hs hq hr' (by omega : t ≤ 13)),
    head_budget (by omega) hi' (by norm_num) _ _ _ _⟩

theorem eleven_hits (hp : 11 ≤ c.p) (hk : 4 ≤ c.k) : OffHits c (15/16) 0 := by
  have hu : (11:ℝ) ≤ c.p := by exact_mod_cast hp
  refine direct_off (by omega) hk (by norm_num) le_rfl (Or.inr ?_) (eleven_direct hp hk (slot_range c).2.1)
  linarith only [hu,sq_nonneg ((c.p:ℝ)-11)]

theorem eleven_gap (hp : 11 ≤ c.p) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(15/16*z) ≤ c.gap z := by
  simpa only [zero_div,add_zero] using
    (eleven_hits hp hk).gap (by norm_num) le_rfl hz hi

end Patterns.Weighted.AxisFlow
