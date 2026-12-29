import Patterns.AxisFlowTransportTenSmall

/-!
# A uniform slope of eleven twelfths at width ten

When neither length threshold applies the short branch
automatically has t ≤ 8d.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem ten_direct (hk : 4 ≤ k) (hs : k ≤ s) :
    DirectCertificate 10 k s (11/12) 0 := by
  intro q i t d hq hr _ hd hi
  have hr' : q+1 ≤ k := by omega
  refine ⟨fullCost 10 k s q t (11/12),?_,head_budget (by decide) (hd.trans hi) (by norm_num) _ _ _ _⟩
  by_cases hw : 16 ≤ t ∨ d=1 ∧ 9 ≤ t
  · exact ten_length hk hs hq hr' hd hw
  exact ten_small hk hs hq hr' hd (by omega) (by omega)

theorem ten_hits (hp : c.p=10) (hk : 4 ≤ c.k) : OffHits c (11/12) 0 := by
  refine direct_off (by omega) hk (by norm_num) le_rfl (Or.inr ?_) ?_
  · rw [hp]
    norm_num
  rw [hp]
  exact ten_direct hk (slot_range c).2.1

theorem ten_gap (hp : c.p=10) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) :
    -(11/12*z) ≤ c.gap z := by
  simpa only [zero_div,add_zero] using
    (ten_hits hp hk).gap (by norm_num) le_rfl hz hi

end Patterns.Weighted.AxisFlow
