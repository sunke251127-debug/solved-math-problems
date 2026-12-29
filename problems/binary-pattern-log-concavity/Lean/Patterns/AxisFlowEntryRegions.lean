import Patterns.AxisFlowCompactLength

/-!
# An explicit gap in the valid weights

For starting parameters through 54 the two weight
ranges are separated before any crossing is chosen.
The actual score does not enter this separation.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis AxisBand AxisPressure Joint LocalAxis Switch Low Set

variable {P K p j n : ℕ} {c : Center} {x y z w t u v q e a b d f g m r : ℝ}

theorem valid_regions (hp : 1 ≤ P) (hu : P ≤ 54)
    (hk : 1000000000000000000 ≤ K) (hv : z ∈ valid P K) :
    z < 1187800 ∨ remoteRegion P K z := by
  by_cases hz : z < 1187800
  · exact Or.inl hz
  have hz' : 1187800 ≤ z := le_of_not_gt hz
  have hn : 0 < z := by linarith only [hz']
  have ht : 10^32 < z/(P:ℝ)^2 := by
    rw [lt_div_iff₀ (by positivity)]
    exact lt_of_not_ge fun he => entry_forbidden hp (by omega) hk hz' he hv
  have hw : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hd : 10^32 ≤ z := by
    have hx := (lt_div_iff₀ (by positivity : 0 < (P:ℝ)^2)).mp ht
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hw)).trans hx.le
  obtain ⟨x,hx,hq,he⟩ := remote_test_root hd
  have hs := valid_profile hp hn hv (by omega : P ≤ 330)
    (show x ∈ Ioo (0:ℝ) 1 from ⟨hx,by linarith only [hq]⟩)
  have ha := (valid_subset_cap hp (by omega : 1 ≤ K) hv).2
  exact Or.inr (remote_parameters hp hk hu ha hn.le ht
    (hs.trans_lt (remote_compare hn hx hq he)))

theorem valid_compact (hp : 1 ≤ P) (hu : P ≤ 54)
    (hk : 1000000000000000000 ≤ K) (hc : P ≤ 17 ∨ Real.exp 129 ≤ (K:ℝ))
    (hv : z ∈ valid P K) : z < 1187800 := by
  refine (valid_regions hp hu hk hv).resolve_right (fun h => ?_)
  rcases hc with hh|hh
  · have := h.1
    omega
  exact (remote_cutoff h).not_ge hh

end Patterns.Weighted.AxisFlow
