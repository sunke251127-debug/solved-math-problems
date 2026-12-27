import Patterns.AxisFlowPhaseRoots

/-!
# A root gap throughout the central region

A bound on the variance times the squared angle
is enough. The estimate is uniform in the two
probabilities, even if one becomes very small.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R : ℝ}
  {X Y U V A B D W G Z : ℂ}

theorem phase_distances (hg : 0 < g) (hn : 0 ≤ x) (hs : g ≤ x+y) (hl : x ≤ y)
    (hm : x*y ≤ g*v/2) (hv : v ≤ 3*g/8) :
    x ≤ g/4 ∧ x ≤ 2*v/3 ∧ 3*g/4 ≤ y := by
  have hh : x ≤ g/4 := by
    by_contra! ht
    have hr := mul_pos (sub_pos.mpr ht) (sub_pos.mpr (ht.trans_le hl))
    linarith only [hr,hm,mul_le_mul_of_nonneg_left hv hg.le,
      mul_le_mul_of_nonneg_left hs hg.le]
  have hy : 3*g/4 ≤ y := by linarith only [hh,hs]
  refine ⟨hh,?_,hy⟩
  apply le_of_mul_le_mul_left _ hg
  linarith only [hm,mul_le_mul_of_nonneg_left hy hn]

theorem PhasePair.distance (h : PhasePair p x e t A B) (hp : 0 < p) (hx : 0 < x)
    (hu : x < 1) (he : 0 < e) (hf : e < 1)
    (hv : t^2*Density.spread p x e ≤ 3*(1+waveRatio e)/8) :
    ‖A-1‖ ≤ 2*(t^2*Density.spread p x e)/3 ∧
      3*(1+waveRatio e)/4 ≤ ‖B-1‖ ∧ (1+waveRatio e)/2 ≤ ‖A-B‖ := by
  have hg := (wave_ratio_range he hf).1
  obtain ⟨hh,ha,hb⟩ := phase_distances (g:=1+waveRatio e) (by positivity)
    (norm_nonneg _) (h.sum hp hx hu he hf)
    h.closest (h.product hp hx hu he hf) hv
  have ht := norm_sub_le (A-1) (A-B)
  rw [show A-1-(A-B) = B-1 by ring] at ht
  exact ⟨ha,hb,by linarith only [hh,hb,ht]⟩

end Patterns.Weighted.AxisFlow
