import Patterns.AxisFlowPivotMeanMerge

/-!
# From the width-five scalar test to the whole second ray

The hypothesis is an inequality on nonnegative numbers and box
counts. After applying it to each positive finite center all weight
and word-length quantifiers in the second cutoff are recovered.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem FiveForward.test (H : FiveForward) (hp : c.p=5) (hk : 4 ≤ c.k) :
    SpreadTest c (fun h => fiveWeight c.k (fiveMean c h) h) := by
  intro i j hij
  have he := H.center hp hk hij
  unfold ScoreSlice.Balanced at he
  dsimp only
  have hh : 0 ≤ (raisedCenter c i).mid*(raisedCenter c j).mid :=
    mul_nonneg (hit_nn c c.k i) (hit_nn c c.k j)
  linarith only [he,hh]

theorem FiveForward.gap (H : FiveForward) (hp : c.p=5) (hk : 4 ≤ c.k)
    (hz : 0 ≤ z) (hi : 0 < c.row z c.k) : (2-z)/3 < c.gap z :=
  (H.test hp hk).second (fun _ => five_weight_nn _ _ _) hk hz hi

theorem FiveForward.ray (H : FiveForward) : valid 2 1 = Set.Ici 0 := by
  apply second_five_ray_iff.mpr
  intro z hz c hp hk hi
  exact (H.gap hp hk (by linarith) hi).le

end Patterns.Weighted.AxisFlow
