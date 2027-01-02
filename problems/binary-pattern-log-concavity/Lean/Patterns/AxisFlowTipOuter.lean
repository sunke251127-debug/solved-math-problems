import Patterns.AxisFlowTipMiddle

/-!
# Reduction to width one beyond unit weight

The common odd score and the second ray give a strict
comparison throughout the necessary cap at every larger width.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N P K : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

namespace Third

theorem outer (hp : 2 ≤ c.p) (hk : 4 ≤ c.k) (hz : 1 < z)
    (hi : 0 < c.row z c.k) : target z < c.gap z := by
  rcases le_total (3/2) z with hu|hu
  · exact far hp hu hi
  rcases (show c.p=2 ∨ c.p=3 ∨ (c.p=4 ∨ c.p=5) ∨ 6 ≤ c.p by omega) with h|h|h|h
  · exact two h hk hz.le hi
  · exact three h hk hz.le hi
  · exact middle h hk hz hu hi
  exact six h hk hz.le hi

theorem only_one (hl : 2 ≤ K) (hu : K ≤ 3) (hz : z ∈ cap 1 K)
    (hc : c.fits 1 K) (hi : 0 < c.row z c.k) (hs : c.gap z ≤ reference 1 K z) :
    c.p=1 ∧ 4 ≤ c.k ∧ 1 < z := by
  have hk := ScoreThree.four_le (by decide) (by omega) hz hc hi hs
  have hw : 1 < z := lt_of_not_ge fun ht =>
    hs.not_gt (unit_strict (by decide) (by omega) ⟨hz.1,ht⟩ c hc hi)
  refine ⟨?_,hk,hw⟩
  have hp := hc.1
  by_contra he
  exact hs.not_gt ((below hl hu hw.le).trans_lt (outer (by omega) hk hw hi))

end Third

end Patterns.Weighted.AxisFlow
