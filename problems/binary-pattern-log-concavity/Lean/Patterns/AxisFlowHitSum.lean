import Patterns.AxisFlowHitWeighted

/-!
# Summing the comparisons over all pairs of hits

The shifted minor sums exactly to twice the
squared central mass. The other minor is twice
the unnormalized variance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

theorem hit_grid_minor (N : ℕ) (F G H : ℕ → ℝ) :
    hitGrid N (hitMinor F G H) = 2*(hitTotal N F*hitTotal N H-hitTotal N G^2) := by
  have he (i j : ℕ) : hitMinor F G H i j = F i*H j+H i*F j-2*(G i*G j) := by
    unfold hitMinor
    ring
  unfold hitGrid
  simp only [he,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul]
  unfold hitTotal
  ring

theorem hit_grid_bound {f g h : ℕ → ℕ → ℝ}
    (hp : ∀ i j, x*f i j ≤ y*g i j+z*h i j) (N : ℕ) :
    x*hitGrid N f ≤ y*hitGrid N g+z*hitGrid N h := by
  unfold hitGrid
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => hp i j

theorem HitPairs.total (h : HitPairs k A B F G H) (ha : 0 ≤ A) (hz : 0 ≤ z)
    (hg : Precedes (hitMark G) (prior G)) (ht : G N=0) :
    let f := weigh z F
    let g := weigh z G
    let l := weigh z H
    ((k:ℝ)+1)*(hitTotal N f*hitTotal N l-hitTotal N g^2) ≤
      A*z*hitTotal N g^2+
        B/((k:ℝ)+1)*(hitSecond N g*hitTotal N g-hitFirst N g^2) := by
  have hh := hit_grid_bound (h.weighted ha hz hg) N
  have hn : weigh z G N = 0 := by rw [weigh,ht,mul_zero]
  rw [hit_grid_minor,hit_grid_shift hn,hit_grid_mark] at hh
  dsimp only
  linarith only [hh]

end Patterns.Weighted.AxisFlow
