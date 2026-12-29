import Patterns.AxisFlowHitSize

/-!
# The coefficient comparison for three score rows

The index pair is unordered. Diagonal terms
only need log-concavity across the score rows.
Off the diagonal the bound uses the previous
central coefficient and the central product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

def hitMinor (F G H : ℕ → ℝ) (i j : ℕ) :=
  F i*H j+F j*H i-2*(G i*G j)

structure HitPairs (k : ℕ) (A B : ℝ) (F G H : ℕ → ℝ) : Prop where
  diagonal : ∀ i, F i*H i ≤ G i^2
  pair : ∀ i j, j < i →
    ((k:ℝ)+1)*hitMinor F G H i j ≤
      A*(((i:ℝ)-j)^2/i*(prior G i*G j))+
      B/((k:ℝ)+1)*(((i:ℝ)-j)^2*(G i*G j))

theorem hit_mark_cross (f : ℕ → ℝ) (i j : ℕ) :
    hitCross (hitMark f) f i j = ((i:ℝ)-j)^2*(f i*f j) := by
  unfold hitCross hitMark
  ring

theorem HitPairs.cross (h : HitPairs k A B F G H) (ha : 0 ≤ A)
    (hg : Precedes (hitMark G) (prior G)) (i j : ℕ) :
    ((k:ℝ)+1)*hitMinor F G H i j ≤
      A*hitCross (prior G) G i j+B/((k:ℝ)+1)*hitCross (hitMark G) G i j := by
  have he (u v : ℕ) (hu : v < u) : ((k:ℝ)+1)*hitMinor F G H u v ≤
      A*hitCross (prior G) G u v+B/((k:ℝ)+1)*hitCross (hitMark G) G u v := by
    rw [hit_mark_cross]
    exact (h.pair u v hu).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hit_price hg hu) ha) le_rfl)
  rcases lt_trichotomy j i with hl|hl|hl
  · exact he i j hl
  · subst j
    simp only [hitCross,sub_self,zero_mul,mul_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by
      unfold hitMinor
      linarith only [h.diagonal i])
  have hh : hitMinor F G H i j = hitMinor F G H j i := by unfold hitMinor; ring
  rw [hh,hit_cross_symm _ _ i j,hit_cross_symm _ _ i j]
  exact he j i hl

end Patterns.Weighted.AxisFlow
