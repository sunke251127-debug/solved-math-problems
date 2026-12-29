import Patterns.AxisFlowHitSum

/-!
# A linear gap bound with a variance allowance

The available order is no larger than the
central score plus one. This gives a loss
of B/4 in addition to the linear loss A z.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {P K J p k s n a b i j q w u v t d r M N : ℕ} {c : Center}
  {z x y A B L R X Y : ℝ} {f g F G H : ℕ → ℝ}

theorem hit_allowance (h : HitULC r f) (hr : 0 < r) (hk : r ≤ k+1)
    (ht : f N=0) (hb : 0 ≤ B) :
    B/((k:ℝ)+1)*(hitSecond N f*hitTotal N f-hitFirst N f^2) ≤ B/4*hitTotal N f^2 := by
  have hh := h.quarter hr ht
  rw [hit_grid_mark] at hh
  have hl : (r:ℝ) ≤ k+1 := by exact_mod_cast hk
  have he : 4*(hitSecond N f*hitTotal N f-hitFirst N f^2) ≤
      ((k:ℝ)+1)*hitTotal N f^2 := by
    linarith only [hh,mul_le_mul_of_nonneg_right hl (sq_nonneg (hitTotal N f))]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left he hb]

theorem HitPairs.loss (h : HitPairs k A B F G H) (ha : 0 ≤ A) (hb : 0 ≤ B) (hz : 0 ≤ z)
    (hg : HitULC r G) (hr : 0 < r) (hk : r ≤ k+1) (hn : ∀ i, 0 ≤ G i)
    (ht : ∀ i, r < i → G i=0) (hu : r < N) :
    let f := weigh z F
    let g := weigh z G
    let l := weigh z H
    ((k:ℝ)+1)*(hitTotal N f*hitTotal N l-hitTotal N g^2) ≤
      (A*z+B/4)*hitTotal N g^2 := by
  have hh := h.total ha hz (hg.poisson hn ht) (ht N hu)
  have he : weigh z G N = 0 := by rw [weigh,ht N hu,mul_zero]
  have hl := hit_allowance (hg.weighing hz) hr hk he hb
  dsimp only at hh ⊢
  linarith only [hh,hl]

end Patterns.Weighted.AxisFlow
