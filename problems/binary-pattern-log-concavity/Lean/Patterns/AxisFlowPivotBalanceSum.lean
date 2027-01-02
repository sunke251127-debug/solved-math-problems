import Patterns.AxisFlowPivotBalance

/-!
# From the grid to the original finite center

Apply the signed comparison to the score-weighted row and retain
a constant reserve. No division by an individual coefficient is required.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem hit_credit_bound {W : ℕ → ℕ → ℝ}
    (ht : hitGrid N (fun i j => W i j*(g i*g j)) ≤ 0) (B : ℝ) :
    hitGrid N (fun i j => (B+W i j)*(g i*g j)) ≤ B*hitTotal N g^2 := by
  have he : hitGrid N (fun i j => (B+W i j)*(g i*g j)) =
      B*hitGrid N (fun i j => g i*g j)+hitGrid N (fun i j => W i j*(g i*g j)) := by
    simp only [hitGrid,add_mul,mul_sum,sum_add_distrib]
  rw [he,hit_grid_product,sq]
  linarith only [ht]

theorem HitBalance.total {W : ℕ → ℕ → ℝ} (h : HitBalance k A B W F G H)
    (hc : HitCredit N G W) (hz : 0 ≤ z) (ht : G N=0) :
    let f := weigh z F
    let g := weigh z G
    let l := weigh z H
    ((k:ℝ)+1)*(hitTotal N f*hitTotal N l-hitTotal N g^2) ≤
      (A*z+B/2)*hitTotal N g^2 := by
  have hh := hit_grid_bound (x:=(k:ℝ)+1) (y:=A*z) (z:=1)
    (f:=hitMinor (weigh z F) (weigh z G) (weigh z H))
    (g:=hitCross (prior (weigh z G)) (weigh z G))
    (h:=fun i j => (B+W i j)*(weigh z G i*weigh z G j))
    (fun i j => by rw [one_mul]; exact h.weight hz i j) N
  have hn : weigh z G N = 0 := by rw [weigh,ht,mul_zero]
  rw [hit_grid_minor,hit_grid_shift hn] at hh
  dsimp only
  linarith only [hh,hit_credit_bound (hc z hz) B]

theorem HitBalance.row {W : ℕ → ℕ → ℝ}
    (h : HitBalance c.k A B W (liftLeft c) (hitCoeff c c.k) (hitCoeff c (c.k+1)))
    (hc : HitCredit (c.k+2) (hitCoeff c c.k) W) (hz : 0 ≤ z) :
    ((c.k:ℝ)+1)*(scoreLift (orderAt c)*c.row z (c.k-1)*c.row z (c.k+1)-c.row z c.k^2) ≤
      (A*z+B/2)*c.row z c.k^2 := by
  have hk := c.hk
  have hr : rowShift c ≤ 1 := by unfold rowShift; split <;> omega
  have hh := h.total hc hz (hit_zero (by omega))
  dsimp only at hh
  rw [lift_row (c:=c) (N:=c.k+2) hz (by omega),
    hit_row (k:=c.k+1) (c:=c) (N:=c.k+2) hz (by omega),
    hit_row (k:=c.k) (c:=c) (N:=c.k+2) hz (by omega)] at hh
  exact hh

end Patterns.Weighted.AxisFlow
