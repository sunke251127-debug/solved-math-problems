import Patterns.AxisFlowPivotSingleRate

/-!
# Absorbing both spare rate factors

Two available slots per extra gate pay for the entire square.
When there are no extra gates the unadjusted slot comparison suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem five_spare_rate (hk : 4 ≤ k) (hs : k ≤ s)
    (hv : 3*d+1+t ≤ v) (hu : u ≤ s+1) :
    scoreLift s*scoreRate 5 (s-1) (u-1) v ≤
      (1+(fiveSpare q u d:ℝ)/(k+1:ℝ))^2*scoreRate 5 s q t := by
  have hp : 1 ≤ 5 := by decide
  apply (score_lift_rate hp (by omega) (by omega : u-1 ≤ s) v).trans
  let a := fiveSpare q u d
  let b := (3*d+1)/2
  have ht : u-1 ≤ q+a+b := by unfold a b fiveSpare; omega
  have hh := score_rate_gates hp s (u-1) (q+a+b-(u-1)) v
  rw [Nat.add_sub_of_le ht] at hh
  apply hh.trans
  have hn : 2*b+t ≤ v := by unfold b; omega
  apply (score_rate_falls hp s (q+a+b) hn).trans
  apply (five_delays (by omega) (q+a) t b).trans
  have hx := score_rate_square hp hs (le_refl t) (Nat.le_add_right q a)
  rwa [Nat.cast_add,add_sub_cancel_left] at hx

theorem five_fraction (hl : 0 < L) (he : D ≤ L)
    (hu : 0 ≤ U) (hy : U ≤ Y) (hd : 0 ≤ D)
    (ht : C*U ≤ D*Y) (ha : x=0 ∨ C+2*x ≤ D) (hx : 0 ≤ x) :
    C*U*(1+x/L)^2 ≤ D*Y := by
  rcases ha with rfl|ha
  · simpa using ht
  have hh : C*(1+x/L)^2 ≤ D := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg L),
      mul_le_mul_of_nonneg_right (ha.trans he) (show 0 ≤ 2*x*L+x^2 by positivity),
      show 0 ≤ 3*x^2*L+2*x^3 by positivity]
  rw [mul_right_comm]
  exact mul_le_mul hh hy hu hd

theorem five_cross (hx : 0 < X) (hl : 0 < L) (hd : 0 ≤ D) (he : D ≤ L)
    (hu : 0 ≤ U) (hy : U ≤ Y) (hc : 0 ≤ C)
    (ht : C*U ≤ D*Y) (ha : x=0 ∨ C+2*x ≤ D) (hn : 0 ≤ x)
    (hh : B ≤ (1+x/L)^2*A) (hr : 0 ≤ A) :
    C*(U*B) ≤ Y/X*(X*A*D) := by
  have h₁ := five_fraction hl he hu hy hd ht ha hn
  rw [show Y/X*(X*A*D)=D*Y*A by field_simp]
  linarith only [mul_le_mul_of_nonneg_right h₁ hr,
    mul_le_mul_of_nonneg_left hh (mul_nonneg hc hu)]

end Patterns.Weighted.AxisFlow
