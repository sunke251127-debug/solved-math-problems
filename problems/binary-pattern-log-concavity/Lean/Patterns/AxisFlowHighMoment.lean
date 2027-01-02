import Patterns.AxisFlowHighRare

/-!
# Centered second moments with an alternating bound

Center the consumption at one half width per slot.
Odd rows get a fixed additional allowance. On an
even row that allowance is multiplied by the small
single-step fraction.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Switch Eventual

variable {Z : ℝ} {m : Model Z} {P K k p n i j r s h a d l R M N : ℕ} {c : Center}
  {A B C D E F H L T U V X Y W x y z t u v w q e b δ μ α β γ : ℝ}

def highCenter (p n i a h : ℕ) : ℝ :=
  (n:ℝ)-a-h-(i:ℝ)*p/2

def highLimit (r i : ℕ) : ℝ :=
  30000000000*(i:ℝ)/r + if i%2=1 then 300000 else 0

def HighMoment (m : Model Z) (p n r i a h : ℕ) : Prop :=
  spread (tier m p n i a) h+
    (freeMean (tier m p n i a) h-highCenter p n i a h)^2 ≤ highLimit r i*(p:ℝ)^2

theorem HighRange.ceiling (H : HighRange p n r s) (hi : i ≤ r+1) :
    highLimit r i ≤ 40000000000 := by
  have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr H.r_pos
  have hh : (i:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hi
  have ht : 30000000000*(i:ℝ)/r ≤ 39000000000 := by
    rw [div_le_iff₀ hr]
    linarith only [hh,H.slots_real]
  unfold highLimit
  split <;> linarith only [ht]

theorem high_distance (hp : 0 ≤ X) (hv : 0 ≤ V) (hl : L ≤ 40000000000)
    (hm : V+(x-y)^2 ≤ L*X^2) : |x-y| ≤ 200000*X := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [hm,hv,mul_le_mul_of_nonneg_right hl (sq_nonneg X)]

theorem high_move (hp : 0 ≤ X) (hv : 0 ≤ V) (hl : L ≤ 40000000000)
    (hm : V+(x-y)^2 ≤ L*X^2) (hd : |y-z| ≤ X/2) :
    V+(x-z)^2 ≤ (L+250000)*X^2 := by
  have hh := mul_le_mul (high_distance hp hv hl hm) hd (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hh
  have hs := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hs
  linarith only [hm,hs,(abs_le.mp hh).2,sq_nonneg X]

end Patterns.Weighted.AxisFlow
