import Patterns.AxisFlowUlcChoose

/-!
# Absorbing a bound on the product of the outer rows

The linear weights of ultra-log-concavity cancel the two multiplicity
ratios. The only extra condition is the polynomial bound on the cost.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

def hitLocal (i m : ℕ) (A B C : ℝ) : Prop :=
  ((i:ℝ)+1)*(m+1)*(A*C) ≤ (i:ℝ)*m*B^2

theorem hit_combine (hi : 1 ≤ i) (hq : 2 ≤ q) (hm : n = q+i)
    (hc : hitCost q n x) (hh : A*C ≤ x*B^2) :
    hitLocal i n (((n+1).choose (i-1):ℝ)*A) ((n.choose i:ℝ)*B)
      (((n-1).choose (i+1):ℝ)*C) := by
  let l : ℝ := (n+1).choose (i-1)
  let m : ℝ := n.choose i
  let r : ℝ := (n-1).choose (i+1)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hd : 0 ≤ (q:ℝ)-1 := sub_nonneg.mpr hq'
  have he : (q:ℝ)*(q-1:ℝ)*((n:ℝ)+1)^2*(A*C) ≤
      ((q:ℝ)+2)*(q+1)*(n:ℝ)^2*B^2 := by
    apply le_trans (mul_le_mul_of_nonneg_left hh
      (show 0 ≤ (q:ℝ)*(q-1:ℝ)*((n:ℝ)+1)^2 by positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hl : l*((q:ℝ)+2)*(q+1) = ((n:ℝ)+1)*i*m := hit_choose_left hi hm
  have hr : r*((i:ℝ)+1)*n = m*q*(q-1:ℝ) := hit_choose_right hq hm
  change ((i:ℝ)+1)*(n+1)*(l*A*(r*C)) ≤ (i:ℝ)*n*(m*B)^2
  apply le_of_mul_le_mul_left _ (show 0 < ((q:ℝ)+2)*(q+1)*n by positivity)
  calc
    _ = (l*((q:ℝ)+2)*(q+1))*(r*((i:ℝ)+1)*n)*(n+1)*(A*C) := by ring
    _ = (i:ℝ)*m^2*((q:ℝ)*(q-1:ℝ)*((n:ℝ)+1)^2*(A*C)) := by rw [hl,hr]; ring
    _ ≤ (i:ℝ)*m^2*(((q:ℝ)+2)*(q+1)*(n:ℝ)^2*B^2) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

end Patterns.Weighted.AxisFlow
