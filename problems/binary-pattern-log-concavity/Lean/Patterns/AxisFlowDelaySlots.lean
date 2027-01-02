import Patterns.AxisFlowDelayCharge

/-!
# Reverse price in terms of the two hit indices

The normalized length disappears after multiplying
by the two slot counts in the exact allowance.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SlotDelay

theorem price_slots (F : PairFrame p k s r w i j) (hr : 2*i ≤ r)
    (hq : q=r-2*i) (hd : d=i-j) (hm : m=r-i) :
    ((q:ℝ)+2)*((k:ℝ)+2-j)*(4*((k:ℝ)+1)+(q+1:ℝ)+d)^2 ≤
      26*((k:ℝ)+2)^2*((m:ℝ)+1)*(q+1+2*d) := by
  have hl := F.left
  have hu := F.left_le
  have hj := F.lt
  have hx : (q:ℝ)+1+2*d+2*j = r+1 := by
    exact_mod_cast (show q+1+2*d+2*j=r+1 by omega)
  have hy : (q:ℝ)+1+d+j = m+1 := by exact_mod_cast (show q+1+d+j=m+1 by omega)
  have hz : compareSlots ((q:ℝ)+1) d j ((k:ℝ)+1) := by
    apply scalar (by simp) (by exact_mod_cast (show 1 ≤ d by omega)) (by positivity)
    rw [hx]
    rcases (show k+1=r ∨ k=r ∨ k=r+1 by omega) with he|he|he
    · left
      rw [← he,Nat.cast_add,Nat.cast_one]
      ring
    · right; left; rw [he]
    right; right; rw [he,Nat.cast_add,Nat.cast_one]
  rw [compareSlots,hy,show (q:ℝ)+1+1=q+2 by ring,show (k:ℝ)+1+1=k+2 by ring] at hz
  exact hz

theorem cost_product (k q d : ℕ) :
    ((q:ℝ)+1)*(q+2)*((k:ℝ)+1)^2*cost k q d =
      ((q:ℝ)+2)*(4*((k:ℝ)+1)+(q+1:ℝ)+d)^2/(4*(q+1+2*d:ℝ)) := by
  unfold cost
  field_simp
  <;> ring

theorem price_lift (hs : 1 ≤ s) (hu : s ≤ k+1) :
    (k:ℝ)+2 ≤ scoreLift s*((k:ℝ)+1) := by
  have h : (s:ℝ) ≤ k+1 := by exact_mod_cast hu
  apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ) by exact_mod_cast (show 0 < s by omega))
  rw [mul_right_comm (scoreLift s),score_lift_mul hs]
  linarith only [h]

end SlotDelay

end Patterns.Weighted.AxisFlow
