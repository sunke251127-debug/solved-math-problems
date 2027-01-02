import Patterns.AxisFlowSixEdgeGate

/-!
# A binomial bound at the forward edge

Only times zero and one occur on this edge. Both inequalities
follow from nonnegative coefficients after shifting the counts.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace SixEdge

theorem short_count (hs : 4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*(16*((s:ℝ)+1)*(s+2))*((s+q-2+t).choose t:ℝ) ≤
      ((q:ℝ)+2)*(s+q+2)*(s+q+3)*(4/27)*((s+q+4+t).choose (2+t):ℝ) := by
  have hm : 2 ≤ s+q := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hq
  rcases (show t=0 ∨ t=1 by omega) with h|h <;> subst t
  · simp only [Nat.add_zero,Nat.choose_zero_right,hit_quadratic]
    rw [ha,hb,← sub_nonneg]
    push_cast
    ring_nf
    positivity
  rw [Nat.choose_one_right,show (2:ℕ)+1=3 by decide,hit_cubic]
  simp only [Nat.cast_add,Nat.cast_sub hm]
  rw [ha,hb,← sub_nonneg]
  push_cast
  ring_nf
  positivity

theorem short_boxes (hs : 4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*(16*((s:ℝ)+1)*(s+2))*boxes 6 (s-1) (q-1) t ≤
      ((q:ℝ)+2)*(s+q+2)*(s+q+3)*(4/27)*boxes 6 s (q+2) (2+t) := by
  rw [boxes_near (by omega : t < 6),boxes_near (by omega : 2+t < 6),
    Nat.choose_symm_add (a:=s-1+(q-1)),Nat.choose_symm_add (a:=s+(q+2)),
    show s-1+(q-1)=s+q-2 by omega,show s+(q+2)+(2+t)=s+q+4+t by omega]
  exact short_count hs hq ht

end SixEdge

end Patterns.Weighted.AxisFlow
