import Patterns.AxisFlowTransportLongEdge

/-!
# The two shorter widths in the forward estimate

Keep the factor q/(q+2) when the width is five or six. With
s ≥ q+4 both comparisons then start at the same score as the
larger-width result.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem hit_quadratic (n : ℕ) : (n.choose 2:ℝ) = (n:ℝ)*(n-1:ℝ)/2 := by
  rw [hit_choose_step n 1,Nat.choose_one_right]
  push_cast
  ring

theorem edge_short_count (hd : 3 ≤ d) (hu : d ≤ 4) (hs : q+4 ≤ s)
    (hq : 1 ≤ q) (ht : t ≤ 1) :
    (q:ℝ)*(d:ℝ)^2*((s-2+t).choose t:ℝ) ≤
      ((q:ℝ)+2)*((s+d+t).choose (d-2+t):ℝ) := by
  have hm : 2 ≤ s := by omega
  have he : d=3 ∨ d=4 := by omega
  have hh : t=0 ∨ t=1 := by omega
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hq
  rcases he with rfl|rfl <;> rcases hh with rfl|rfl <;>
    simp only [show 3-2 = (1:ℕ) by decide,show 4-2 = (2:ℕ) by decide,
      Nat.add_zero,show (1:ℕ)+1=2 by decide,show (2:ℕ)+1=3 by decide,
      Nat.choose_zero_right,Nat.choose_one_right,hit_quadratic,hit_cubic,
      Nat.cast_add,Nat.cast_sub hm] <;>
    rw [ha,hb,← sub_nonneg] <;> push_cast <;> ring_nf <;> positivity

theorem edge_count (hd : 3 ≤ d) (hs : q+4 ≤ s) (hq : 1 ≤ q) (ht : t ≤ 1)
    (ha : 0 ≤ A) (he : EdgeRate (d+2) A) :
    (q:ℝ)*(d:ℝ)^2*((s-2+t).choose t:ℝ) ≤
      ((q:ℝ)+2)*A*((s+d+t).choose (d-2+t):ℝ) := by
  rcases le_or_gt d 4 with hu|hu
  · apply (edge_short_count hd hu hs hq ht).trans
    have h1 := he.short (by omega) (by omega)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1) (by positivity)
  have hh := edge_long_count hu (by omega : 5 ≤ s) ht ha he
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) q),
    show 0 ≤ A*((s+d+t).choose (d-2+t):ℝ) by positivity]

end Patterns.Weighted.AxisFlow
