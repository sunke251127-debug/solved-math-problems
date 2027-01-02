import Patterns.AxisFlowUlcCubic

/-!
# Separating the central shift from the correction

Expand the two bounded factors by inclusion-exclusion. The cubic identity
changes form at the centre and again where the last translated summand
starts. In particular no lower bound on the evaluation index is needed.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem wedge_split (d n : ℕ) :
    boxes (d+2) 1 2 n =
      ((d:ℝ)+2)^2*hitLag (d+1) hitRamp n + hitWedge d n := by
  simp only [boxes_cut (d+2) 1 1,boxes_cut (d+2) 2 0,hitLag,ramp_eval]
  have box_three (i : ℕ) : boxes (d+2) (2+1) 0 i = ((3+i).choose 3:ℝ) := by
    change boxes (d+2) 3 0 i = _
    rfl
  by_cases hl : n ≤ d
  · simp only [if_neg (by omega : ¬ d+2 ≤ n),if_neg (by omega : ¬ d+1 ≤ n),hitWedge,if_pos hl]
    simp [boxes,Nat.add_comm 3 n]
  rw [wedge_right (by omega : d ≤ n),if_pos (by omega : d+1 ≤ n)]
  by_cases hm : n = d+1
  · subst n
    simp only [if_neg (by omega : ¬ d+2 ≤ d+1),show 2*d+3-(d+1) = d+2 by omega]
    simp only [box_three,hit_cubic,Nat.sub_self,Nat.cast_zero]
    push_cast
    ring
  have hn : d+2 ≤ n := by omega
  simp only [if_pos hn]
  by_cases hr : n ≤ 2*d+3
  · rw [if_neg (by omega : ¬ d+2 ≤ n-(d+2))]
    simp only [box_three,hit_cubic,Nat.cast_add,Nat.cast_sub hn,
      Nat.cast_sub (by omega : d+1 ≤ n),Nat.cast_sub hr]
    push_cast
    ring
  rw [if_pos (by omega : d+2 ≤ n-(d+2)),Nat.sub_eq_zero_of_le (by omega : 2*d+3 ≤ n)]
  simp only [box_three,hit_cubic,Nat.cast_add,Nat.cast_sub hn,Nat.cast_sub (by omega : d+1 ≤ n),
    Nat.cast_sub (by omega : d+2 ≤ n-(d+2)),Nat.cast_zero]
  push_cast
  ring

def hitSquare (d : ℕ) : Coeffs := gate (d+2) ⊛ gate (d+2)

theorem wedge_product (d : ℕ) :
    hitSquare d ⊛ hitRamp = (((d:ℝ)+2)^2) • hitLag (d+1) hitRamp + hitWedge d := by
  rw [hitSquare,Length.assoc]
  funext n
  exact wedge_split d n

theorem square_pile (f : Coeffs) (d s : ℕ) :
    hitSquare d ⊛ hitPile f (s+2) =
      (((d:ℝ)+2)^2) • hitLag (d+1) (hitPile f (s+2)) + hitWedge d ⊛ hitPile f s := by
  rw [← ramp_pile,← Length.assoc,wedge_product,Length.add_left,hit_scale,lag_left]

end Patterns.Weighted.AxisFlow
