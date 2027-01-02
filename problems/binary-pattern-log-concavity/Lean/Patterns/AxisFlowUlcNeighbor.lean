import Patterns.AxisFlowUlcPieces

/-!
# The adjacent inequality at a fixed length and score

If the right count is present, its residual length determines the
two other lengths exactly. The slot bound r ≤ s+1 then leaves enough
free coordinates to apply the cost estimate.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem line_local (hp : 2 ≤ p) (hb : b ≤ 1) (hs : 3 ≤ s) (hr : r ≤ s+1)
    (hi : 1 ≤ i) (hz : 0 < hitLine p b s n r (i+1)) :
    hitLocal i (r-i)
      (hitLine p b s n r (i-1)) (hitLine p b s n r i) (hitLine p b s n r (i+1)) := by
  obtain ⟨hu,hn⟩ := (line_support hp hb).mp hz
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show s+r+(p-2)*(i+1) ≤ n by omega)
  have hm : n=s+r+(p-2)*i+(p-2+t) := by
    rw [ht,Nat.mul_succ]
    omega
  have hl : n=s+r+(p-2)*(i-1)+(p-2+(p-2+t)) := by
    have he : (p-2)*(i-1)+(p-2)=(p-2)*i := by
      rw [← Nat.mul_succ,show (i-1).succ=i by omega]
    omega
  rw [hit_line_count hp hb (by omega : 2*(i-1) ≤ r) hl,
    hit_line_count hp hb (by omega : 2*i ≤ r) hm,hit_line_count hp hb hu ht,
    show r-(i-1)=r-i+1 by omega,show r-2*(i-1)=r-2*i+2 by omega,
    show r-(i+1)=r-i-1 by omega,show r-2*(i+1)=r-2*i-2 by omega]
  exact piece_local hp hb hs hi (by omega : 2 ≤ r-2*i) (by omega) (by omega) t

theorem line_down (hp : 2 ≤ p) (hb : b ≤ 1)
    (hz : 0 < hitLine p b s n r j) (hi : i ≤ j) : 0 < hitLine p b s n r i := by
  rw [line_support hp hb] at hz ⊢
  rcases hi.eq_or_lt with h|h
  · rwa [h]
  rw [if_neg (by omega : 2*i ≠ r)]
  have he := Nat.mul_le_mul_left (p-2) hi
  omega

end Patterns.Weighted.AxisFlow
