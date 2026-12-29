import Patterns.AxisFlowUlcCounts

/-!
# The literal multiplicity in both boundary cases

The exhausted row is kept separate: its weight is one and the
right boundary can only contribute the translated unmarked count.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem hit_one_diag (i p s n : ℕ) :
    hitLine p 1 s n (2*i) i = Space.core p s n (2*i) i 1 := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [hitLine,Nat.mul_succ,Space.term,Space.over (by omega : 2*i+1 < 2*(i+1)),
      mul_zero,add_zero]

theorem hit_one_inside (hp : 2 ≤ p) (hi : 2*i < r)
    (hn : n=s+r+(p-2)*i+t) :
    hitLine p 1 s n r i =
      ((r-i).choose i:ℝ)*hitBlend p s (r-2*i-1) (markRate (r-2*i) (r-i)) t := by
  obtain _|r := r
  · omega
  have he := edgePart_mul 1 (by omega : 2*i ≤ r)
  rw [edgePart,Nat.cast_one,one_mul,one_mul] at he
  have hc := hit_core_count (b:=1) (n:=n) (s:=s) (t:=t) hp (by omega : 2*i ≤ r) (by omega)
  rw [hitLine,Space.term,hit_core_prior hp hi.le hn,hc,Nat.cast_one,one_mul,blend_eval,
    show r+1-2*i-1 = r-2*i by omega,show r-2*i+1 = r+1-2*i by omega,
    markRate,mul_add,← mul_assoc _ (_ / _),he,add_comm]

theorem hit_line_count (hp : 2 ≤ p) (hb : b ≤ 1) (hi : 2*i ≤ r)
    (hn : n=s+r+(p-2)*i+t) :
    hitLine p b s n r i =
      ((r-i).choose i:ℝ)*hitPiece p b s (r-2*i) (r-i) t := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · exact hit_plain_count hp hi hn
  rw [hitPiece,if_neg (by decide : (1:ℕ) ≠ 0)]
  rcases hi.eq_or_lt with he|he
  · subst r
    rw [hit_one_diag,hit_core_prior hp (le_refl _) hn,Nat.sub_self,if_pos rfl]
  rw [if_neg (by omega : r-2*i ≠ 0)]
  exact hit_one_inside hp he hn

end Patterns.Weighted.AxisFlow
