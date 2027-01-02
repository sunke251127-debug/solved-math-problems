import Patterns.AxisFlowStairFraction
import Patterns.SpaceSupport

/-!
# Ordering adjacent coefficients at consecutive offsets

Put back the dimer multiplicities and the boundary
weight. The order holds at every offset, including
outside the support of the higher coefficient.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Space

variable {p n a b c d i j s r q u v k h t : ℕ} {x y z w e : ℝ} {f g : ℕ → ℝ}

theorem term_stack (p b s n a : ℕ) (hr : 2*i ≤ r) :
    term p b s n r i a =
      (↑((r-i).choose i):ℝ)*stack p s n (edgePart b r i) (r-2*i) (a+i*p) := by
  rcases hr.eq_or_lt with he|he
  · subst r
    rw [term_diag,Nat.sub_self,stack,show 2*i-i=i by omega,Nat.choose_self,Nat.cast_one,one_mul]
  obtain _|r := r
  · omega
  rw [term,core,core,show r+1-2*i=r-2*i+1 by omega,stack,withEdge]
  change (↑((r+1-i).choose i):ℝ)*roll p (walk p s n (r-2*i)) (a+i*p) +
      b*(↑((r-i).choose i)*walk p s n (r-2*i) (a+i*p)) = _
  rw [mul_add,← mul_assoc _ (edgePart _ _ _),edgePart_mul b (by omega : 2*i ≤ r)]
  ring

theorem term_adjacent (hp : 24 ≤ p) (hb : b ≤ 1) (hs : 2 ≤ s)
    (hn : n ≤ (s-1)*p) (r i a : ℕ) :
    term p b s n r i a*term p b s n r (i+1) (a+1) ≤
      term p b s n r i (a+1)*term p b s n r (i+1) a := by
  rcases lt_or_ge r (2*(i+1)) with hr|hr
  · rw [term_over hr,term_over hr,mul_zero,mul_zero]
  let q := r-2*(i+1)
  have he : q=0 → edgePart b r (i+1) = 0 := by
    intro hh
    unfold edgePart
    change (b:ℝ)*(↑q / _) = 0
    simp [hh]
  have ht := stack_order hp hs hn (edgePart_nn _ _ _) (edgePart_le hb _ _)
    (edgePart_step b hr) he (a+i*p)
  have hi : 2*i ≤ r := by omega
  simp only [term_stack p b s n a hi,term_stack p b s n (a+1) hi,
    term_stack p b s n a hr,term_stack p b s n (a+1) hr,
    show r-2*i=q+2 by dsimp [q]; omega,
    show a+1+i*p=a+i*p+1 by omega,show a+(i+1)*p=a+i*p+p by ring,
    show a+1+(i+1)*p=a+i*p+p+1 by ring]
  dsimp only [q] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ (↑((r-i).choose i):ℝ)*↑((r-(i+1)).choose (i+1)))]

end Patterns.Weighted.AxisFlow
