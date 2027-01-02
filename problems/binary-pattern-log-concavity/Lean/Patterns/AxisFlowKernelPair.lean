import Patterns.AxisFlowKernelMid

/-!
# A quadratic contribution at the half-width shift

The center of the second difference stays fixed as
the two endpoints move inward one step at a time.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p n i j a b c s d u v h l t : ℕ}

theorem base_gain (m : Model Z) (p n : ℕ) (hs : 1 ≤ s)
    (ha : a+d ≤ b) (he : a+d+b+2 ≤ 2*c) :
    tier m p n 0 (a+d) (s+2) + tier m p n 0 b (s+2) +
      (d:ℝ)*((b:ℝ)-a)*tier m p n 0 c s ≤
    tier m p n 0 a (s+2) + tier m p n 0 (b+d) (s+2) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have hl := ih (a:=a+1) (by omega) (by omega)
    have hu := base_lower (a:=a+1) (b:=b+(d+1)) (c:=c) m p n hs (by omega) (by omega)
    have h₁ := base_step m p n a (s+1)
    have h₂ := base_step m p n (b+d) (s+1)
    rw [show a+1+d=a+(d+1) by omega] at hl
    push_cast at hu hl ⊢
    linarith! only [hl,hu,h₁,h₂]

theorem base_symmetric (m : Model Z) (n : ℕ) (hs : 1 ≤ s)
    (he : u+v=p) (hu : u ≤ v) (hv : v ≤ u+1) (ht : t ≤ p) :
    tier m p n 0 (a+u) (s+2) + tier m p n 0 (a+v) (s+2) +
      ((u:ℝ)-t)*((v:ℝ)-t)*tier m p n 0 (a+u+2) s ≤
    tier m p n 0 (a+t) (s+2) + tier m p n 0 (a+(p-t)) (s+2) := by
  rcases le_or_gt t u with h|h
  · have hh := base_gain (a:=a+t) (b:=a+v) (d:=u-t) (c:=a+u+2)
      m p n hs (by omega) (by omega)
    rw [show a+t+(u-t)=a+u by omega,show a+v+(u-t)=a+(p-t) by omega,
      Nat.cast_sub h,Nat.cast_add,Nat.cast_add] at hh
    linarith only [hh]
  have h' : p-t ≤ u := by omega
  have hh := base_gain (a:=a+(p-t)) (b:=a+v) (d:=u-(p-t)) (c:=a+u+2)
      m p n hs (by omega) (by omega)
  rw [show a+(p-t)+(u-(p-t))=a+u by omega,show a+v+(u-(p-t))=a+t by omega,
    Nat.cast_sub h',Nat.cast_add,Nat.cast_add,Nat.cast_sub ht] at hh
  have hp' : (p:ℝ) = u+v := by exact_mod_cast he.symm
  rw [hp'] at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
