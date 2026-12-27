import Patterns.AxisFlowCenteredDrop

/-!
# Quadratic improvement in the midpoint sum

Move one step inward at both ends. The increment
is a difference of first differences. The central
lower bound on that difference sums to d(b−a).
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p R n i j a b c s d u v h l t : ℕ}

theorem balance_gain (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R) (hi : i ≤ R)
    (hb : Room p R n i (b+d)) (hc : Room p R n i c) (hs : s ≤ R)
    (ha : a+d ≤ b) (he : a+d+b+2 ≤ 2*c) :
    tier m p n i (a+d) (s+2) + tier m p n i b (s+2) +
      (d:ℝ)*((b:ℝ)-a)*tier m p n i c s ≤
    tier m p n i a (s+2) + tier m p n i (b+d) (s+2) := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    have hl := ih (a:=a+1) (hb.earlier (by omega)) (by omega) (by omega)
    have hu := tier_drop_mid (a:=a+1) m hp hr hi hb hc hs (by omega) (by omega)
    have h₁ := tier_pascal m p n i a (s+1) (by have := hb.le; omega)
    have h₂ := tier_pascal m p n i (b+d) (s+1) hb.le
    rw [show a+1+d=a+(d+1) by omega] at hl
    push_cast at hu hl ⊢
    linarith! only [hl,hu,h₁,h₂]

theorem symmetric_gain (m : Model Z) (hp : 4 ≤ p) (hr : 1 ≤ R)
    (hb : Room p R n 0 (a+p)) (hs : s ≤ R)
    (he : u+v=p) (hu : u ≤ v) (hv : v ≤ u+1) (ht : t ≤ p) :
    tier m p n 0 (a+u) (s+2) + tier m p n 0 (a+v) (s+2) +
      ((u:ℝ)-t)*((v:ℝ)-t)*tier m p n 0 (a+u+2) s ≤
    tier m p n 0 (a+t) (s+2) + tier m p n 0 (a+(p-t)) (s+2) := by
  have hc := hb.earlier (by omega : a+u+2 ≤ a+p)
  rcases le_or_gt t u with h|h
  · have hh := balance_gain (a:=a+t) (b:=a+v) (d:=u-t) m hp hr (Nat.zero_le _)
      (hb.earlier (by omega)) hc hs (by omega) (by omega)
    rw [show a+t+(u-t)=a+u by omega,show a+v+(u-t)=a+(p-t) by omega,
      Nat.cast_sub h,Nat.cast_add,Nat.cast_add] at hh
    linarith only [hh]
  have h' : p-t ≤ u := by omega
  have hh := balance_gain (a:=a+(p-t)) (b:=a+v) (d:=u-(p-t)) m hp hr (Nat.zero_le _)
    (hb.earlier (by omega)) hc hs (by omega) (by omega)
  rw [show a+(p-t)+(u-(p-t))=a+u by omega,show a+v+(u-(p-t))=a+t by omega,
    Nat.cast_sub h',Nat.cast_add,Nat.cast_add,Nat.cast_sub ht] at hh
  have hp' : (p:ℝ) = u+v := by exact_mod_cast he.symm
  rw [hp'] at hh
  linarith only [hh]

end Patterns.Weighted.AxisFlow
