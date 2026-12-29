import PulseDet
import PulseScale

/-! Distinct pair interactions inside a triple. The remaining
equal-spacing case is decided by a signed Wronskian. -/
namespace Hex.Honey.Radial
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {n a b c d i j m p q k : ℕ}

theorem equal_spacing (a : ℕ) (p : 0<d) (e : 0<m) :
    U a^2*F (m+2*d) ≠ U (a+d)^2*F m := by
  rw [← sub_ne_zero,cross_compare]
  have h := U_pos a
  have y := F_pos p
  have w := F_pos e
  have t := F_pos (show 0<2*d by omega)
  rcases le_or_gt m a with g|g
  · rw [skew_positive g]
    have b : 24*F m≤U a := by
      have s := (U_bounds 0 m e).1
      rw [zero_add,show U 0=1 from rfl,mul_one] at s
      exact s.trans (U_mono.monotone g)
    have z := U_pos (a-m)
    have f : 24*F d^2≤F (2*d) := by
      rw [two_mul,pow_two,← mul_assoc]
      exact (F_bounds _ _ p p).1
    apply ne_of_gt
    apply sub_pos.mpr
    calc
      _ < 24*F m*1*(24*F d^2) := by
        have := mul_pos (mul_pos y y) w
        linarith only [this]
      _ ≤ _ := by gcongr;omega
  have s := skew_negative g
  exact ne_of_lt (sub_neg.mpr ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h s) t).trans
    (by positivity)))

def impact (n a b : ℕ) := U (min a b)^2*F (n-2*max a b)

theorem impact_pos (u : 2*a<n) (v : 2*b<n) : 0<impact n a b := by
  unfold impact
  have := U_pos (min a b)
  have := F_pos (show 0<n-2*max a b by omega)
  positivity

theorem impact_symm (n a b : ℕ) : impact n a b=impact n b a := by
  rw [impact,impact,min_comm,max_comm]

theorem impact_order (n : ℕ) (e : a≤b) : impact n a b=U a^2*F (n-2*b) := by
  rw [impact,min_eq_left e,max_eq_right e]

theorem chain_impacts (u : a<b) (v : b<c) (w : 2*c<n) :
    impact n a c < impact n a b ∧ impact n a c < impact n b c ∧
    impact n a b ≠ impact n b c := by
  rw [impact_order n (u.trans v).le,impact_order n u.le,impact_order n v.le]
  have s := F_mono (show n-2*c < n-2*b by omega)
  have g := U_pos a
  have e := F_pos (show 0<n-2*c by omega)
  have t := U_mono u
  refine ⟨mul_lt_mul_of_pos_left s (by positivity),?_,?_⟩
  · gcongr
  have ha : 0<b-a := by omega
  have hb : 0<c-b := by omega
  rw [show n-2*b=n-2*c+2*(c-b) by omega]
  have r : U b=U (a+(b-a)) := by rw [Nat.add_sub_cancel' u.le]
  rw [r]
  rcases lt_trichotomy (b-a) (c-b) with h|h|h
  · exact (larger_gap a (show 0<n-2*c by omega) ha h).1.ne'
  · rw [h]
    exact equal_spacing _ hb (by omega)
  exact (larger_gap a (show 0<n-2*c by omega) hb h).2.ne

theorem impact_ne (x : a≠b) (y : a≠c) (z : b≠c)
    (h : 2*a<n) (i : 2*b<n) (j : 2*c<n) :
    impact n a b≠impact n a c := by
  rcases lt_or_gt_of_ne x with x|x <;> rcases lt_or_gt_of_ne y with y|y
  · rcases lt_or_gt_of_ne z with z|z
    · exact (chain_impacts x z j).1.ne'
    exact (chain_impacts y z i).1.ne
  · rw [impact_symm n a c]
    exact (chain_impacts y x i).2.2.symm
  · rw [impact_symm n a b]
    exact (chain_impacts x y j).2.2
  rw [impact_symm n a b,impact_symm n a c]
  rcases lt_or_gt_of_ne z with z|z
  · exact (chain_impacts z y h).2.1.ne
  exact (chain_impacts z x h).2.1.ne'

end Hex.Honey.Radial
