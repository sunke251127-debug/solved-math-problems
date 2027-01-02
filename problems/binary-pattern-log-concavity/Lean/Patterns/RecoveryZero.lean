import Patterns.RecoveryLeft
import Patterns.RecoveryCeiling
import Patterns.SlopeExceptions

/-!
# Excluding constant middle counts outside six parameter pairs

Here j is the first retained odd score. The two residue classes
use different bounds for the parameter factor. Score two is
handled before the comparison to the even total 2k.
-/

noncomputable section
namespace Patterns.Weighted.Recovery
open Axis Joint

variable {P K v : ℕ} {c : Center}

theorem factors (hc : c.fits P K) (hj : firstOddAtLeast K ≤ P)
    (hne : ¬ Slope.Exceptional P K) (hk : 3 ≤ c.k) :
    (P ≤ 6 → firstOddAtLeast K ≤ 3) ∧ (P=7 → firstOddAtLeast K ≤ c.k) := by
  have hi := hc.2
  unfold Slope.Exceptional at hne
  unfold firstOddAtLeast at hj ⊢
  split_ifs at hj ⊢ <;> omega

theorem factor_left (h : Space.Strip c 0 v) (hc : c.fits P K)
    (hj : firstOddAtLeast K ≤ P) (hne : ¬ Slope.Exceptional P K) (hk : 3 ≤ c.k) :
    Space.left c 0 v*((firstOddAtLeast K+2)*P^2) ≤
      allowance c.k (total c)*ceiling c.k (c.p-4+v) := by
  obtain ⟨hs,ht⟩ := factors hc hj hne hk
  have hi := (odd_le_succ K).trans (Nat.add_le_add_right hc.2 1)
  have hw := h.wide
  have hv := h.side
  have hb := h.room
  rcases (by omega : v=0 ∨ v=1) with rfl|rfl
  · have he := first hk hc.1 hj hi hb (by omega)
    calc
      _ ≤ (c.k-2)*((2*c.k-3)*ceiling c.k (c.p-4+0)) := Nat.mul_le_mul (left_first hk) he
      _ = line c.k*ceiling c.k (c.p-4+0) := by rw [line,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold allowance; split <;> omega)
  exact Nat.mul_le_mul (left_second hk) (second hk hc.1 hi hs ht hb (by omega))

theorem tiny (h : Space.Strip c 0 v) (hc : c.fits P K) (hk : c.k=2) :
    (c.k+1)*Space.left c 0 v*((firstOddAtLeast K+2)*P^2)*(c.p-4+v)*(c.p-4+v-1) <
      4*mass (total c) (c.p-4+v) := by
  have hr := h.slots
  have hu := (shifts c).1
  have hh : rowShift c = 1 := by omega
  have ht := (row_one hh).2.2
  have hv := h.side
  have hb := h.room
  have hw := h.wide
  have he := (odd_le_succ K).trans (Nat.add_le_add_right hc.2 1)
  rw [left_one (by omega) hv hh,ht,hk]
  rcases (by omega : v=0 ∨ v=1) with rfl|rfl
  · rw [if_pos rfl,show 2-2=0 by decide,mul_zero,zero_mul,zero_mul,zero_mul]
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (ways_pos _ _))
  rw [if_neg (by decide),show line 2+(2-1)=1 by decide,mul_one]
  have hP := hc.1
  have hf := bound_of (by omega : firstOddAtLeast K ≤ 3)
    (by omega : P ≤ c.p-4+1+3)
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hf)))
    (two hb)

theorem zero_strip (h : Space.Strip c 0 v) (hc : c.fits P K) (hj : firstOddAtLeast K ≤ P)
    (hne : ¬ Slope.Exceptional P K) :
    Space.pressure P K c 0 v < Space.threshold c 0 v := by
  let b := c.p-4+v
  have hb : 2 ≤ b := h.room
  have ht := total_cases c
  have hk := c.hk
  have hw := Space.boundary_le c
  have hh : Space.center c 0 v = ways (total c) b :=
    bracket_zero hw (by omega : 1 ≤ c.k+degreeShift c+(c.k+rowShift c)) b
  have hu : Space.right c 0 v = ways (total c+2) (b-2) := by
    rw [Space.right,Space.countAt,bracket_zero hw (by omega),
      show c.k+1+degreeShift c+(c.k+1+rowShift c)=total c+2 by unfold total; omega]
  unfold Space.pressure Space.threshold
  apply compare_flat hb hh.ge hu.le
  have hr := h.slots
  have hs := (shifts c).1
  rcases (by omega : c.k=2 ∨ 3 ≤ c.k) with he|he
  · exact tiny h hc he
  exact combined he hb ht (factor_left h hc hj hne he)

end Patterns.Weighted.Recovery
