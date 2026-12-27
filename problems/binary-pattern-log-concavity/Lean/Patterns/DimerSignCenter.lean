import Patterns.DimerSignCrossing
import Patterns.DimerSignBalance
import Patterns.DimerSignOrder

/-!
# Order the slack weights on reflected pairs

Each index i is paired with c-i. The weight depends on this
unordered pair only. The new multiplicity can exceed the old
one only at weights no greater than those at a deficit.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {a h c i j : ℤ}

def factor (s : ℕ) (p c i : ℤ) := D s (p+i) * D s (p+(c-i))

def delta (a h c i : ℤ) := exchange a h i (c-i)

theorem factor_swap (s : ℕ) (p c i : ℤ) :
    factor s p c (c-i) = factor s p c i := by
  rw [factor,sub_sub_cancel,factor,mul_comm]

theorem factor_min (s : ℕ) (p c i : ℤ) :
    factor s p c (min i (c-i)) = factor s p c i := by
  rcases le_total i (c-i) with he|he
  · rw [min_eq_left he]
  rw [min_eq_right he,factor_swap]

theorem paired_min (a h c i : ℤ) :
    paired a h (min i (c-i)) (c-min i (c-i)) =
      delta a h c i + delta a h c (c-i) := by
  unfold paired delta
  rcases le_total i (c-i) with he|he
  · rw [min_eq_left he,sub_sub_cancel]
  rw [min_eq_right he,sub_sub_cancel,add_comm]

theorem factor_order (hh : h=0 ∨ h=1) (hc : c ≤ a)
    (hi : 0 < delta a h c i + delta a h c (c-i))
    (hj : delta a h c j + delta a h c (c-j) < 0)
    (s : ℕ) (p : ℤ) : factor s p c i ≤ factor s p c j := by
  rw [← paired_min] at hi hj
  let x := min i (c-i)
  let u := min j (c-j)
  have he : x ≤ u := by
    by_contra hw
    exact hj.not_ge (crossing hh (show x+(c-x)=u+(c-u) by omega)
      (by omega) (le_of_not_ge hw) (by unfold x; omega) hi)
  rw [← factor_min s p c i,← factor_min s p c j,factor,factor]
  apply balance <;> unfold x u at he <;> omega

theorem center_sum {S : Finset ℤ} (hh : h=0 ∨ h=1) (hc : c ≤ a)
    (hs : ∀ i ∈ S, c-i ∈ S) (ht : (∑ i ∈ S, delta a h c i) ≤ 0)
    (s : ℕ) (p : ℤ) :
    (∑ i ∈ S, delta a h c i * factor s p c i) ≤ 0 := by
  apply paired_sum (f:=factor s p c) c hs (fun _ _ => mul_nonneg (D_nonneg _ _) (D_nonneg _ _)) ht
  · exact factor_swap s p c
  exact fun _ _ _ _ hi hj => factor_order hh hc hi hj s p

end Patterns.Weighted.DimerSign
