import Patterns.SmallSignConstant
import Patterns.RatioSupport

/-!
# The highest coefficient and its exact support

The last convolution has a single possible pair in each
parity. A negative coefficient at the nominal last index
forces full degree at the middle row.
-/

noncomputable section
namespace Patterns.Weighted.SmallSign
open Axis Joint DimerSign

variable {c : Center} {k m : ℕ}

def Active (c : Center) :=
  ∃ m : ℕ, R c=2*m+1 ∧
    c.k+1+degreeShift c+(R c+1)+(c.p-2)*(m+1)+boundary c ≤ c.n

theorem nominal (c : Center) (h : k+rowShift c ≤ 2*m+1) : Space.atMost c k m := by
  intro i hi
  rw [Space.coeff,Space.term_over (by omega : k+rowShift c < 2*i)]

theorem even_high (he : R c=2*m) : 0 ≤ det c (R c) := by
  have hk := c.hk
  have hr : c.k+rowShift c=2*m := he
  have hl := entries (nominal c (k:=c.k-1) (m:=m-1) (by omega))
  have hm := entries (nominal c (k:=c.k) (m:=m) (by omega))
  have hu := entries (nominal c (k:=c.k+1) (m:=m) (by omega))
  rw [det,last_product hm hm (by omega : ((R c):ℤ)=m+(m:ℤ)),
    after_product hl hu (by omega : ((m-1:ℕ):ℤ)+m < R c),sub_zero]
  exact mul_self_nonneg _

theorem odd_high (he : R c=2*m+1) :
    det c (R c) = -(Space.coeff c (c.k-1) m * Space.coeff c (c.k+1) (m+1)) := by
  have hr : c.k+rowShift c=2*m+1 := he
  have hl := entries (nominal c (k:=c.k-1) (m:=m) (by omega))
  have hm := entries (nominal c (k:=c.k) (m:=m) (by omega))
  have hu := entries (nominal c (k:=c.k+1) (m:=m+1) (by omega))
  rw [det,after_product hm hm (by omega : (m:ℤ)+m < R c),
    last_product hl hu (by omega : ((R c):ℤ)=m+((m+1:ℕ):ℤ)),
    entry_nat,entry_nat,zero_sub]

theorem right_iff (hp : 2 ≤ c.p) (he : R c=2*m+1) :
    0 < Space.coeff c (c.k+1) (m+1) ↔
      c.k+1+degreeShift c+(R c+1)+(c.p-2)*(m+1)+boundary c ≤ c.n := by
  have hr : c.k+rowShift c=2*m+1 := he
  rw [Space.coeff_iff c hp,if_pos (by omega),show c.k+1+rowShift c=R c+1 by omega]
  omega

theorem left_pos (hp : 2 ≤ c.p) (he : R c=2*m+1)
    (hn : c.k+1+degreeShift c+(R c+1)+(c.p-2)*(m+1)+boundary c ≤ c.n) :
    0 < Space.coeff c (c.k-1) m := by
  have hk := c.hk
  have hr : c.k+rowShift c=2*m+1 := he
  rw [Space.coeff_iff c hp,if_pos (by omega)]
  rw [Nat.mul_succ (c.p-2)] at hn
  omega

theorem high_iff (hp : 2 ≤ c.p) : det c (R c) < 0 ↔ Active c := by
  constructor
  · intro h
    rcases (by omega : R c=2*(R c/2) ∨ R c=2*(R c/2)+1) with he|he
    · exact ((even_high he).not_gt h).elim
    rw [odd_high he,neg_lt_zero] at h
    refine ⟨_,he,(right_iff hp he).mp ?_⟩
    exact pos_of_mul_pos_right h (Space.term_nn _ _ _ _ _ _ _)
  rintro ⟨m,he,hn⟩
  rw [odd_high he]
  exact neg_neg_of_pos (mul_pos (left_pos hp he hn) ((right_iff hp he).mpr hn))

theorem Active.full (h : Active c) (hp : 2 ≤ c.p) : Ratio.needed c ≤ c.n := by
  obtain ⟨m,he,hn⟩ := h
  have hr : c.k+rowShift c=2*m+1 := he
  rw [Ratio.needed,hr,show (2*m+1)/2=m by omega]
  rw [Nat.mul_succ (c.p-2)] at hn
  have h₀ : m*c.p = 2*m+(c.p-2)*m := by
    rw [← Nat.add_mul,Nat.add_sub_of_le hp,Nat.mul_comm]
  have ho : offset c ≤ 1 := by unfold offset; split <;> omega
  split <;> omega

end Patterns.Weighted.SmallSign
