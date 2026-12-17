import Patterns.LengthBend

/-! Strict comparison survives convolution. At an upper cutoff,
the last nonzero weight supplies the other endpoint minor. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {n s : ℕ}

private theorem lift_bend (hm : Kernel m) (hs : 1 ≤ s) {a : ℕ} (ha : a ≤ n)
    (hu : reserve s (parts m s) n * parts m (s+1) a <
      reserve s (parts m s) a * parts m (s+1) n)
    (hv : 0 < m (n-a)*m 1) :
    Bend m (s+1) n := by
  have hp := hm.factors s hs
  have ht := hp.order.product_strict hm (Nat.le_succ n) (by omega : a ≤ n+1)
    (Nat.le_succ n) hu (by simpa [hm.zero] using hv)
  have hu' : Precedes m m := by intro i j _; rw [mul_comm]
  have hz := (hu'.split hm hm).product hp.reg
  rw [comm (reserve 1 m),assoc m m (parts m s)] at hz
  rw [comm (m ⊛ parts m s) m] at ht
  unfold Bend
  rw [show parts m (s+1+1) = m ⊛ m ⊛ parts m s by rfl,parts,comm m (parts m s),reserve_product,comm (parts m s) m,
    Pi.add_apply,Pi.add_apply,add_mul,add_mul]
  exact add_lt_add_of_lt_of_le ht (hz n (n+1) (by omega))

private theorem one_long (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    {b : ℕ} (hb : 0 < m b) : 0 < parts m s (b+s-1) := by
  have hu := hm.start hb
  induction s,hs using Nat.le_induction with
  | base => simpa [parts_one] using hb
  | succ s hs ih =>
    rw [show b+(s+1)-1=1+(b+s-1) by omega]
    exact hm.extend_one hs ih h

private theorem reserve_position (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    (hn : s+2 ≤ n) (hp : 0 < parts m (s+1) (n+1)) :
    ∃ a, s+1 ≤ a ∧ a ≤ n ∧ 0 < parts m s a ∧ 0 < m (n-a) := by
  obtain ⟨i,j,hij,hi,hj⟩ := (convolve_pos_iff hm.nn (hm.factors s hs).reg.nn).mp hp
  have hu := hm.start hi
  by_cases hh : s+1 ≤ n-i
  · exact ⟨n-i,hh,by omega,hm.down h hs hj (by omega) (by omega),
      by rwa [show n-(n-i)=i by omega]⟩
  · have hx := hm.between h hi (by omega : 1 ≤ 2) (by omega)
    refine ⟨s+1,by omega,by omega,?_,hm.between h hi (by omega) (by omega)⟩
    rw [show s+1 = 2+s-1 by omega]
    exact one_long hm h hs hx

theorem Kernel.bend (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    (hn : s+1 ≤ n) (hp : 0 < parts m s (n+1))
    (hf : ¬GeometricThrough m (n+2-s)) : Bend m s n := by
  induction s,hs using Nat.le_induction generalizing n with
  | base =>
    rw [parts_one] at hp
    exact hm.bend_one h hn hp (by simpa using hf)
  | succ s hs ih =>
    by_cases hx : 0 < parts m s n
    · have he := ih (n := n-1) (by omega) (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)])
        (by rwa [show n-1+2-s=n+2-(s+1) by omega])
      unfold Bend at he
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at he
      exact lift_bend hm hs (by omega : n-1 ≤ n) he (by
        rw [show n-(n-1)=1 by omega]; exact mul_pos h h)
    · obtain ⟨a,ha,hb,hc,hd⟩ := reserve_position hm h hs hn hp
      apply lift_bend hm hs hb _ (mul_pos hd h)
      rw [reserve,reserve,le_antisymm (le_of_not_gt hx) ((hm.factors s hs).reg.nn n),
        mul_zero,zero_mul]
      exact mul_pos (mul_pos (sub_pos.mpr (by exact_mod_cast (show s < a by omega))) hc)
        (hm.down h (by omega) hp (by omega) (by omega))

end Patterns.Length
