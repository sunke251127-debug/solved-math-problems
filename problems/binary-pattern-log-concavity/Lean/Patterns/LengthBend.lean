import Patterns.LengthSupport

/-! A deviation from a geometric progression propagates strictly
when one part is split. Only lengths visible at the given total matter. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

def GeometricThrough (m : Coeffs) (b : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < b → m 1 * m (i+1) = m 2 * m i

def Bend (m : Coeffs) (s n : ℕ) : Prop :=
  reserve s (parts m s) (n+1) * parts m (s+1) n <
  reserve s (parts m s) n * parts m (s+1) (n+1)

variable {m : Coeffs} {n s : ℕ}

private theorem first_strict (hm : Kernel m) (h : 0 < m 1)
    (hn : 2 ≤ n) (hp : 0 < m (n+1)) (hf : ¬GeometricThrough m (n+1)) :
    m 1*m (n+1) < m 2*m n := by
  have hu := hm.between h hp (by omega : 1 ≤ n) (by omega)
  refine lt_of_le_of_ne (hm.cross 1 n 1 (by omega)) ?_
  intro he
  apply hf
  intro i hi hi'
  apply le_antisymm (hm.cross 1 i 1 hi)
  apply le_of_mul_le_mul_right _ hu
  linarith only [mul_le_mul_of_nonneg_left (hm.cross i n 1 (by omega)) h.le,
    congrArg (· * m i) he]

private theorem increment_strict (hm : Kernel m) (h : 0 < m 1)
    (hn : 2 ≤ n) (hp : 0 < m (n+1)) (hf : ¬GeometricThrough m (n+1)) :
    (moment m ⊛ m) n * m (n+1) < (reserve 1 m ⊛ m) (n+1) * m n := by
  unfold convolve
  rw [sum_range_succ' _ (n+1)]
  simp only [reserve,hm.zero,mul_zero,zero_mul,add_zero,Nat.succ_sub_succ_eq_sub,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right,sum_mul,moment]
  refine sum_lt_sum (fun i hi => ?_) ⟨1,mem_range.mpr (by omega),?_⟩
  · have ht := mul_le_mul_of_nonneg_left (hm.cross i n 1 (Nat.le_of_lt_succ (mem_range.mp hi)))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (hm.nn (n-i)))
    linarith only [ht]
  · have hu := hm.between h hp (by omega : 1 ≤ n-1) (by omega)
    have ht := mul_lt_mul_of_pos_right (first_strict hm h hn hp hf) hu
    rw [Nat.cast_one,show (1:ℕ)+1=2 by rfl]
    linarith only [ht]

theorem Kernel.bend_one (hm : Kernel m) (h : 0 < m 1)
    (hn : 2 ≤ n) (hp : 0 < m (n+1)) (hf : ¬GeometricThrough m (n+1)) :
    Bend m 1 n := by
  have ha := increment_strict hm h hn hp hf
  have he := congrFun (moment_product m m) n
  have he' := congrFun (reserve_product 1 1 m m) (n+1)
  rw [comm m (moment m)] at he
  rw [comm m (reserve 1 m)] at he'
  unfold Bend
  rw [parts_two,parts_one]
  simp only [moment,reserve,Pi.add_apply,Nat.cast_add,Nat.cast_one] at he he' ⊢
  linarith only [ha,congrArg (· * m (n+1)) he,congrArg (· * m n) he']

end Patterns.Length
