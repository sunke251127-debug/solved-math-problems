import Patterns.LengthRigidity

/-! When the first weight is positive, any visible bend gives a
strict finite inequality, even when the last column vanishes. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

variable {m : Coeffs} {n s : ℕ}

private theorem strict_average (hm : Kernel m) (h : 0 < m 1)
    (hs : 1 ≤ s) (hn : s+2 ≤ n) (hb : Bend m s (n-1)) :
    parts m (s+2) n * reserve s (parts m s) n <
      parts m (s+1) n * (m ⊛ reserve s (parts m s)) n := by
  change (∑ i ∈ range (n+1), m i * parts m (s+1) (n-i)) * _ <
    _ * (∑ i ∈ range (n+1), m i * reserve s (parts m s) (n-i))
  rw [sum_mul,mul_sum]
  refine sum_lt_sum (fun i _ => ?_) ⟨1,mem_range.mpr (by omega),?_⟩
  · have hu := (hm.factors s hs).order (n-i) n (by omega)
    change reserve s _ n * parts m (s+1) (n-i) ≤ reserve s _ (n-i) * parts m (s+1) n at hu
    linarith only [mul_le_mul_of_nonneg_left hu (hm.nn i)]
  · unfold Bend at hb
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hb
    linarith only [mul_lt_mul_of_pos_left hb h]

theorem Kernel.strict_cross (hm : Kernel m) (h : 0 < m 1) (hs : 1 ≤ s)
    (hn : s+2 ≤ n) (hp : 0 < parts m s n) (hf : ¬GeometricThrough m (n+1-s)) :
    ((s:ℝ)+1)*(n-s)*parts m s n*parts m (s+2) n <
      (s:ℝ)*(n-s-1)*parts m (s+1) n^2 := by
  have hb := hm.bend h hs (n := n-1) (by omega)
    (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)]) (by rwa [show n-1+2-s=n+1-s by omega])
  have hh := strict_average hm h hs hn hb
  have he := congrFun (reserve_product 0 s m (parts m s)) n
  have hmom := (hm.factors s hs).inserted_mean n
  have hi := hm.next h hs hp (by omega : s+1 ≤ n) (by omega)
  have hr : reserve 0 m = moment m := by funext i; simp [reserve,moment]
  have hx : m ⊛ parts m s = parts m (s+1) := rfl
  rw [hr,hx,zero_add,Pi.add_apply,reserve] at he
  rw [hx] at hmom
  rw [reserve] at hh
  linarith only [mul_lt_mul_of_pos_left hh (show 0 < (s:ℝ)+1 by positivity),
    congrArg (· * ((s:ℝ)+1)*parts m (s+1) n) he,mul_le_mul_of_nonneg_left hmom hi.le]

theorem Kernel.parts_strict (hm : Kernel m) (h : 0 < m 1)
    (hs : 1 ≤ s) (hn : s+2 ≤ n) (hp : 0 < parts m (s+1) n)
    (hf : ¬GeometricThrough m (n+1-s)) :
    (n:ℝ)/((n:ℝ)-s) < ((s:ℝ)+1)*
      (1-parts m s n*parts m (s+2) n/parts m (s+1) n^2) := by
  have hd : 0 < (n:ℝ)-s := sub_pos.mpr (by exact_mod_cast (show s < n by omega))
  field_simp
  by_cases ht : 0 < parts m s n
  · linarith only [hm.strict_cross h hs hn ht hf]
  · rw [le_antisymm (le_of_not_gt ht) ((hm.factors s hs).reg.nn _)]
    have hh : 0 < (n:ℝ)-s-1 := by
      have he : (s:ℝ)+1 < n := by exact_mod_cast (show s+1 < n by omega)
      linarith only [he]
    have hz : 0 < (s:ℝ) := by exact_mod_cast hs
    linarith only [mul_pos (mul_pos hz hh) (pow_pos hp 2)]

end Patterns.Length
