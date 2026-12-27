import Patterns.AxisFlowKernelPair

/-!
# Interior and endpoint estimates without a length reserve

The first p−1 offsets are symmetric. The unmatched
last offset costs at most one central difference times p.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {Z : ℝ} {p n i j a b c s d u v h l t : ℕ}

theorem base_interior (m : Model Z) (hp : 4 ≤ p) (n : ℕ) (hs : 1 ≤ s)
    (he : u+v=p) (hu : u ≤ v) (hv : v ≤ u+1) :
    ((p:ℝ)-1)*(tier m p n 0 (a+u) (s+2) + tier m p n 0 (a+v) (s+2)) +
      (p:ℝ)*(p-1)*(p-3)/12*tier m p n 0 (a+u+2) s ≤
    2*(∑ t ∈ range (p-1), tier m p n 0 (a+(t+1)) (s+2)) := by
  let f (t : ℕ) := tier m p n 0 (a+(t+1)) (s+2)
  have ht (t : ℕ) (h : t ∈ range (p-1)) :
      tier m p n 0 (a+u) (s+2) + tier m p n 0 (a+v) (s+2) +
        ((u:ℝ)-(t+1))*((v:ℝ)-(t+1))*tier m p n 0 (a+u+2) s ≤
      f t + f (p-1-1-t) := by
    have := mem_range.mp h
    have hh := base_symmetric (t:=t+1) (a:=a) m n hs he hu hv (by omega)
    rw [Nat.cast_succ,show p-(t+1)=p-1-1-t+1 by omega] at hh
    exact hh
  have hl := sum_le_sum ht
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_sub (by omega : 1 ≤ p),
    Nat.cast_one,← sum_mul,sum_add_distrib,sum_range_reflect f (p-1)] at hl
  have hm := base_nn m p n (a+u+2) s
  have hh := mul_le_mul_of_nonneg_right (displacement_sum hp he hu hv) hm
  change _ ≤ 2*(∑ t ∈ range (p-1), f t)
  linarith only [hl,hh]

theorem base_last (m : Model Z) (n s : ℕ) (he : u+v=p) (hu : u ≤ v) (hv : v ≤ u+1) :
    tier m p n 0 (a+u) (s+2) + tier m p n 0 (a+v) (s+2) ≤
      2*tier m p n 0 (a+p) (s+2) + (p:ℝ)*tier m p n 0 (a+u+1) (s+1) := by
  have hl := base_upper m p n (s+1) (by omega : a+u ≤ a+p)
  have hr := base_upper m p n (s+1) (by omega : a+v ≤ a+p)
  have hh : tier m p n 0 (a+v+1) (s+1) ≤ tier m p n 0 (a+u+1) (s+1) := by
    exact base_mono m p n (s+1) (by omega)
  have he' : (p:ℝ) = u+v := by exact_mod_cast he.symm
  push_cast at hl hr
  rw [he'] at hl hr ⊢
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) u)]

end Patterns.Weighted.AxisFlow
