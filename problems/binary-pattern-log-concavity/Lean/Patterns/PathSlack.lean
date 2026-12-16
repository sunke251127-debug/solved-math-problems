import Patterns.PathEven
import Patterns.CutoffTilings

/-! A two-term lower bound and a global union bound can be combined at
the same length. No division into short and long rows is needed. -/

noncomputable section
namespace Patterns.EdgePath
namespace Law
open Finset
variable (w : Law)

theorem tile_le_total (r i : ℕ) (hi : i ≤ r) : w.tile r i ≤ w.total r := by
  have hu := single_le_sum (f := fun j => w.tile r j * (1:ℝ))
    (s := range (r+1)) (fun j _ => mul_nonneg (w.tile_nn _ _) zero_le_one)
    (mem_range.mpr (show i < r+1 by omega))
  change w.tile r i*1 ≤ w.total r at hu
  rw [mul_one] at hu
  exact hu

theorem two_terms (h : ℕ) (f : ℕ → ℝ) (hn : ∀ i, 0 ≤ f i) :
    w.tile (2*h+3) (h+2)*f (h+2)+w.tile (2*h+3) (h+3)*f (h+3) ≤
      w.value (2*h+3) f := by
  have hsub : ({h+2, h+3}:Finset ℕ) ⊆ range (2*h+3+1) := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  have h₁ := sum_le_sum_of_subset_of_nonneg
    (f:=fun i => w.tile (2*h+3) i*f i) hsub
    (fun i _ _ => mul_nonneg (w.tile_nn _ _) (hn _))
  rw [sum_pair (by omega)] at h₁
  exact h₁

private theorem avoid (n s m i : ℕ) (hs : 1 ≤ s) (hm : m < n)
    (hi : m ≤ i) (hin : i ≤ n) :
    test n s m - test n s i ≤ ((i-m:ℕ):ℝ)*(test n s m-test n s (m+1)) := by
  have hh := choose_avoid_union (n-m) s (i-m) hs (by omega)
  have he := Nat.choose_succ_left (n-(m+1)) s hs
  rw [show n-(m+1)+1=n-m by omega] at he
  rw [show n-m-(i-m)=n-i by omega, show n-m-1=n-(m+1) by omega] at hh
  have hh' : ((n-m).choose s:ℝ) ≤ (n-i).choose s+((i-m:ℕ):ℝ)*(n-(m+1)).choose (s-1) := by
    exact_mod_cast hh
  have he' : ((n-m).choose s:ℝ) =
      (↑((n-(m+1)).choose (s-1)):ℝ) + (n-(m+1)).choose s := by
    exact_mod_cast he
  unfold test
  nlinarith only [hh',congrArg (fun t : ℝ => ((i-m:ℕ):ℝ)*t) he']

theorem union_avoid (n h s : ℕ) (hs : 1 ≤ s) (hN : 2*h+3 ≤ n) :
    w.total (2*h+3)*test n s (h+2)-w.entry n (2*h+3) s ≤
      (w.total (2*h+3)-w.tile (2*h+3) (h+2))*((h:ℝ)+1)*
        (test n s (h+2)-test n s (h+3)) := by
  let f := fun i => test n s (h+2)-test n s i
  let t := ((h:ℝ)+1)*(test n s (h+2)-test n s (h+3))
  have ht (i : ℕ) (hi : h+2 < i) (hir : i ≤ 2*h+3) : f i ≤ t := by
    apply le_trans (avoid n s (h+2) i hs (by omega) hi.le (by omega))
    apply mul_le_mul_of_nonneg_right _
      (sub_nonneg.mpr (test_anti n s (show h+2 ≤ h+3 by omega)))
    exact_mod_cast (show i-(h+2) ≤ h+1 by omega)
  have h₁ := w.tail_upper (2*h+3) (h+2) (by omega) (by omega) f t ht
  have he : w.value (2*h+3) f =
      w.total (2*h+3)*test n s (h+2)-w.entry n (2*h+3) s := by
    simp only [value, f, total, entry, mul_sub, sum_sub_distrib, sum_mul, mul_one]
  rw [he] at h₁
  simp only [f,t,sub_self] at h₁
  linarith only [h₁]

end Law
end Patterns.EdgePath
