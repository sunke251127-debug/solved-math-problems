import Patterns.LengthClosure

/-! Splitting one part into two. The number of interior cut positions
in a part of size i is i-1. Weighting both possible increments by
their old lengths accounts exactly for the new cut positions. -/

noncomputable section
namespace Patterns.Length
open Finset Conv
local infixr:67 " ⊛ " => convolve

def reserve (s : ℕ) (f : Coeffs) (i : ℕ) := ((i:ℝ)-s)*f i

theorem reserve_product (s t : ℕ) (f g : Coeffs) :
    reserve (s+t) (f ⊛ g) = reserve s f ⊛ g + f ⊛ reserve t g := by
  funext n
  simp only [reserve,convolve,Pi.add_apply,mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rw [Nat.cast_sub (by have := mem_range.mp hi; omega : i ≤ n),Nat.cast_add]
  ring

variable {f g m : Coeffs}

private theorem increment (hf : Kernel f) (hg : Kernel g) (n : ℕ)
    (hr : Coeffs) (h : ∀ i, i ≤ n → f i*hr (n+1) ≤ f (i+1)*hr n) :
    (moment f ⊛ g) n * hr (n+1) ≤ (reserve 1 f ⊛ g) (n+1) * hr n := by
  unfold convolve
  rw [sum_range_succ' _ (n+1)]
  simp only [reserve,hf.zero,mul_zero,zero_mul,add_zero,Nat.succ_sub_succ_eq_sub,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right,sum_mul,moment]
  refine sum_le_sum fun i hi => ?_
  have := mul_le_mul_of_nonneg_left (h i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (hg.nn (n-i)))
  linarith only [this]

theorem Precedes.split_step (h : Precedes g m) (hg : Kernel g) (hm : Kernel m)
    (n : ℕ) :
    reserve 1 g (n+1) * (m ⊛ g) n ≤ reserve 1 g n * (m ⊛ g) (n+1) := by
  have ha := increment hm hg n g (fun i hi => h.cross hg hm i n 1 hi)
  have hb := increment hg hm n g (fun i hi => hg.cross i n 1 hi)
  rw [comm (moment g),comm (reserve 1 g)] at hb
  have he := congrFun (moment_product m g) n
  have he' := congrFun (reserve_product 1 1 m g) (n+1)
  simp only [moment,reserve,Pi.add_apply,Nat.cast_add,Nat.cast_one] at he he' ⊢
  linarith only [ha,hb,congrArg (· * g (n+1)) he,congrArg (· * g n) he']

theorem Precedes.split (h : Precedes g m) (hg : Kernel g) (hm : Kernel m) :
    Precedes (reserve 1 g) (m ⊛ g) := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have h0 : 0 ≤ reserve 1 g i := by
      by_cases he : i=0
      · simp [reserve,he,hg.zero]
      · exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ i by omega))) (hg.nn i)
    have h1 := mul_nonneg h0 ((hm.product hg).nn (j+1))
    by_cases hp : 0 < (m ⊛ g) i
    · by_cases hq : 0 < g (j+1)
      · obtain ⟨a,b,he,ha,hb⟩ := (convolve_pos_iff hm.nn hg.nn).mp hp
        have ha' := hm.start ha
        have hb' := hg.start hb
        have hr : 0 < reserve 1 g j :=
          mul_pos (sub_pos.mpr (by exact_mod_cast (show 1 < j by omega)))
            (hg.between hb hq (by omega) (by omega))
        have hc := pos_of_mul_pos_right ((mul_pos hr hp).trans_le ih) h0
        apply le_of_mul_le_mul_right _ hc
        linarith only [mul_le_mul_of_nonneg_right (h.split_step hg hm j) hp.le,
          mul_le_mul_of_nonneg_right ih ((hm.product hg).nn (j+1))]
      · rwa [reserve,le_antisymm (le_of_not_gt hq) (hg.nn _),mul_zero,zero_mul]
    · rwa [le_antisymm (le_of_not_gt hp) ((hm.product hg).nn i),mul_zero]

end Patterns.Length
