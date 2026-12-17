import Patterns.FourBin
import Patterns.FourLead

/-! Control both tails of the tested mass L. The upper deficit is
bounded by summing the loss at each possible delay. -/

noncomputable section
namespace Patterns.Four
open Finset Conv Polynomial

open EdgePath.Law

namespace Site
variable (a : Site) (w : Law)

def L := w.entry a.n (a.r w) a.s/a.F

theorem LF : a.L w*a.F=w.entry a.n (a.r w) a.s := div_mul_cancel₀ _ a.F_pos.ne'

theorem lower (hr : 1 ≤ a.r w) : w.lead a.j+a.q*w.next a.j ≤ a.L w := by
  apply le_of_mul_le_mul_right _ a.F_pos
  rw [LF,add_mul,mul_comm a.q,mul_assoc,a.qF]
  let T : Finset ℕ := {a.j,a.j+1}
  have ht : T ⊆ range (2*a.r w+1) := by
    have hj : a.j ≤ a.r w := by unfold r; omega
    intro i hi
    simp only [T,mem_insert,mem_singleton] at hi
    rw [mem_range]
    omega
  have hl := sum_le_sum_of_subset_of_nonneg (f:=fun i => w.tile (a.r w) i*a.f i) ht
    (fun i _ _ => mul_nonneg (w.tile_nn _ i) (test_nn _ _ _))
  unfold T at hl
  rw [sum_pair (by omega : a.j ≠ a.j+1)] at hl
  exact hl

theorem one_le (hr : 1 ≤ a.r w) : 1 ≤ a.L w :=
  (w.lead_ge a.j).trans ((le_add_of_nonneg_right
    (mul_nonneg a.q_nn (w.next_nn _))).trans (a.lower w hr))

theorem upper : a.L w ≤ w.total (a.r w) := by
  apply le_of_mul_le_mul_right _ a.F_pos
  rw [LF]
  exact w.value_upper (test_anti _ _) _

theorem delta : a.D*(a.F-a.f (a.j+1))=a.s*a.F := by
  linarith only [congrArg (fun x => x*a.D) a.qF,congrArg (fun x => x*a.F) a.qD,
    congrArg (fun x => x*a.F) a.D_eq]

theorem loss : a.D*(w.total (a.r w)-a.L w) ≤ w.total (a.r w)*a.s*((a.j:ℝ)+2) := by
  apply le_of_mul_le_mul_right _ a.F_pos
  rw [mul_assoc,sub_mul,LF,Law.entry,Law.total,Law.value,Law.value,sum_mul,
    ← sum_sub_distrib,mul_sum,sum_mul,sum_mul,sum_mul]
  apply sum_le_sum
  intro i hi
  simp only [mem_range] at hi
  simp only [mul_one]
  by_cases hj : i < a.j
  · rw [w.off (j:=a.r w) (.inl (by unfold r; omega))]
    simp
  have hl : ((i-a.j:ℕ):ℝ) ≤ (a.j:ℝ)+2 := by
    have : i-a.j ≤ a.j+2 := by
      unfold r at hi
      cases he : w.e <;> simp [he] at hi <;> omega
    exact_mod_cast this
  have hm := test_loss a.n a.s a.j (i-a.j)
  rw [Nat.add_sub_of_le (by omega : a.j ≤ i)] at hm
  have hu : a.F-test a.n a.s i ≤ ((a.j:ℝ)+2)*(a.F-a.f (a.j+1)) :=
    hm.trans (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (test_anti _ _ (by omega))))
  have hv := mul_le_mul_of_nonneg_left hu a.D_pos.le
  rw [mul_left_comm a.D ((a.j:ℝ)+2),delta] at hv
  linarith only [mul_le_mul_of_nonneg_left hv (w.tile_nn (a.r w) i)]

end Site

end Patterns.Four
