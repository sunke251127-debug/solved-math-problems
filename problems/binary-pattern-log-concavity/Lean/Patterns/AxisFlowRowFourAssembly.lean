import Patterns.AxisFlowRowChunks

/-!
# The unmarked path at width four

An odd number of spectral factors leaves one outside
the four-slot blocks. Use it with the single tile on
an odd path. On an even path choose a small factor.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer PathSpectrum

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem even_path (hz : 0 ≤ z) (hu : z ≤ 16/5) (n : ℕ) :
    Budget (cost (2*n)) (unmarked 4 z (2*n)) := by
  by_cases he : n%2=0
  · obtain ⟨w,hw,hl,hr⟩ := path_split (2*n)
    have ha : n=w.length := by omega
    subst n
    rw [unmarked,hr,batch_eq,show cost (2*w.length)=4*w.length-1 by
      unfold cost; split <;> omega]
    exact even_batch hz hu hw he
  obtain ⟨a,w,ha,hb,hw,hl,hr⟩ := even_split (show 0 < n by omega)
  have hx := mul_nonneg ha hz
  have hy : a*z ≤ 4 := by linarith only [mul_le_mul_of_nonneg_right hb hz,hu]
  rw [unmarked,hr,show n=(a::w).length by simp only [List.length_cons]; omega,
    batch_eq,Dimer.batch]
  apply (short_block hx hy).attach (even_batch hz hu hw (by omega))
  simp only [List.length_cons,cost]
  split <;> omega

theorem odd_batch (hz : 0 ≤ z) (hu : z ≤ 16/5) {w : List ℝ} (hw : InRange w) :
    Budget (cost (2*w.length+1)) (Avoid.step 4 ⊛ Dimer.batch 4 z w) := by
  by_cases he : w.length%2=0
  · have ht : Block 2 (Avoid.step 4) := ⟨step_kernel _,four_condition⟩
    apply ht.attach (even_batch hz hu hw he)
    unfold cost
    split <;> omega
  cases w with
  | nil => simp at he
  | cons a w =>
    have ha := scaled_weight hz hu (hw a (by simp))
    have ht : InRange w := fun c hc => hw c (List.mem_cons_of_mem _ hc)
    rw [List.length_cons] at he ⊢
    rw [Dimer.batch,← Length.assoc]
    apply (triple_block ha.1 ha.2).attach (even_batch hz hu ht (by omega))
    unfold cost
    split <;> omega

theorem four_certified (hz : 0 ≤ z) (hu : z ≤ 16/5) : Certified 4 z := by
  intro n
  obtain ⟨w,hw,hl,hr⟩ := path_split n
  rcases (show n=2*w.length ∨ n=2*w.length+1 by omega) with h|h
  · rw [h]
    exact even_path hz hu _
  subst n
  rw [unmarked,hr,batch_plus]
  exact odd_batch hz hu hw

end RowNewton

end Patterns.Weighted.AxisFlow
