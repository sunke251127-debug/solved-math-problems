import Patterns.AxisFlowRowRateBatch

/-!
# Even and odd unmarked paths at the prescribed rate

If one spectral factor remains after forming four-slot
blocks, choose a small one before ordering the others.
This requires no restriction on the path length.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer PathSpectrum

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

theorem RateTable.even (ht : RateTable b) (hp : 5 ≤ p) (hz : 0 ≤ z) (hu : z ≤ (b:ℝ))
    (n : ℕ) :
    Smooth (unmarked p z (2*n)) ∧ Condition (b*(2*n)) (unmarked p z (2*n)) := by
  by_cases he : n%2=0
  · obtain ⟨w,hw,hl,hr⟩ := path_split (2*n)
    have ha : n=w.length := by omega
    subst n
    rw [unmarked,hr,batch_eq]
    exact ht.batch_even hp hz hu hw he
  obtain ⟨a,w,ha,hb,hw,hl,hr⟩ := even_split (show 0 < n by omega)
  have hy : a*z ≤ (b:ℝ) := by linarith only [mul_le_mul_of_nonneg_right hb hz,hu]
  rw [unmarked,hr,show n=(a::w).length by simp only [List.length_cons]; omega,
    batch_eq,Dimer.batch,List.length_cons]
  exact attach_rates (ht.small hp (mul_nonneg ha hz) hy)
    (ht.batch_even hp hz hu hw (by omega)) (by ring)

theorem RateTable.odd (ht : RateTable b) (hp : 5 ≤ p) (hz : 0 ≤ z) (hu : z ≤ (b:ℝ))
    (n : ℕ) :
    Smooth (unmarked p z (2*n+1)) ∧ Condition (b*(2*n+1)) (unmarked p z (2*n+1)) := by
  by_cases he : n%2=0
  · obtain ⟨w,hw,hl,hr⟩ := path_split (2*n+1)
    have ha : n=w.length := by omega
    subst n
    rw [unmarked,hr,batch_plus]
    exact attach_rates (ht.single p) (ht.batch_even hp hz hu hw he) (by ring)
  obtain ⟨a,w,ha,hb,hw,hl,hr⟩ := odd_split (show 0 < n by omega)
  rw [unmarked,hr,show n=(a::w).length by simp only [List.length_cons]; omega,
    batch_plus,Dimer.batch,← Length.assoc,List.length_cons]
  exact attach_rates (ht.triple hp (mul_nonneg ha hz) (mul_le_mul hb hu hz (by norm_num)))
    (ht.batch_even hp hz hu hw (by omega)) (by ring)

theorem RateTable.all (ht : RateTable b) (hp : 5 ≤ p) (hz : 0 ≤ z) (hu : z ≤ (b:ℝ)) :
    AtRate b p z := by
  intro i
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with h|h
  · rw [h]; exact ht.even hp hz hu _
  rw [h]; exact ht.odd hp hz hu _

end RowNewton

end Patterns.Weighted.AxisFlow
