import Patterns.AxisFlowTransportWedgeMass

/-!
# Lower bound from the symmetric correction

The reflected sum may be longer than the convolution. The delayed
terms beyond the convolution index vanish by the zero extension.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem lag_sum_below (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (t d : ℕ) :
    ∑ i ∈ range d, f i*hitLag i g t ≤ (f ⊛ g) t := by
  simp only [convolve,hitLag,mul_ite,mul_zero,← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
  intro i _ _
  exact mul_nonneg (hf _) (hg _)

theorem HitBase.correction (hf : HitBase f) (d s t : ℕ) :
    ((d:ℝ)+2)^2*(((d:ℝ)+2)^2-1)/12*hitPile f (s+2) t ≤
      (hitWedge d ⊛ hitPile f (s+2)) (d+t) := by
  rw [← wedge_mass]
  exact (hf.pile_pair_sum d s t).trans
    (lag_sum_below (wedge_nn d) (fun i => (hf.pile (s+2) i).le) _ _)

theorem HitBase.shift_floor (hf : HitBase f) (d s t : ℕ) :
    let u := pileRatio f (s+4) t
    let Y := hitPile f (s+4)
    ((d:ℝ)+2)^2*(u*Y t)+
      ((d:ℝ)+2)^2*(((d:ℝ)+2)^2-1)/12*hitPile f (s+2) t ≤
        (hitSquare d ⊛ Y) (d+t) := by
  dsimp only
  have he := square_at f d (s+2) t
  rw [show s+2+2=s+4 by omega] at he
  rw [he,hf.ratio_mul]
  exact add_le_add le_rfl (hf.correction d s t)

end Patterns.Weighted.AxisFlow
