import Patterns.AxisFlowUlcAll

/-!
# Likelihood-ratio order after adding length factors

All arrays are indexed by nonnegative lengths. Shifts have a zero
prefix, so the comparison also covers coefficients before either
support has started.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem lag_precedes (hf : Precedes f g) (d : ℕ) :
    Precedes (hitLag d f) (hitLag d g) := by
  intro i j hij
  by_cases hd : d ≤ i
  · simp only [hitLag,if_pos hd,if_pos (hd.trans hij)]
    exact hf _ _ (by omega)
  simp [hitLag,hd]

theorem lag_nn (hf : ∀ i, 0 ≤ f i) (d i : ℕ) : 0 ≤ hitLag d f i := by
  unfold hitLag
  split
  · exact hf _
  exact le_rfl

theorem point_before (hg : ∀ i, 0 ≤ g i) : Precedes Conv.point g := by
  intro i j hij
  by_cases h0 : j=0
  · have hi : i=0 := by omega
    rw [hi,h0]
  rw [Conv.point,if_neg h0,zero_mul]
  exact mul_nonneg (by unfold Conv.point; split <;> norm_num) (hg _)

theorem HitBase.before (hf : HitBase f) (hg : ∀ i, 0 ≤ g i) : Precedes f (g ⊛ f) := by
  have he := hf.keep (point_before hg)
  rwa [Length.comm Conv.point,convolve_point] at he

theorem boxes_base (hp : 1 ≤ p) (s q : ℕ) : HitBase (boxes p s q) := by
  rw [← power_pile]
  exact (power_base hp q).smooth s

theorem power_boxes (p s q d : ℕ) :
    hitPower p d ⊛ boxes p s q = boxes p s (q+d) := by
  induction d with
  | zero => rw [hitPower,Length.comm,convolve_point,Nat.add_zero]
  | succ d ih =>
    rw [hitPower,Length.assoc,ih] <;> rfl

end Patterns.Weighted.AxisFlow
