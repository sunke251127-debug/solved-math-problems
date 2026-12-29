import Patterns.AxisFlowUlcQuadratic

/-!
# The exact saving in the sum over lengths

The lower bound for Y uses (s−1)/s without replacing it by a
fixed fraction. The common evaluation length is still allowed to
be zero.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length

variable {p k s n a b i j q w u v t d r M N : ℕ}
  {z x y A B C D E L R X Y : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

theorem sharp_saved (hs : 4 ≤ s) (hX : 0 ≤ X)
    (hY : ((s:ℝ)-1)*x^2*X ≤ (s:ℝ)*Y) (hA : 28/75*B^2*D^2 ≤ A) :
    hitSave s*B^2*(D*x^2)^2*X ≤ A*(x^2*Y) := by
  have hp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hh : 0 ≤ (s:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ s by omega))
  have hn : 0 ≤ Y := nonneg_of_mul_nonneg_right (le_trans (by positivity) hY) hp
  have h1 := mul_le_mul_of_nonneg_right hA (show 0 ≤ (s:ℝ)*(x^2*Y) by positivity)
  have h2 := mul_le_mul_of_nonneg_left hY (show 0 ≤ B^2*D^2*x^2 by positivity)
  unfold hitSave
  field_simp
  linarith only [h1,h2]

theorem HitBase.sharp_sum (h : HitBase f) (s d t : ℕ) :
    let u := pileRatio f (s+4) t
    let v := 1-u
    let Z := hitWedge d ⊛ hitPile f (s+2)
    ((s:ℝ)+2)*(prior Z (d+t)-u*Z (d+t)) +
      hitSave (s+4)*((d:ℝ)+2)^2*((d:ℝ)*v^2)^2*hitPile f (s+4) t ≤
      (2*u*v+(d:ℝ)*v^2)*Z (d+t) := by
  intro u v Z
  have he : (((s+4:ℕ):ℝ)-1)*v^2*hitPile f (s+4) t ≤
      ((s+4:ℕ):ℝ)*hitPile f (s+2) t := by
    have hh := h.two_floor (s+2) t
    push_cast at hh ⊢
    unfold v u
    linarith! only [hh]
  have hh := sharp_saved (by omega : 4 ≤ s+4) (h.pile (s+4) t).le he (wedge_sum_floor d t)
  exact le_trans (add_le_add le_rfl hh) (h.wedge_sum d s t)

end Patterns.Weighted.AxisFlow
