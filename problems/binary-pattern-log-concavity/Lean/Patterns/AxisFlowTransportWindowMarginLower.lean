import Patterns.AxisFlowTransportWindowMargin

/-!
# Two simultaneous estimates fit the product gain

Translate the free order by four. After multiplying by the two
positive denominators each of the four differences is a quadratic
with positive coefficients.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {p k s n a b i j q w u v t d r m l e h M N : ℕ} {c : Center}
  {z x y A B C D E L R X Y U V : ℝ} {f g F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

set_option maxHeartbeats 800000 in
theorem window_margin_lower (hp : 5 ≤ p) (hu : p ≤ 8) (hs : 4 ≤ s) :
    2/((p:ℝ)-1)+2*((s:ℝ)-1)/(((s:ℝ)+1)*(p+1)) ≤ windowMargin p s := by
  have hs' : (4:ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨u,hv,he⟩ : ∃ u : ℝ, 0 ≤ u ∧ (s:ℝ)=4+u := ⟨(s:ℝ)-4,by linarith,by ring⟩
  rw [windowMargin,windowGain,he,show (4:ℝ)+u-1=3+u by ring]
  rcases (show p=5 ∨ p=6 ∨ p=7 ∨ p=8 by omega) with e|e|e|e <;> subst p <;>
    norm_num [windowCost] <;> field_simp <;> rw [← sub_nonneg] <;> ring_nf <;> positivity

end Patterns.Weighted.AxisFlow
