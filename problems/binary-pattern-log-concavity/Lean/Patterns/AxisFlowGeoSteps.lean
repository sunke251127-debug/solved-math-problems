import Patterns.AxisFlowGeoRatio

/-!
# A signed remainder at each width

The lower comparison is exact at widths one, two
and three. The upper comparison is exact at one
and two. After clearing the denominators, both
remainders are independent of the geometric ratio.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p i j s a n : ℕ} {P T u v w x y z q d r t g M : ℝ}

def smallNum (P T : ℝ) := 3*T^2+(P^2-1)
def bigDen (P T : ℝ) := 15*T^2+P^2-4
def bigNum (P T : ℝ) := T*bigDen P T+5*T*(P^2-1)

theorem block_upper_step (hp : 1 ≤ P) (ht : 1 < T) (hx : 0 < x)
    (h : (x+P*T)*y=(P+1)*(T*x+P)) (he : x*(3*T) ≤ smallNum P T) :
    y*(3*T) ≤ smallNum (P+1) T := by
  have hp' : 0 < P := by linarith
  have ht' : 0 < T := by linarith
  have ha : 0 ≤ P^2-1 := by nlinarith only [hp,sq_nonneg (P-1)]
  have hh := (block_mono hp' ht hx h _ _).mpr he
  have hc : 0 < smallNum P T+P*T*(3*T) := by unfold smallNum; positivity
  apply le_of_mul_le_mul_left _ hc
  unfold smallNum at *
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ 3*T by positivity),
    mul_nonneg ha (show 0 ≤ P*(P+2) by positivity)]

theorem block_lower_step (hp : 1 ≤ P) (hp' : P=1 ∨ 2 ≤ P)
    (ht : 1 < T) (hx : 0 < x) (h : (x+P*T)*y=(P+1)*(T*x+P))
    (he : bigNum P T ≤ x*bigDen P T) :
    bigNum (P+1) T ≤ y*bigDen (P+1) T := by
  have hp₀ : 0 < P := by linarith
  have ht' : 0 < T := by linarith
  have ht₁ : 1 ≤ T^2 := by nlinarith only [ht,sq_nonneg (T-1)]
  have ha : 0 ≤ P^2-1 := by nlinarith only [hp,sq_nonneg (P-1)]
  have hb : 0 < bigDen P T := by unfold bigDen; linarith only [ha,ht₁]
  have hd : 0 < bigDen (P+1) T := by unfold bigDen; linarith only [sq_nonneg (P+1),ht₁]
  have hh := (block_mono hp₀ ht hx h (-bigNum P T) (-bigDen P T)).mpr
    (by linarith only [he])
  have hc : 0 < bigNum P T+P*T*bigDen P T := by unfold bigNum; positivity
  have hk : 0 ≤ (P^2-1)*(P^2-4) := by
    rcases hp' with rfl|hl
    · norm_num
    exact mul_nonneg ha (by nlinarith only [hl,sq_nonneg (P-2)])
  have hr := mul_nonneg hk (show 0 ≤ P*(P+3) by positivity)
  apply le_of_mul_le_mul_left _ hc
  have hu := mul_le_mul_of_nonneg_right hh hd.le
  unfold bigNum bigDen at hu ⊢
  linarith only [hu,hr]

end Patterns.Weighted.AxisFlow
