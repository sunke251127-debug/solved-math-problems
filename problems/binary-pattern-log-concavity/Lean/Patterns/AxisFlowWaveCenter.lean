import Patterns.AxisFlowWaveStep

/-!
# The centered ordinary-step polynomial

The common rate makes the residual mark vanish
exactly at the saddle. At other radii use the
difference of two means times the ordinary weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveRate (p : ℕ) (x : ℝ) := saddleTilt p x*(1+Density.mean p x)

def waveJ (p : ℕ) (x : ℝ) (X : ℂ) :=
  (saddleTilt p x:ℂ)*arcCost p X-(waveRate p x:ℂ)*arcStep p X

def waveG (X : ℂ) := X/(1-X)

theorem wave_rate (hd : 0 < saddleLoss p x) :
    2*waveRate p x = 1+saddleTilt p x*p := by
  have h := saddle_tilt hd
  unfold saddleLoss Density.cost at h
  unfold waveRate
  linarith only [h]

theorem wave_rate_cast (hd : 0 < saddleLoss p x) :
    2*(waveRate p x:ℂ) = 1+(saddleTilt p x:ℂ)*p := by
  exact_mod_cast wave_rate hd

theorem wave_j_real (hp : 0 < p) (hu : 0 < u) (hv : u < 1) (x : ℝ) :
    waveJ p x u =
      (↑(saddleTilt p x*(Density.mean p u-Density.mean p x)*Density.words p u):ℂ) := by
  rw [waveJ,arc_cost_real hp hu hv,arc_step_real p u hv,waveRate]
  push_cast
  ring

theorem wave_j_zero (hp : 0 < p) (hx : 0 < x) (hu : x < 1) :
    waveJ p x x = 0 := by
  rw [wave_j_real hp hx hu,sub_self,mul_zero,zero_mul,Complex.ofReal_zero]

theorem wave_g_real (x : ℝ) :
    waveG x = (Density.geom x:ℂ) := by simp [waveG,Density.geom]

end Patterns.Weighted.AxisFlow
