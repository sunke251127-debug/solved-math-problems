import Patterns.AxisFlowWaveCenter
import Patterns.AxisFlowWaveRoots

/-!
# The two roots at the positive radius

The positive root and its negative companion
are distinct. Their modulus ratio depends only
on the fraction of ordinary slots.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Density

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveSmall (p : ℕ) (z x : ℝ) := (Density.words p x-Density.gap p z x)/2

def waveRatio (e : ℝ) := (1-e)/(1+e)

theorem wave_real_pair (p : ℕ) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    arcStep p x = (Density.root p z x:ℂ)+waveSmall p z x ∧
      (z:ℂ)*(x:ℂ)^p = -((Density.root p z x:ℂ)*waveSmall p z x) := by
  have hs : Density.words p x = Density.root p z x+waveSmall p z x := by unfold Density.root waveSmall; ring
  have ht : z*x^p = -(Density.root p z x*waveSmall p z x) := by
    unfold Density.root waveSmall
    linarith only [saddle_identity p hx hz]
  rw [arc_step_real p x hu]
  exact ⟨by exact_mod_cast hs,by exact_mod_cast ht⟩

theorem wave_real_diff (p : ℕ) (x z : ℝ) :
    (Density.root p z x:ℂ)-waveSmall p z x = (Density.gap p z x:ℂ) := by
  rw [← Complex.ofReal_sub]
  congr 1
  unfold Density.root waveSmall
  ring

theorem wave_real_ratio (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    waveSmall p z x = -waveRatio (Density.share p x z)*Density.root p z x := by
  have hg : 0 < Density.gap p z x := Density.gap_pos hx hz
  have he := (Density.share_bounds hp hx hu hz).1
  have ht : 0 < 1+Density.share p x z := by positivity
  unfold waveRatio
  rw [neg_mul,div_mul_eq_mul_div,eq_neg_iff_add_eq_zero]
  have hw : Density.share p x z*Density.gap p z x = Density.words p x :=
    div_mul_cancel₀ _ hg.ne'
  unfold waveSmall Density.root
  field_simp
  linarith only [hw]

theorem wave_ratio_range (he : 0 < x) (hu : x < 1) :
    0 < waveRatio x ∧ waveRatio x < 1 := by
  unfold waveRatio
  exact ⟨div_pos (sub_pos.mpr hu) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith only [he])⟩

end Patterns.Weighted.AxisFlow
