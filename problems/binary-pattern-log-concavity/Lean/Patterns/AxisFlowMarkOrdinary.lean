import Patterns.AxisFlowMarkRatio

/-!
# The centered mark divided by the root difference

The mass in its linear term is the ordinary
variance times the fraction of ordinary tiles.
An error of order the angle squared suffices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

def markVar (p : ℕ) (x z : ℝ) := Density.share p x z*Density.variance p x

theorem mark_var_eq (p : ℕ) (x z : ℝ) :
    markVar p x z=tileWeight p x/Density.gap p z x := by
  unfold markVar Density.share tileWeight Density.gap
  ring

theorem PhysicalPair.mark (h : PhysicalPair p x z t U V) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (hd : 0 < saddleLoss p x)
    (ht : (p:ℝ)*|t| ≤ 2) :
    MarkControl t (waveJ p x (arcPoint x t)/(U-V))
      (saddleTilt p x*markVar p x z) (2*|saddleTilt p x| * markVar p x z)
      (3*|saddleTilt p x| * p*markVar p x z) := by
  obtain ⟨ha,hb⟩ := h.inverse hp hx hu hz ht
  have hh := ((tile_control hp hx hu hd t).factor ha (by positivity) hb).scale
    (saddleTilt p x/Density.gap p z x)
  have hg := Density.gap_pos (p:=p) hx hz
  have hm := Complex.ofReal_ne_zero.mpr hg.ne'
  rw [tile_mark,mark_var_eq]
  rw [abs_div,abs_of_pos hg,Complex.ofReal_div] at hh
  have he : ∀ Y : ℂ, (saddleTilt p x:ℂ)/Density.gap p z x*
      ((Density.gap p z x:ℂ)/(U-V)*Y) = (saddleTilt p x:ℂ)*Y/(U-V) := by
    intro Y
    rw [← mul_assoc,div_mul_div_cancel₀ hm]
    ring
  rw [he] at hh
  convert hh using 1 <;> ring

end Patterns.Weighted.AxisFlow
