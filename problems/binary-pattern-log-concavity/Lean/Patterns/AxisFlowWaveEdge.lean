import Patterns.AxisFlowWaveCenter
import Patterns.AxisFlowSaddlePanel

/-!
# Removing the offset of the positive root

The free geometric factor contributes one extra
site. The boundary at the front replaces an
ordinary weight, so its coefficient involves
the positive root plus the boundary weight.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Density

variable {p n s r a b i j m k : ℕ} {c : Center} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveEdge (c : Center) (z x : ℝ) :=
  waveRate c.p x*boundary c/(Density.root c.p z x+boundary c)

theorem wave_root_pos (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hz : 0 < z) :
    0 < Density.root p z x :=
  div_pos (add_pos (Density.words_pos hp hx hu) (Density.gap_pos hx hz)) (by norm_num)

theorem SaddlePoint.edge_eq (h : SaddlePoint c z x) :
    waveEdge c z x*(Density.root c.p z x+boundary c) = waveRate c.p x*boundary c := by
  have ht := wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  exact div_mul_cancel₀ _ (by positivity)

theorem SaddlePoint.edge_cast (h : SaddlePoint c z x) :
    (waveEdge c z x:ℂ)*((Density.root c.p z x:ℂ)+boundary c) = (waveRate c.p x:ℂ)*boundary c := by
  exact_mod_cast h.edge_eq

def waveDelta (x : ℝ) (X : ℂ) := waveG X-(Density.geom x:ℂ)

theorem wave_offset (hd : 0 < saddleLoss c.p x) (i : ℕ) (z : ℝ) (X : ℂ) :
    (saddleTilt c.p x:ℂ)*freeRate (i+degreeShift c) (offset c) X +
      (↑(i+rowShift c:ℕ):ℂ)*waveRate c.p x -
      (↑(saddleTilt c.p x*c.n+saddleOffset c z x+
        saddleRate c.p z (saddleTilt c.p x) x*i):ℂ) =
    (saddleTilt c.p x:ℂ)*(↑(i+degreeShift c:ℕ)+1:ℂ)*waveDelta x X+waveEdge c z x := by
  unfold saddleOffset waveEdge waveRate waveDelta waveG freeRate
  rw [saddle_level hd]
  push_cast
  simp only [div_eq_mul_inv]
  ring

end Patterns.Weighted.AxisFlow
