import Patterns.AxisFlowMarkAmplitude

/-!
# A common amplitude before taking score differences

The displacement factor uses the width times the
angle and the square root of the number of slots.
The same quantity controls the rate increment.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

def markWidth (c : Center) (t : ℝ) := saddleScale c*((c.p:ℝ)*|t|)

def markSize (c : Center) (z x t : ℝ) :=
  18*(waveSD c z x*t)^2+74+15*markWidth c t

theorem mark_width_nonneg (c : Center) (t : ℝ) : 0 ≤ markWidth c t :=
  mul_nonneg (saddle_scale_pos c).le (by positivity)

theorem mark_size (c : Center) (z x t : ℝ) :
    18*(waveSD c z x*t)^2+74 ≤ markSize c z x t ∧ 15*markWidth c t ≤ markSize c z x t :=
  ⟨le_add_of_nonneg_right (mul_nonneg (by norm_num) (mark_width_nonneg _ _)),
    le_add_of_nonneg_left (by positivity)⟩

theorem SaddlePoint.mode_size (h : SaddlePoint c z x) (hr : h.range)
    (ht : (c.p:ℝ)*|t| ≤ 2) (hh : PhysicalPair c.p x z t U V)
    (d : ArcSide) (m : WaveMode) :
    let K := markSize c z x t*(Density.root c.p z x+boundary c)
    ‖m.level d c z x (arcPoint x t) (U-V) U‖ ≤ K ∧
    saddleScale c*‖m.step c x (arcPoint x t) (U-V) U‖ ≤ K := by
  have ha := hh.bound (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hb : ‖U+(boundary c:ℂ)‖ ≤ Density.root c.p z x+boundary c := by
    simpa only [Complex.norm_natCast] using
      (norm_add_le U (boundary c:ℂ)).trans (add_le_add ha le_rfl)
  obtain ⟨hl,hw⟩ := mark_size c z x t
  have hp := wave_root_pos (show 0 < c.p from c.hp) h.center.1.1 h.center.1.2 h.weight
  have hy := mark_width_nonneg c t
  have hs := saddle_scale_pos c
  have hi : 1 ≤ markSize c z x t := by linarith only [hl,sq_nonneg (waveSD c z x*t)]
  have hj := zero_lt_one.trans_le hi
  dsimp only
  cases m with
  | count =>
    rw [WaveMode.level,WaveMode.step,norm_zero,mul_zero]
    exact ⟨hb.trans (le_mul_of_one_le_left (by positivity) hi),by positivity⟩
  | move =>
    rw [WaveMode.level,WaveMode.step,norm_zero,mul_zero,norm_mul]
    refine ⟨mul_le_mul ?_ hb (norm_nonneg _) hj.le,by positivity⟩
    rw [waveMove,norm_mul,Complex.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (mark_move d h.center.1.1 t) (by positivity)).trans
    rw [show (c.p:ℝ)*saddleScale c*|t|=markWidth c t by unfold markWidth; ring]
    linarith only [hy,hw]
  | rate =>
    rw [WaveMode.level,WaveMode.step,norm_mul,← mul_assoc]
    refine ⟨(h.amplitude_bound hr ht hh d).trans
      (mul_le_mul_of_nonneg_right hl (by positivity)),mul_le_mul ?_ hb (norm_nonneg _) hj.le⟩
    apply (mul_le_mul_of_nonneg_left (h.line_control hr ht hh).size hs.le).trans
    exact le_trans (le_of_eq (by unfold markWidth; ring)) hw

end Patterns.Weighted.AxisFlow
