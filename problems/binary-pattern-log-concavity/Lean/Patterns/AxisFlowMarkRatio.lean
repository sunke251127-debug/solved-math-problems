import Patterns.AxisFlowMarkControl

/-!
# The gap in the denominator

The reciprocal gap is normalized by its exact value
at the positive saddle. The resulting factor has
modulus at most two.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

theorem PhysicalPair.inverse (h : PhysicalPair p x z t U V) (hp : 0 < p)
    (hx : 0 < x) (hu : x < 1) (hz : 0 < z) (ht : (p:ℝ)*|t| ≤ 2) :
    ‖(Density.gap p z x:ℂ)/(U-V)‖ ≤ 2 ∧
    ‖(Density.gap p z x:ℂ)/(U-V)-1‖ ≤ 2*(p:ℝ)*|t| := by
  have hd := h.gap hp hx hu hz ht
  have hg := Density.gap_pos (p:=p) hx hz
  have hn := (half_pos hg).trans_le hd
  constructor
  · rw [norm_div,Complex.norm_of_nonneg hg.le,div_le_iff₀ hn]
    linarith only [hd]
  rw [div_sub_one (norm_pos_iff.mp hn),norm_div,div_le_iff₀ hn,norm_sub_rev]
  linarith only [(h.near hp hx hu hz ht).2,
    mul_le_mul_of_nonneg_left (h.separated hp hx hu hz ht) (by positivity : 0 ≤ (p:ℝ)*|t|)]

theorem tile_control (hp : 0 < p) (hx : 0 < x) (hu : x < 1)
    (hd : 0 < saddleLoss p x) (t : ℝ) :
    MarkControl t (phaseUnit ((1+Density.mean p x)*t)*tileMark p x t)
      (tileWeight p x) (tileWeight p x) (p*tileWeight p x) := by
  have hh : MarkControl t (tileMark p x t) (tileWeight p x) (tileWeight p x)
      ((p:ℝ)/2*tileWeight p x) :=
    ⟨(tile_first hp hx hu t).trans_eq (mul_comm _ _),
      (tile_second hp hx hu hd t).trans_eq (by ring)⟩
  have ht : ‖phaseUnit ((1+Density.mean p x)*t)-1‖ ≤ (p:ℝ)/2*|t| := by
    apply (phase_unit_le _).trans
    rw [abs_mul,abs_of_pos (add_pos_of_pos_of_nonneg one_pos (Density.mean_nonneg hp hx hu))]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold saddleLoss Density.cost at hd
    linarith only [hd]
  have he := hh.factor (phase_norm_one _).le (by positivity) ht
  rw [one_mul,show (p:ℝ)/2*tileWeight p x+p/2*tileWeight p x=p*tileWeight p x by ring] at he
  exact he

end Patterns.Weighted.AxisFlow
