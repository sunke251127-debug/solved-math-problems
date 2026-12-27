import Patterns.AxisFlowBranchRetain

/-!
# The ordinary step with its mean removed

The phase and the mark use the same centered
length. The normalizing mass is the unmarked
ordinary weight at the real radius.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset

variable {p n s r a b i j m k : ℕ} {c : Center} {x y z t u v w q g l e L R M : ℝ}
  {X Y U V A B D W G Z H J : ℂ}

def tileMark (p : ℕ) (x t : ℝ) :=
  ∑ i ∈ range p, phaseUnit (phaseLength p x i*t)*(↑(phaseLength p x i*x^(i+1)):ℂ)

theorem tile_mark (p : ℕ) (x t : ℝ) :
    waveJ p x (arcPoint x t) =
      (saddleTilt p x:ℂ)*(phaseUnit ((1+Density.mean p x)*t)*tileMark p x t) := by
  simp only [waveJ,waveRate,arcCost,arcStep,tileMark,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [phase_arc_power,← mul_assoc (phaseUnit _) (phaseUnit _),phase_shift,
    show 1+Density.mean p x+phaseLength p x i=(i:ℝ)+1 by unfold phaseLength; ring,
    Nat.cast_add_one,phaseLength]
  push_cast
  ring

theorem tile_length (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (hd : 0 < saddleLoss p x)
    (hi : i < p) : |phaseLength p x i| ≤ (p:ℝ) := by
  have hh : (i:ℝ)+1 ≤ p := by exact_mod_cast hi
  have hn := Density.mean_nonneg hp hx hu
  unfold saddleLoss Density.cost at hd
  rw [phaseLength,abs_le]
  constructor <;> linarith only [hh,hn,hd,Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) p]

theorem tile_zero (hp : 0 < p) (hx : 0 < x) (hu : x < 1) (t : ℝ) :
    tileMark p x t = ∑ i ∈ range p, (phaseUnit (phaseLength p x i*t)-1)*
      (↑(phaseLength p x i*x^(i+1)):ℂ) := by
  have ht : (∑ i ∈ range p, (↑(phaseLength p x i*x^(i+1)):ℂ))=0 :=
    by exact_mod_cast phase_center_sum hp hx hu
  simp only [tileMark,sub_mul,one_mul,sum_sub_distrib,ht,sub_zero]

end Patterns.Weighted.AxisFlow
