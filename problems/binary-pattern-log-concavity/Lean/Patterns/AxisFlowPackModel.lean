import Patterns.AxisFlowPackInput

/-!
# Correctness of the change of coordinates

The real and integer evaluations agree for every chart,
with no sign assumption at this stage.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
namespace Packed
open Finset Polynomial

variable {x : ℝ}

theorem agrees_build (p : ℕ) {U Y D H I : Pair} {u y v h i : ℝ}
    (hu : Models x U u) (hy : Models x Y y) (hv : Models x D v)
    (hh : Models x H h) (hi : Models x I i) :
    Agrees x (build num p U Y D H I) (build (fun j => (j:ℝ)) p u y v h i) := by
  have hw := hv.sub hh
  have hk := (((models_num x 4751200).mul hi).mul (hu.mul hu)).mul hv
  have he := (((models_num x (512*(p+2)^2-1)).mul hu).add
    ((models_num x (2048*(p+1)-1)).mul hy)).mul hu
  have hg := (((models_num x (2*p)).mul hu).mul hv).sub
    ((((models_num x (p+2)).mul hu).add ((models_num x 2).mul hy)).mul hw)
  have hn := ((models_num x (2048*p*p)).mul (hu.mul hu)).mul hv
  have h2 : ((2:ℕ):ℝ) = 2 := by norm_num
  dsimp only [build]
  rw [h2] at hg ⊢
  exact agrees_cubic hw hk ((he.mul (hw.mul hw)).add ((models_num x 512).mul (hg.mul hg)))
    (he.mul hk) (hn.mul (hw.mul hw)) (hn.mul hk)

theorem agrees_chart (p a b c d : ℕ) (x : ℝ) :
    Agrees x (chart p a b c d) (form p (b+d*x) (a+c*x)) := by
  have hv := models_affine x (a+b) (c+d) p
  rw [Nat.cast_add,Nat.cast_add,
    show (a:ℝ)+b+((c:ℝ)+d)*x=(b+d*x)+(a+c*x) by ring] at hv
  exact agrees_build p (models_linear x b d) (models_linear x a c) hv
    (models_affine x a c p) (models_affine x a c (p-2))

end Packed
end Patterns.Weighted.AxisFlow
