import Patterns.AxisFlowRowLagCone
import Patterns.AxisFlowRowOddFactors
import Patterns.DimerProducts

/-!
# Interval interpolation for arbitrary integer endpoints

For one pair the dependence on its weight is affine.
Apply this twice on the square. The two off-diagonal
corners give the same product.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace RowNewton

def endpoints (d : ℤ) : List Grid.Corner :=
  [⟨0,0,0,0⟩,⟨0,d,0,0⟩,⟨0,d+d,0,d*d⟩]

theorem pair_between (p : ℕ) (x : ℝ) (hy : 0 < y) :
    pair p x=(1-x/y) • pair p 0+(x/y) • pair p y := by
  funext i
  simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

theorem cone_between {us : List Grid.Corner} (hy : 0 < y) (hx : 0 ≤ x) (hu : x ≤ y)
    (h0 : Cone p h h us (F ⊛ pair p 0)) (h1 : Cone p h h us (F ⊛ pair p y)) :
    Cone p h h us (F ⊛ pair p x) := by
  rw [pair_between p x hy,Length.add_right,right_scale,right_scale]
  exact (h0.scale (sub_nonneg.mpr ((div_le_one hy).mpr hu))).add (h1.scale (div_nonneg hx hy.le))

theorem triple_between (p : ℕ) {d : ℤ} (hd : 0 < d) (hx : 0 ≤ x) (hu : x ≤ (d:ℝ)) :
    Cone p 3 3 (Grid.two 0 d) (Avoid.step p ⊛ pair p x) := by
  apply cone_between (by exact_mod_cast hd : 0 < (d:ℝ)) hx hu
  · rw [show (0:ℝ)=((0:ℤ):ℝ) by simp,short_plain]
    exact Cone.base (by simp [Grid.two]) le_rfl le_rfl le_rfl le_rfl
  rw [short_plain]
  exact Cone.base (by simp [Grid.two]) le_rfl hd.le le_rfl le_rfl

theorem endpoint_product (p : ℕ) {d a b : ℤ} (hd : 0 < d) (ha : a=0 ∨ a=d)
    (hb : b=0 ∨ b=d) : Cone p 4 4 (endpoints d) (pair p a ⊛ pair p b) := by
  rw [long_plain]
  have h₁ : 0 ≤ a := by omega
  have h₂ : 0 ≤ b := by omega
  refine Cone.base ?_ le_rfl (add_nonneg h₁ h₂) le_rfl (mul_nonneg h₁ h₂)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [endpoints]

theorem square_between (p : ℕ) {d : ℤ} (hd : 0 < d) (hx : 0 ≤ x) (hu : x ≤ (d:ℝ))
    (hy : 0 ≤ y) (hv : y ≤ (d:ℝ)) : Cone p 4 4 (endpoints d) (pair p x ⊛ pair p y) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [pair_between p x hd',Length.add_left,scale_product,scale_product]
  refine (Cone.scale (cone_between hd' hy hv ?_ ?_)
    (sub_nonneg.mpr ((div_le_one hd').mpr hu))).add
      (Cone.scale (cone_between hd' hy hv ?_ ?_) (div_nonneg hx hd'.le))
  all_goals
    first | rw [show (0:ℝ)=((0:ℤ):ℝ) by simp] | skip
    apply endpoint_product p hd <;> first | exact Or.inl rfl | exact Or.inr rfl

end RowNewton

end Patterns.Weighted.AxisFlow
