import Patterns.DimerRows

/-! The insertion comparison only needs a likelihood-ratio order on
the original row and a bound on the mean length of a marked block. -/

noncomputable section
namespace Patterns.Weighted.Dimer
open Finset Conv Length Avoid
local infixr:67 " ⊛ " => convolve

/-- The length-weighted row precedes the row with one extra free leg
and a half-weight option to leave its length unchanged. -/
def Slope (X : Coeffs) : Prop := Precedes (moment X) ((1/2:ℝ) • X+unitPart ⊛ X)

variable {p h : ℕ} {X Y : Coeffs}

theorem Slope.product (hx : Slope X) (hy : Slope Y) (hX : Kernel X) (hY : Kernel Y) :
    Slope (X ⊛ Y) := by
  have ha := Precedes.product hx hY
  have hb := Precedes.product hy hX
  rw [Length.add_left,scale_product,Length.assoc] at ha hb
  rw [Length.comm Y X,Length.comm (moment Y) X] at hb
  intro i j hij
  rw [moment_product]
  specialize ha i j hij
  specialize hb i j hij
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
  linarith only [ha,hb]

theorem Slope.average (hx : Slope X) (hy : ∀ i, 0 ≤ Y i) (n : ℕ) :
    moment X n * ((Y ⊛ X) n / 2+(unitPart ⊛ Y ⊛ X) n) ≤
      (Y ⊛ moment X) n * (X n / 2+(unitPart ⊛ X) n) := by
  let K := (1/2:ℝ) • X+unitPart ⊛ X
  have hh : moment X n * (Y ⊛ K) n ≤ (Y ⊛ moment X) n * K n := by
    simp only [convolve,mul_sum,sum_mul]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm, mul_assoc (Y i)]
    exact mul_le_mul_of_nonneg_left (hx (n-i) n (Nat.sub_le _ _)) (hy i)
  unfold K at hh
  rw [Length.add_right,right_scale,Length.swap Y unitPart] at hh
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh
  linarith only [hh]

private theorem algebra (s a b c d u v : ℝ) (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hd : 0 ≤ d) (hv : 0 ≤ v) (hu : 2*b+d ≤ u)
    (hm : 6*v ≤ s*(6*u+b))
    (hh : (u+v)*a*(b/2+d) ≤ v*(a/2+c)*b) :
    a*b < 3*(s*c*b-(s+1)*a*d) := by
  have hg : v*(d+b/3) < s*u*(d+b/2) := by
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ d+b/3 by positivity),
      mul_le_mul_of_nonneg_left hu (mul_pos hs hb).le, mul_pos hs (sq_pos_of_pos hb)]
  apply lt_of_mul_lt_mul_left _ hv
  linarith only [mul_lt_mul_of_pos_left hg ha,
    mul_le_mul_of_nonneg_right hh hs.le]

theorem insertion (hx : Slope X) (hm : Marked p h X) (hs : 1 ≤ h)
    (hX : ∀ i, 0 ≤ X i) (n : ℕ) (ha : 0 < X n) (hb : 0 < (step p ⊛ X) n) :
    X n*(step p ⊛ X) n <
    3*((h:ℝ)*(unitPart ⊛ X) n*(step p ⊛ X) n-
      ((h:ℝ)+1)*X n*(unitPart ⊛ step p ⊛ X) n) := by
  have hh := hx.average (step_kernel p).nn n
  have he : moment X n * (step p ⊛ X) n = moment (step p ⊛ X) n * X n := by
    unfold moment
    ring
  rw [moment_product,Pi.add_apply] at he
  have hy : ∀ i, 0 ≤ moment X i := fun i => mul_nonneg (Nat.cast_nonneg _) (hX i)
  apply algebra _ _ _ _ _ _ _ (by exact_mod_cast hs) ha hb
    (convolve_nn unit_kernel.nn (convolve_nn (step_kernel p).nn hX) _)
    (convolve_nn (step_kernel p).nn hy _) (marked_leg p hX _) (hm n)
  have hm' := congrArg (fun x => x*((step p ⊛ X) n/2+(unitPart ⊛ step p ⊛ X) n)) he
  have hq := mul_le_mul_of_nonneg_right hh hb.le
  linarith only [hm',hq]

end Patterns.Weighted.Dimer
