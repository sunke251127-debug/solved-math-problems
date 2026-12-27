import Patterns.AxisFlowTuran

/-!
# Removal of one double tile on both sides of a score determinant

Two order comparisons leave the determinant at two fewer
slots and two additional free legs. The inequality includes
lengths before the support begins.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset Conv Length Avoid Dimer
local infixr:67 " ⊛ " => convolve

variable {Z : ℝ} {m : Model Z} {p : ℕ}

def det (m : Model Z) (p c j n : ℕ) :=
  tiles m p c (j+1) n ^ 2 - tiles m p c j n * tiles m p c (j+2) n

theorem double_shift (m : Model Z) (p c i n : ℕ) :
    (domino p ⊛ tiles m p c i) n = tiles m p (c+2) i (n-p) := by
  have he : tiles m p (c+2) i 0 = 0 := (tiles_free m p (c+2) i).zero (by omega)
  rw [domino_mul,Length.assoc,Length.assoc,Dimer.extra,Dimer.extra,point_shift p he]
  rfl

theorem first_step (h : RegularPairs p m.z) (c i n : ℕ) :
    m.z * (tiles m p c (i+2) n * (domino p ⊛ tiles m p c i) n -
      tiles m p c (i+1) n * (domino p ⊛ tiles m p c (i+1)) n) ≤ det m p c (i+1) n := by
  have hh := peak (tile_order h c (i+1)) (step_kernel p).nn n
  have he (a : ℕ) : tiles m p c (a+2) n =
      (step p ⊛ tiles m p c (a+1)) n + m.z * (domino p ⊛ tiles m p c a) n := by
    rw [tiles,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  unfold det
  linarith only [hh,congrArg (fun x : ℝ => tiles m p c (i+2) n*x) (he i),
    congrArg (fun x : ℝ => tiles m p c (i+1) n*x) (he (i+1))]

theorem descend (h : RegularPairs p m.z) (c j n : ℕ) :
    m.z^2 * det m p (c+2) j (n-p) ≤ det m p c (j+2) n := by
  apply le_trans _ (first_step h c (j+1) n)
  have hh := crossed (step_domino p) (tile_order h c (j+1)) n
  have he (a : ℕ) : tiles m p c (a+2) n =
      (step p ⊛ tiles m p c (a+1)) n + m.z * (domino p ⊛ tiles m p c a) n := by
    rw [tiles,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [det,← double_shift,← double_shift,← double_shift,he (j+1),he j]
  linarith only [mul_le_mul_of_nonneg_left hh m.hz]

theorem descend_many (h : RegularPairs p m.z) (c b j n : ℕ) :
    (m.z^b)^2 * det m p (c+2*b) j (n-b*p) ≤ det m p c (j+2*b) n := by
  induction b generalizing c n with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ 2 b,← Nat.add_assoc j,show c+(2*b+2)=c+2+2*b by omega,
      Nat.succ_mul b p,show n-(b*p+p)=n-p-b*p by omega,
      show m.z^(b+1)=m.z*m.z^b by rw [pow_succ'],mul_pow,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (c+2) (n-p)) (sq_nonneg _)).trans
      (descend h c (j+2*b) n)

end Patterns.Weighted.AxisFlow
