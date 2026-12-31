import Patterns.AxisFlowSpareBoundary

/-!
# Keeping the possible replacements in the center row

Mark one of the removed doubles. Restore it either as a double with weight z or as two ordinary steps with at least ten choices.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Finset Conv Length Avoid Dimer

variable {Z z x y α β : ℝ} {m : Model Z} {p c k n i j a b r s d l t u v h : ℕ}
  {F G A B C D f g : Coeffs}

local infixr:67 " ⊛ " => convolve

namespace Spare

theorem tile (m : Model Z) (hp : 4 ≤ p) (c i n : ℕ) :
    (m.z+10)*(domino p ⊛ tiles m p c i) n ≤ tiles m p c (i+2) n := by
  have h : ∀ t, ((10:ℝ) • domino p) t ≤ (step p ⊛ step p) t := replace_ten hp
  have hh := mono_conv h (tiles_nn m p c i) n
  rw [scale_product,Pi.smul_apply,smul_eq_mul,Length.assoc] at hh
  have ht := mono_first (with_step m p c i) (step_kernel p).nn n
  rw [tiles,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [hh,ht]

theorem keep (m : Model Z) (hp : 4 ≤ p) (c i n : ℕ) :
    (m.z+10)*ordinary m p (c+2) i (n-p) ≤ ordinary m p c (i+2) n := by
  have hh (t : ℕ) : ((m.z+10) • (domino p ⊛ tiles m p c i)) t ≤ tiles m p c (i+2) t :=
    tile m hp c i t
  have he : domino p ⊛ step p ⊛ tiles m p c i =
      delay (step p ⊛ tiles m p (c+2) i) p := by
    rw [Length.swap,show domino p ⊛ tiles m p c i =
      delay (tiles m p (c+2) i) p from funext (double_shift m p c i)]
    rw [Length.comm,delay_product _ _ _ ((tiles_free m p (c+2) i).zero (by omega)),
      Length.comm (tiles _ _ _ _)]
  have hv := mono_first hh (step_kernel p).nn n
  rw [right_scale,Length.swap,he,Pi.smul_apply,smul_eq_mul] at hv
  exact hv

theorem retain (m : Model Z) (hp : 4 ≤ p) (c b j n : ℕ) :
    m.z^b*(m.z+b*(m.z+10))*ordinary m p (c+2*b) j (n-b*p) ≤
      m.z*tiles m p c (j+1+2*b) n := by
  induction b generalizing c n with
  | zero =>
    simpa using mul_le_mul_of_nonneg_left (with_step m p c j n) m.hz
  | succ b ih =>
    rw [Nat.mul_succ 2 b,← Nat.add_assoc (j+1),show c+(2*b+2)=c+2+2*b by omega,
      Nat.succ_mul b p,show n-(b*p+p)=n-p-b*p by omega,Nat.cast_succ,recurrence,
      show j+1+2*b+1=j+2*b+2 by omega,pow_succ']
    have h := (mul_le_mul_of_nonneg_left (retain_many m p (c+2) b j (n-p))
      (show 0 ≤ m.z+10 by linarith only [m.hz])).trans (keep m hp c (j+2*b) n)
    linarith only [mul_le_mul_of_nonneg_left h m.hz,
      mul_le_mul_of_nonneg_left (ih (c+2) (n-p)) m.hz]

end Spare

end Patterns.Weighted.AxisFlow
