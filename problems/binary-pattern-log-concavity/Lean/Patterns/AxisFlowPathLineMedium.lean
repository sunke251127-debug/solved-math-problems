import Patterns.AxisFlowPathLineWords

/-!
# The lower activity interval for both widths

The paired factors give a strict comparison through 28/5 at width four and through five at width five. For at least fifteen points of score the separated-row bound covers the entire remaining interval at width four.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Axis Joint Finset Conv Length

variable {Z : ℝ} {m : Model Z} {p s n a b i j r k t d v c h l : ℕ}
  {z u x y A B C D E X Y : ℝ} {F G H : Coeffs}

local infixr:67 " ⊛ " => convolve
variable {e : Bool} {c : Center}

namespace PathLine

theorem four (hp : c.p=4) (hk : 4 ≤ c.k) (hz : 1 ≤ z) (hu : z ≤ 28/5)
    (hi : 0 < c.row z c.k) : 2/3-4*z/27 < c.gap z := by
  have hz' := zero_le_one.trans hz
  rcases le_or_gt z 4 with h|h
  · have ht : Table c.p z false 1 := hp.symm ▸ four_low hz' h
    exact ht.words hp.ge hk hz (by decide) (by simp) hi
  have ht : Table c.p z true 0 := hp.symm ▸ four_high hz' hu
  exact ht.words hp.ge hk hz (by decide) (fun _ => ⟨rfl,h.le⟩) hi

theorem five (hp : c.p=5) (hk : 4 ≤ c.k) (hz : 1 ≤ z) (hu : z ≤ 5)
    (hi : 0 < c.row z c.k) : 2/3-4*z/27 < c.gap z := by
  have hz' := zero_le_one.trans hz
  rcases le_or_gt z 3 with h|h
  · have ht : Table c.p z false 1 := hp.symm ▸ five_low hz' h
    exact ht.words (by omega) hk hz (by decide) (by simp) hi
  have ht : Table c.p z false 2 := hp.symm ▸ five_high hz' hu
  exact ht.words (by omega) hk hz (by decide) (by simp) hi

theorem four_tail (hp : c.p=4) (hk : 4 ≤ c.k) (hz : 28/5 ≤ z)
    (hr : 15 ≤ c.k ∨ 29 ≤ z) (hi : 0 < c.row z c.k) :
    2/3-4*z/27 < c.gap z := by
  have hz' : 0 ≤ z := by linarith
  have h := apart_at_four hp hz'
  rcases hr with hr|hr
  · have hh := apart_gap (by omega : 3 ≤ c.p) hz' h hi
    rw [hp] at hh
    norm_num [factor] at hh
    have hu : (15:ℝ) ≤ c.k := by exact_mod_cast hr
    have he : 1125*((c.k:ℝ)+1) ≤ 80*(c.k:ℝ)^2 := by
      linarith only [hu,sq_nonneg ((c.k:ℝ)-15)]
    have ha : -(32*z/1125) ≤ c.gap z := by
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos (by linarith only [hu] : (0:ℝ) < c.k))
      linarith only [hh,mul_le_mul_of_nonneg_right he hz']
    linarith only [ha,hz]
  linarith only [apart_floor hp.ge hk hz' h hi,hr]

end PathLine

end Patterns.Weighted.AxisFlow
