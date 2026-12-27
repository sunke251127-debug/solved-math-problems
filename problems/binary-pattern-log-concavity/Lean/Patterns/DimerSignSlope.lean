import Patterns.DimerSignBound
import Patterns.ThreeBitMargin

/-!
# A strict bound in terms of just the odd row and its slack

Drop the nonnegative boundary correction, then increase both
the score and the degree to their largest allowed values.
This gives the direction IV slope even at row one.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Axis

variable {p : Frame} {c : Center} {b d : ℕ} {z : ℝ}

theorem rate_mono {k s b r w e : ℝ}
    (hk : 0 ≤ k) (hs : 0 ≤ s) (hb : 0 ≤ b) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hkr : k ≤ r) (hsr : s ≤ r+1) :
    upperRate k s b w e ≤ upperRate r (r+1) b w 0 := by
  have hr := hk.trans hkr
  have h₁ : (k+1)/(b+1+e*(s+w+1)/(w+1))^2 ≤ (r+1)/(b+1)^2 := by
    exact (div_le_div_of_nonneg_right
      (show k+1 ≤ r+1 by linarith) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) 2))
  have h₂ : s/(s+1) ≤ (r+1)/(r+1+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [rate_factor,rate_factor,zero_mul,zero_div,add_zero]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (by positivity) (by positivity))
      (by positivity))
    (by linarith) (by positivity) (by positivity)

theorem rate_slope (b d : ℕ) :
    upperRate (2*(b:ℝ)+1) (2*(b:ℝ)+1+1) b ((d:ℝ)+1) 0 =
      ThreeBit.slope (2*b+1) d := by
  unfold upperRate ThreeBit.slope
  push_cast
  field_simp
  <;> ring

theorem Frame.below_slope (hr : p.r=2*b+1) (hd : p.slack=(d:ℤ)+1) :
    p.topRate b ≤ ThreeBit.slope (2*b+1) d := by
  have hk := p.row.1
  have hs := p.degree.2
  rw [Frame.topRate,hd,Int.cast_add,Int.cast_one,Int.cast_natCast,← rate_slope]
  apply rate_mono (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
  · exact_mod_cast (show p.k ≤ 2*b+1 by omega)
  exact_mod_cast (show p.s+1 ≤ 2*b+1+1 by omega)

theorem slope_or_negative (hp : c.p=1) (hz : 0 < z) :
    Excess.loss c z < 0 ∨
      (Excess.R c c.k%2=1 ∧ ∃ d, Excess.loss c z < ThreeBit.slope (Excess.R c c.k) d) := by
  rcases lt_or_ge (Excess.excess c) 3 with hm|hm
  · exact .inl (Excess.small hp hz hm)
  by_cases he : Excess.R c c.k%2=0
  · have h := even_gap hp hz (show Excess.R c c.k=2*(Excess.R c c.k/2) by omega)
    exact .inl (div_neg_of_neg_of_pos (neg_neg_of_pos h) hz)
  let p := frame c hm
  let b := Excess.R c c.k/2
  have hr : Excess.R c c.k=2*b+1 := by unfold b; omega
  have hv := p.slack_pos
  have hd : p.slack = (((p.slack-1).toNat:ℤ)+1) := by omega
  refine .inr ⟨by omega,(p.slack-1).toNat,?_⟩
  rw [hr]
  exact (odd_rate hp hz hm hr).trans_le (Frame.below_slope (p:=p) (b:=b) hr hd)

end Patterns.Weighted.DimerSign
