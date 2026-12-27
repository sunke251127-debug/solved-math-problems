import Patterns.DimerSignCorrection
import Patterns.DimerSignLeading
import Patterns.HermiteRateSharp

/-!
# A common index for the exact and limiting formulas

At an odd row the excess equals twice the central slack plus
one and the boundary bit. Subtracting one from this slack
gives the integer used in the limiting Hermite comparison.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign

variable {p : Frame} {b : ℕ} {e : Bool}

theorem profile_eq (e : Bool) (d : ℕ) :
    profile ((d:ℝ)+1) (if e then 1 else 0) = HermiteRate.bound e d := by
  cases e <;> norm_num [profile,HermiteRate.bound] <;> field_simp <;> ring

theorem Frame.slack_index (hr : p.r=2*b+1) (he : p.e=if e then 1 else 0) :
    ∃ d : ℕ, p.slack=(d:ℤ)+1 ∧ p.m=HermiteRate.index e d := by
  have hv := p.slack_pos
  have hw := Frame.odd_slack hr
  have hh := p.size
  refine ⟨(p.slack-1).toNat,by omega,?_⟩
  unfold Frame.N at hw
  cases e <;> simp only [HermiteRate.index,Bool.false_eq_true,if_false,if_true] at he ⊢ <;> omega

theorem Frame.profile_bound (hr : p.r=2*b+1) :
    p.topRate b ≤ profile p.slack p.e + 4/((p.k:ℝ)+1) := by
  have h₁ := p.row.1
  have h₂ := p.slack_pos
  apply correction_le
  · exact_mod_cast p.hk
  · exact_mod_cast p.degree.1
  · exact_mod_cast p.degree.2
  · exact_mod_cast (show p.k ≤ 2*b+1 by omega)
  · exact_mod_cast (show 0 ≤ p.slack by omega)
  positivity

theorem Frame.profile_index (hr : p.r=2*b+1) (he : p.e=if e then 1 else 0) :
    ∃ d : ℕ, p.m=HermiteRate.index e d ∧
      p.topRate b ≤ HermiteRate.bound e d + 4/((p.k:ℝ)+1) := by
  obtain ⟨d,hd,hm⟩ := Frame.slack_index hr he
  refine ⟨d,hm,?_⟩
  have h := Frame.profile_bound hr
  have hv : (p.e:ℝ)=(if e then 1 else 0) := by rw [he]; split <;> norm_num
  rw [hd,Int.cast_add,Int.cast_one,Int.cast_natCast,hv,profile_eq] at h
  exact h

end Patterns.Weighted.DimerSign
