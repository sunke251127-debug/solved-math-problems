import Patterns.ThreeBitPosition

/-!
# Only the first odd score in direction IV can have maximum slope

Discarding a nonnegative boundary term bounds the normalized
deficit from above. The resulting inequality for the other three
orientations is already strict, without changing the slack.
-/

noncomputable section
namespace Patterns.Weighted.ThreeBit
open Axis Joint Ratio

variable {j m d : ℕ} {c : Center}

theorem at_slack (hp : c.p=1) (hr : c.k+rowShift c = 2*m+1)
    (hd : c.n=offset c+(m+1)*c.p+(c.k+degreeShift c)+1+d) :
    -extended c 0 < slope (2*m+1) d ∨ Position (2*m+1) d c := by
  by_cases h : c.base=true ∧ c.start=true
  · obtain ⟨hb,hs⟩ := h
    obtain ⟨ha,hu,ho,_⟩ := shifts hb hs
    rw [hp,mul_one] at hd
    exact .inr ⟨hp,hb,hs,by omega,by omega⟩
  left
  have hs : degreeShift c = 0 := by
    cases hb : c.base <;> cases ht : c.start <;> simp [hb,ht,degreeShift] at h ⊢
  have hdeg : c.k+degreeShift c=c.k := by omega
  rw [hdeg] at hd
  obtain ⟨hl,hm,hu⟩ := Ratio.three c hr hdeg hd
  have hi := without_shift (by omega : c.k ≤ 2*m+1) d
  rw [← coefficient d c.k m (le_refl 1) c.hk] at hi
  rw [odd_scaled c hr,neg_neg,hl,hm,hu,hp]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
    (sq_pos_of_pos (middle_pos d m c.k (le_refl 1) (le_refl 0))) ?_) hi
  exact pow_le_pow_left₀ (middle_pos d m c.k (le_refl 1) le_rfl).le
    (add_le_add le_rfl (mul_nonneg (by positivity) (LongPattern.shift_nonnegative _ _ _))) _

theorem odd_bound (hp : c.p=1) (hr : c.k+rowShift c=2*m+1) :
    -extended c 0 = 0 ∨
    ∃ d, -extended c 0 < slope (2*m+1) d ∨ Position (2*m+1) d c := by
  by_cases hn : c.n < offset c+(m+1)*c.p+(c.k+degreeShift c)+1
  · left
    rw [odd_scaled c hr,right_entry c hr,shift_zero (by omega),mul_zero,zero_div,neg_zero,neg_zero]
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hn)
  exact .inr ⟨d,at_slack hp hr hd⟩

theorem few (hj : 3 ≤ j) (ho : j%2=1) (hp : c.p=1)
    (hu : (c.k+rowShift c)%2=1 → j ≤ c.k+rowShift c) :
    -extended c 0 < top j ∨ Chosen j c ∨ ∃ d, tied j d ∧ Position j d c := by
  have ht : 0 < top j := positive _ _
  by_cases h : (c.k+rowShift c)%2=0
  · left
    rwa [even_scaled c h,neg_zero]
  have he := hu (by omega)
  let m := (c.k+rowShift c)/2
  have hr : c.k+rowShift c=2*m+1 := by unfold m; omega
  rcases odd_bound hp hr with h₀|⟨d,hl|hw⟩
  · left
    rwa [h₀]
  · left
    apply hl.trans_le
    rcases (by omega : j=2*m+1 ∨ j<2*m+1) with hi|hi
    · rw [← hi]
      exact ceiling hj ho _
    exact (lower_index hi d).le.trans (ceiling hj ho _)
  rcases (by omega : j=2*m+1 ∨ j<2*m+1) with hi|hi
  · rw [← hi] at hw
    rcases optimum hj ho d with hl|rfl|hl
    · left
      rwa [hw.rate ho]
    · exact .inr (.inl hw)
    exact .inr (.inr ⟨d,hl,hw⟩)
  left
  rw [hw.rate (by omega)]
  exact (lower_index hi d).trans_le (ceiling hj ho _)

end Patterns.Weighted.ThreeBit
