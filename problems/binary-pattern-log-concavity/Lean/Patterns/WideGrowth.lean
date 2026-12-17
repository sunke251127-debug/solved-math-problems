import Patterns.WideScale

/-! Only scores one and two of the short opposite-direction pairs can
escape the two-column comparison. The bound is uniform in the activity. -/

noncomputable section
namespace Patterns.Weighted
variable {Z : ℝ} (m : Model Z)

private theorem odd_to_ratio (k i : ℕ) (hi : k+m.rowShift=2*i+1)
    (a b : ℝ) (ha : 0 ≤ a)
    (hq : a*(((i:ℝ)+1)*m.p+m.boundary) ≤ b*m.p) :
    (b+a)*(m.z*mass m (k+m.rowShift)) ≤ b*mass m (k+m.rowShift+2) := by
  rw [hi]
  have hp : 0 < m.p := zero_lt_one.trans_le m.hp
  have hu : m.z*mass m (2*i+1) ≤ mass m (2*i+1+2) := by
    rw [mass.eq_3 m (2*i+1)]
    exact le_add_of_nonneg_left (mul_nonneg hp.le (mass_pos m _).le)
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [mul_le_mul_of_nonneg_left (mass_odd_growth m i) ha,
    mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu)]

theorem contracts_on_negative {c : ℝ} (hc : 0 ≤ c) (hd : c ≤ m.degreeShift)
    (hs : m.rowShift ≤ 1) (he : m.boundary ≤ 1)
    (hb : m.boundary = 0 ∨ m.degreeShift = 0)
    (k : ℕ) (hk : 1 ≤ k) (hl : 3 ≤ k ∨ 3 ≤ m.p ∨ m.boundary = 0)
    (ht : det m k < 0) : contracts m c k := by
  have hp : 0 ≤ m.p := zero_le_one.trans m.hp
  by_cases h : (k+m.rowShift)%2 = 0
  · obtain ⟨i,hi⟩ : ∃ i, k+m.rowShift=2*i+2 := ⟨(k+m.rowShift)/2-1,by omega⟩
    have hh := mass_even_growth m k i hi hk he ht
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    apply contract_by_ratio m hc hd k hk
    nlinarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right hk' (mul_nonneg m.hz (mass_pos m (k+m.rowShift)).le)]
  obtain ⟨i,hi⟩ : ∃ i, k+m.rowShift=2*i+1 := ⟨(k+m.rowShift)/2,by omega⟩
  have hi' : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
  by_cases hq : ((i:ℝ)+1)*m.p+m.boundary ≤ k*m.p
  · exact contract_by_ratio m hc hd k hk (odd_to_ratio m k i hi 1 k zero_le_one (by simpa using hq))
  have he' : m.boundary ≠ 0 := by
    intro hz
    exact hq (by rw [hz,add_zero]; exact mul_le_mul_of_nonneg_right hi' hp)
  have hsmall : ¬ 3 ≤ k := by
    intro hh
    have hi'' : (i:ℝ)+1+1 ≤ k := by exact_mod_cast (show i+1+1 ≤ k by omega)
    exact hq (by nlinarith only [he, m.hp, mul_le_mul_of_nonneg_right hi'' hp])
  have hp' : 3 ≤ m.p := (hl.resolve_left hsmall).resolve_right he'
  have hd' := hb.resolve_left he'
  rw [hd', Nat.cast_zero] at hd
  rw [le_antisymm hd hc]
  apply contract_refined m hd' k hk
  rw [show 3*(k:ℝ)+4=3*k+1+3 by ring]
  apply odd_to_ratio m k i hi 3 (3*k+1) (by norm_num)
  nlinarith only [he, hp', mul_le_mul_of_nonneg_right hi' hp]

end Patterns.Weighted
