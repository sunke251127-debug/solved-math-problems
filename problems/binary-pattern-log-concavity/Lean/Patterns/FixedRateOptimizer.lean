import Patterns.FixedRateVariational
import Patterns.FixedRateLow

/-!
# Evaluating every shape supremum with a single polynomial root

Use the reciprocal variable u in (0,1). The unique root
gives both strict endpoint inequalities, as well as the
strict decrease of the optimal curve value with width.
-/

noncomputable section
namespace Patterns.Weighted.FixedRate

variable {P : ℕ} {u : ℝ}

theorem reciprocal (hp : 2 ≤ P) (hu : 0 < u) (hl : u < 1) :
    shape P (1/u) = objective P u := by
  have he : (1/u)^P = 1/u^P := by rw [div_pow,one_pow]
  have hs : Ratio.spread (1/u^P) = Ratio.spread (u^P) := by
    rw [Ratio.spread,Ratio.spread,one_div_one_div,add_comm]
  have hg := geometric_pos (by omega : 1 ≤ P) hu.le
  have hd : u-1 ≠ 0 := sub_ne_zero.mpr hl.ne
  have hh : u^P = u^(P-2)*u^2 := by rw [← pow_add,Nat.sub_add_cancel hp]
  rw [shape,he,hs,Ratio.spread_eq (by positivity),← geometric_mul P u,hh,objective]
  field_simp <;> ring

theorem optimizer (hp : 3 ≤ P) (hu : 0 < u) (hl : u < 1)
    (hz : moment P (P-2) u=0) : cap P = objective P u := by
  have h : 2 ≤ P := by omega
  apply le_antisymm
  · apply (cap_lub h).2
    rintro _ ⟨r,hr,rfl⟩
    have h₁ : 0 < 1/r := one_div_pos.mpr (zero_lt_one.trans hr)
    have h₂ : 1/r < 1 := by rw [div_lt_iff₀ (zero_lt_one.trans hr),one_mul]; exact hr
    have ha := reciprocal h h₁ h₂
    rw [one_div_one_div] at ha
    rw [ha]
    by_cases he : 1/r=u
    · rw [he]
    exact (moment_max hp hu hz h₁.le he).le
  rw [← reciprocal h hu hl]
  exact shape_le h (by rw [lt_div_iff₀ hu,one_mul]; exact hl)

theorem cap_witness (hp : 3 ≤ P) :
    ∃ r : ℝ, 1 < r ∧ cap P=shape P r := by
  obtain ⟨u,hu,hz⟩ := moment_root hp
  refine ⟨1/u,by rw [lt_div_iff₀ hu.1,one_mul]; exact hu.2,?_⟩
  rw [reciprocal (by omega) hu.1 hu.2,optimizer hp hu.1 hu.2 hz]

theorem cap_strict (hp : 2 ≤ P) : 4/(P:ℝ)^2 < cap P := by
  rcases eq_or_lt_of_le hp with h|h
  · subst P
    rw [cap_two]
    norm_num
  obtain ⟨u,hu,hz⟩ := moment_root (show 3 ≤ P by omega)
  have hh := moment_max (by omega : 3 ≤ P) hu.1 hz zero_le_one hu.2.ne'
  rw [optimizer (by omega) hu.1 hu.2 hz]
  have he : objective P 1 = 4/(P:ℝ)^2 := by simp [objective,geometric]
  rwa [he] at hh

theorem cap_decreases (hp : 2 ≤ P) : cap (P+1) < cap P := by
  obtain ⟨r,hr,he⟩ := cap_witness (by omega : 3 ≤ P+1)
  rw [he]
  exact (shape_decreases hr (by omega)).trans_le (shape_le hp hr)

theorem cap_upper (hp : 3 ≤ P) : cap P < 4/((P:ℝ)-1)^2 := by
  obtain ⟨r,hr,he⟩ := cap_witness hp
  rw [he]
  exact shape_lt hr (by omega)

end Patterns.Weighted.FixedRate
