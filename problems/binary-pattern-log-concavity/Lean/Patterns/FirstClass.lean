import Patterns.FirstBound
import Patterns.WeightedThreeRows

/-! A common lower bound at the first score for every extra length ≥ 4.
Sharpness occurs for the fourth orientation with p=2 and z=1. -/

noncomputable section
namespace Patterns.Weighted.Family

variable (w : Family)

theorem first_floor (hp : 2 ≤ w.a+w.b) :
    (1:ℝ)/3 ≤ column w.model (w.correction false) 1 := by
  have hp' : (2:ℝ) ≤ (w.a:ℝ)+w.b := by exact_mod_cast hp
  have hp0 : 0 < (w.a:ℝ)+w.b := by linarith
  have hz := w.hz
  have ht := w.hz'
  have he : 0 ≤ (w.a:ℝ)+w.b+1-w.z := by linarith
  have hv : w.z / ((w.a:ℝ)+w.b)^2 ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hx : w.z*((w.a:ℝ)+w.b+1-w.z) /
      (((w.a:ℝ)+w.b)*((w.a:ℝ)+w.b+1)+w.z)^2 ≤ 1/4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ha : 2*((w.a:ℝ)+w.b+1) ≤ ((w.a:ℝ)+w.b)*((w.a:ℝ)+w.b+1)+w.z := by
      nlinarith
    nlinarith only [sq_le_sq' (by linarith : -(((w.a:ℝ)+w.b)*((w.a:ℝ)+w.b+1)+w.z)
      ≤ 2*((w.a:ℝ)+w.b+1)) ha, mul_le_of_le_one_left he ht, hz,
      show 0 ≤ ((w.a:ℝ)+w.b)*((w.a:ℝ)+w.b+1) by positivity]
  have hu : 0 ≤ ((w.a:ℝ)+w.b+1-w.z) / ((w.a:ℝ)+w.b+1)^2 := by positivity
  cases hb : w.base <;> cases hs : w.start <;>
    norm_num [column,scale,gamma,mass,det,correction,model,hb,hs]
  all_goals
    ring_nf at hv hx hu ⊢
    linarith only [hv,hx,hu]

theorem first_third (hp : 2 ≤ w.a+w.b) (n : ℕ) (hn : 1 ≤ n) (hi : 0 < w.words n 1) :
    (1:ℝ)/3 < w.gap false n 1 :=
  (w.first_floor hp).trans_lt (w.first_bound false n hn hi)

/-- The bound cannot be increased, even if every extra length, orientation,
split and weight can vary with the word length. -/
theorem first_third_sInf :
    sInf {x : ℝ | ∃ (v : Family) (n : ℕ), 2 ≤ v.a+v.b ∧ 1 ≤ n ∧
      0 < v.words n 1 ∧ x = v.gap false n 1} = 1/3 := by
  let v : Family := ⟨true,true,1,1,by decide,1,zero_le_one,le_rfl⟩
  have hp : 2 ≤ v.a+v.b := by exact le_rfl
  have ht : (1:ℝ)/3 = column v.model (v.correction false) 1 := by
    norm_num [v,model,correction,column,scale,gamma,det,mass]
  have hi : 0 < v.words 3 1 := (LongRow.words_support v hp 3 1 (by decide)).2.mpr le_rfl
  apply le_antisymm
  · rw [ht, ← v.first_sInf]
    apply csInf_le_csInf
    · refine ⟨(1:ℝ)/3,?_⟩
      rintro _ ⟨u,n,hu,hn,h,rfl⟩
      exact (u.first_third hu n hn h).le
    · exact ⟨_,3,by decide,hi,rfl⟩
    · rintro _ ⟨n,hn,h,rfl⟩
      exact ⟨v,n,hp,hn,h,rfl⟩
  · refine le_csInf ?_ ?_
    · exact ⟨_,v,3,hp,by decide,hi,rfl⟩
    rintro _ ⟨u,n,hu,hn,h,rfl⟩
    exact (u.first_third hu n hn h).le

theorem first_reversal_iff (n : ℕ) (hn : 1 ≤ n) :
    w.firstMinor n < 0 ↔ w.a+w.b=1 ∧ w.base=true ∧ w.start=true ∧
      1/2 < w.z ∧ firstViolation w.z ≤ n := by
  rcases w.hp.eq_or_lt with hp | hp
  · rw [firstMinor, sub_neg]
    simpa only [hp.symm,true_and] using w.weighted_three_reversal_iff hp.symm n 1 hn le_rfl
  · have he : w.a+w.b ≠ 1 := ne_of_gt hp
    simp only [he,false_and,iff_false,not_lt]
    have h₁ := LongRow.words_support w hp n 1 hn
    by_cases hi : 0 < w.words n 1
    · have hh := lt_trans (by norm_num : (0:ℝ) < 1/3) (w.first_third hp n hn hi)
      norm_num [gap,sub_pos,div_lt_one (sq_pos_of_pos hi)] at hh
      rw [firstMinor,sub_nonneg]
      exact hh.le
    · have h₂ := LongRow.words_support w hp n 2 hn
      have h : w.words n 2 = 0 := le_antisymm (le_of_not_gt
        fun ht => hi (h₁.2.mpr (by have := h₂.2.mp ht; omega))) h₂.1
      rw [firstMinor,h,mul_zero,sub_zero]
      exact sq_nonneg _

end Patterns.Weighted.Family
