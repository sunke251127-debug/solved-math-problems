import Patterns.FourFamily
import Patterns.FirstClass

/-! Optimal constants at cutoff one and row classification for all
twenty weighted pairs of lengths three and four. -/

noncomputable section
namespace Patterns.Weighted.Family
open Finset

variable (w : Family)

def fourConstant : ℝ :=
  if w.base then
    if w.start then 2/3*(1-w.z/2) else 1-w.z*(3-w.z)/(6+w.z)^2
  else
    if w.start then 1-2*w.z*(3-w.z)/(6+w.z)^2 else 1-w.z/4

theorem weighted_four_best (hp : w.a+w.b=2) :
    w.best false 1 = w.fourConstant := by
  have hp' : (w.a:ℝ)+w.b=2 := by exact_mod_cast hp
  have hz := w.hz
  have hz' := w.hz'
  have ht : 0 ≤ 3-w.z := by linarith
  have h₁ : 0 ≤ 2*w.z^2/(4+w.z)^2 := by positivity
  have h₂ : 0 ≤ w.z*(3-w.z)/(6+w.z)^2 := by positivity
  have h₃ : 0 ≤ 2*w.z^2*(3-w.z)/(2*(6+w.z)+3*w.z)^2 := by positivity
  cases hb : w.base <;> cases hs : w.start <;>
    norm_num [best,fourConstant,cutoff,column,scale,gamma,mass,det,correction,model,hp',hb,hs]
  all_goals
    first | (rw [min_eq_left]; · ring1) | (rw [min_eq_right]; · ring1)
    ring_nf at h₁ h₂ h₃ ⊢
    linarith only [h₁,h₂,h₃,hz,ht]

theorem four_orientation_floor (hp : w.a+w.b=2) :
    2/3*(1-w.z/2) ≤ w.best false 1 ∧
      (w.best false 1 = 2/3*(1-w.z/2) ↔ w.base=true ∧ w.start=true) := by
  have hz := w.hz
  have hz' := w.hz'
  have ht : 2*w.z*(3-w.z)/(6+w.z)^2 ≤ 1/6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [w.weighted_four_best hp]
  cases hb : w.base <;> cases hs : w.start <;> simp [fourConstant,hb,hs]
  all_goals ring_nf at ht ⊢
  all_goals constructor <;> linarith

theorem four_third_iff (hp : w.a+w.b=2) :
    w.best false 1 = 1/3 ↔ w.base=true ∧ w.start=true ∧ w.z=1 := by
  have ⟨hl,he⟩ := w.four_orientation_floor hp
  constructor
  · intro h
    have hz : w.z=1 := by linarith only [hl,h,w.hz']
    have hh := he.mp (by rw [h,hz]; norm_num)
    exact ⟨hh.1,hh.2,hz⟩
  · rintro ⟨hb,hs,hz⟩
    rw [he.mpr ⟨hb,hs⟩,hz]
    norm_num

theorem four_third (hp : w.a+w.b=2) (n k : ℕ) (hn : 1 ≤ n)
    (hk : 1 ≤ k) (hi : 0 < w.words n k) : (1:ℝ)/3 < w.gap false n k := by
  apply lt_of_le_of_lt _ (w.weighted_four_cutoff_bound hp false 1 le_rfl n k hn hk hi)
  linarith only [(w.four_orientation_floor hp).1,w.hz']

theorem through_four_reversal_iff (hp : w.a+w.b ≤ 2) (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    w.words n k^2 < w.words n (k-1)*w.words n (k+1) ↔
    w.a+w.b=1 ∧ k=1 ∧ w.base=true ∧ w.start=true ∧ 1/2 < w.z ∧ firstViolation w.z ≤ n := by
  rcases w.hp.eq_or_lt with hh|hh
  · simpa only [hh.symm,true_and] using w.weighted_three_reversal_iff hh.symm n k hn hk
  have he : w.a+w.b=2 := by omega
  simp only [he,show ¬ (2:ℕ)=1 by decide,false_and,iff_false,not_lt]
  have hs := LongRow.words_support w he.ge n k hn
  by_cases hi : 0 < w.words n k
  · have hv := lt_trans (by norm_num : (0:ℝ) < 1/3) (w.four_third he n k hn hk hi)
    simp only [gap,Bool.false_eq_true,if_false,
      mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < k+1),
      sub_pos,div_lt_one (sq_pos_of_pos hi)] at hv
    exact hv.le
  have ht := LongRow.words_support w he.ge n (k+1) hn
  have h : w.words n (k+1) = 0 := le_antisymm (le_of_not_gt
    fun h' => hi (hs.2.mpr (by have := ht.2.mp h'; omega))) ht.1
  rw [h,mul_zero]
  exact sq_nonneg _

end Patterns.Weighted.Family
