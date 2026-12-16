import Patterns.OpenThreshold

/-! Uniform comparison in the two effective weights. -/

noncomputable section
namespace Patterns.Weighted.Switch

def baseline (k : ℕ) : ℝ := ((k:ℝ)+1)/(k+2)
def upperCol (k : ℕ) (x : ℝ) := baseline (k+1)*(1-((k:ℝ)+2)*loss (k+1) x)
def lowerCol (k : ℕ) (x : ℝ) := baseline k*(1+((k:ℝ)+1)*loss k x)

theorem baseline_pos (k : ℕ) : 0 < baseline k := by unfold baseline; positivity

theorem baseline_strict (k : ℕ) : baseline k < baseline (k+1) := by
  unfold baseline
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem lower_mono (k : ℕ) (hk : 1 ≤ k) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    lowerCol k x < lowerCol k y :=
  mul_lt_mul_of_pos_left (add_lt_add_right
    (mul_lt_mul_of_pos_left (loss_strict k hk hx h) (by positivity)) _) (baseline_pos k)

theorem upper_anti (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    upperCol k y ≤ upperCol k x := by
  rcases h.eq_or_lt with h|h
  · rw [h]
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (loss_strict (k+1) (by omega) hx h).le (by positivity)) _) (baseline_pos _).le

theorem base_lower (k : ℕ) (hk : 1 ≤ k) : lowerCol k 0 = baseline k := by
  simp [lowerCol,loss,zero_pow (by omega : k≠0)]

theorem base_le (k : ℕ) (hk : 1 ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    baseline k ≤ lowerCol k x := by
  rw [← base_lower k hk]
  rcases hx.eq_or_lt with h|h
  · rw [h]
  · exact (lower_mono k hk le_rfl h).le

theorem test_identity (k : ℕ) (t : ℝ) :
    (baseline k-upperCol k t)*(((k:ℝ)+2)*(k+3)) = oddTerm k t-1 := by
  unfold baseline upperCol oddTerm
  unfold baseline
  push_cast
  rw [show (k:ℝ)+1+2=k+3 by ring]
  field_simp
  ring

theorem test_iff (k : ℕ) (t : ℝ) :
    (baseline k < upperCol k t ↔ oddTerm k t < 1) ∧
    (baseline k = upperCol k t ↔ oddTerm k t = 1) ∧
    (upperCol k t < baseline k ↔ 1 < oddTerm k t) := by
  have hh := test_identity k t
  have ht : 0 < ((k:ℝ)+2)*(k+3) := by positivity
  have hn : (baseline k-upperCol k t)*(((k:ℝ)+2)*(k+3)) < 0 ↔
      baseline k < upperCol k t := by
    simpa using (mul_lt_mul_iff_left₀ ht (b:=baseline k-upperCol k t) (c:=0))
  rw [hh,sub_neg] at hn
  have hp := mul_pos_iff_of_pos_right ht (a:=baseline k-upperCol k t)
  rw [hh,sub_pos,sub_pos] at hp
  refine ⟨hn.symm,?_,hp.symm⟩
  have hm := congrArg (fun y => y=0) hh
  simpa [ht.ne',sub_eq_zero] using hm

end Patterns.Weighted.Switch
